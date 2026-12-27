"""Rebuild the comparison with the published question after check_statements.py."""
import argparse, json, os, shutil
from pathlib import Path
from assemble import TOP, check, digest, write
from check_statements import MODULE
from verify import Check
from inspect_export import inspect

NAME = 'ScopeCheck'
ROOTS = ['PublishedScope.same_set', 'PublishedScope.question22']

def replay(pkg, out, statements, tools, paths):
    receipt = statements / 'receipt.json'
    previous = json.loads(receipt.read_bytes())
    check(previous.get('verified') is True, 'run check_statements.py first')
    check(previous['sources']['combined_sha256'] == digest(pkg/(MODULE+'.lean')), 'statements source')
    check(previous['sources']['core_source_sha256'] == digest(pkg/(TOP+'.lean')), 'core source')
    inputs = {TOP+'.olean': previous['sources']['core_olean_sha256'],
              MODULE+'.olean': previous['olean_sha256']}
    out.mkdir(parents=True, exist_ok=False)
    file = pkg / (NAME + '.lean')
    shutil.copyfile(file, out/file.name)
    for key, val in inputs.items():
        shutil.copyfile(statements/key, out/key)
        check(digest(out/key) == val, 'input object '+key)
    data = dict(module=NAME, roots=ROOTS, combined_sha256=digest(file), input_objects=inputs,
                statement_receipt=digest(receipt))
    run = Check(tools, out, paths, data)
    check(run.rec['tools'] == previous['tools'], 'use the same tools as the statement checks')
    run.build(NAME)
    run.external(NAME, ROOTS)
    audit = inspect(out/(NAME+'.export'), ROOTS)
    check(audit['export_sha256'] == run.rec['export']['sha256'], 'scope export')
    write(out/'export-audit.json', audit)
    for key, val in inputs.items():
        check(digest(out/key) == val, key)
    check(digest(file) == digest(out/file.name) == data['combined_sha256'], 'scope source')
    check(digest(receipt) == data['statement_receipt'], 'statement receipt')
    check(set(run.rec['checks']) == {'lean','leanchecker','leanexport','nanoda','con-leche','con-ron'},
          'incomplete checks')
    for key, item in run.rec['checks'].items():
        check(item['rc'] == 0 and digest(out/(key+'.log')) == item['log_sha256'], key)
    run.rec['verified'] = True
    write(out/'receipt.json', run.rec)
    print('Verified both declarations for the published question.')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin', type=Path, required=True)
    parser.add_argument('--lean-path', default=os.environ.get('LEAN_PATH', ''))
    parser.add_argument('--lean-path-file', type=Path)
    parser.add_argument('--statements', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args=parser.parse_args()
    lp=args.lean_path_file.read_text('utf8') if args.lean_path_file else args.lean_path
    replay(Path(__file__).resolve().parent,args.out.resolve(),args.statements.resolve(),args.bin.resolve(),lp)
