"""Replay the direct statement checks after a complete run of verify.py."""
from pathlib import Path
import argparse, json, os, shutil
from assemble import check, digest, write, TOP, ROOTS
from verify import Check
from inspect_export import inspect

NAMES = ['PaperCheck.'+s for s in
         'lc_iff observers_eq paper11 paper12 paper13 answer question22 specified_line paper51'.split()]
MODULE = 'PaperStatements'

def replay(pkg, out, core, tools, paths):
    rec=json.loads((core/'receipt.json').read_text('utf8'))
    check(rec.get('verified') is True and rec['sources']['roots']==ROOTS,'verify the core first')
    base=core/(TOP+'.olean')
    check(digest(base)==rec['olean_sha256'],'core object')
    check(digest(pkg/(TOP+'.lean'))==digest(core/(TOP+'.lean'))==
          rec['sources']['combined_sha256'],'core source')
    out.mkdir(parents=True,exist_ok=False)
    src=pkg/(MODULE+'.lean')
    data=dict(module=MODULE,combined_sha256=digest(src),roots=NAMES,
              core_source_sha256=rec['sources']['combined_sha256'],core_olean_sha256=digest(base))
    shutil.copyfile(src,out/src.name)
    shutil.copyfile(base,out/base.name)
    runner=Check(tools,out,paths,data)
    check(runner.rec['tools']==rec['tools'],'use the same toolchain as the core')
    runner.build(MODULE)
    runner.external(MODULE,NAMES)
    exp=out/(MODULE+'.export')
    audit=inspect(exp,NAMES)
    check(audit['export_sha256']==runner.rec['export']['sha256'],'export integrity')
    write(out/'export-audit.json',audit)
    check(digest(out/base.name)==digest(base)==rec['olean_sha256'],'core object changed')
    check(digest(out/src.name)==digest(src)==data['combined_sha256'],'statement source changed')
    check(set(runner.rec['checks'])=={'lean','leanchecker','leanexport','nanoda','con-leche','con-ron'},
          'missing checks')
    for k,entry in runner.rec['checks'].items():
        check(entry['rc']==0 and digest(out/(k+'.log'))==entry['log_sha256'],k)
    runner.rec['verified']=True
    write(out/'receipt.json',runner.rec)
    print('Verified',len(NAMES),'direct statement checks.')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bin',type=Path,required=True)
    ap.add_argument('--lean-path',default=os.environ.get('LEAN_PATH',''))
    ap.add_argument('--lean-path-file',type=Path)
    ap.add_argument('--core',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    a=ap.parse_args()
    paths=a.lean_path_file.read_text('utf8') if a.lean_path_file else a.lean_path
    replay(Path(__file__).resolve().parent,a.out.resolve(),a.core.resolve(),a.bin.resolve(),paths)

