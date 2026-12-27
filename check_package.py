"""Validate the complete source inventory and the recorded checks without rerunning Lean."""
from pathlib import Path
import re, hashlib, json, tempfile, os
from assemble import TOP, ROOTS, MODULES, ALLOWED, assemble, check, digest
from check_statements import MODULE, NAMES

TEX='Paper_AHS_Q22_Decidability_Observers_AllDims.tex'
SOURCES=set(('.gitattributes lean-toolchain lakefile.toml lake-manifest.json ScopeCheck.lean reproduce.py '
             'ALGORITHM.md README.md AHS_Q22_Complete.lean PaperStatements.lean Examples.lean '
             'assemble.py check_package.py check_statements.py check_scope.py verify.py inspect_export.py '
             'check_hulls.py verify_ahs_q22_independent.py').split()) | {TEX}
EVIDENCE=set(('dependency-fingerprints export-audit hull-controls manuscript modular rational receipt '
              'source-lines statements statements-export-audit transcripts reproduction scope').split())
EXPECTED=SOURCES | {'lean/'+m+'.lean' for m in MODULES} | {'verification/'+k+'.json' for k in EVIDENCE}
def sha(data):
    return hashlib.sha256(data).hexdigest()

def load(home,key):
    return json.loads((home/'verification'/(key+'.json')).read_bytes())

def audit_run(home,rec,tab,trace,mod,names):
    check(rec['verified'] is True and 'version 4.35.0,' in rec['lean_version'],mod)
    check(rec['sources']['roots']==names and len(names)==len(set(names)),'entry points')
    check(rec['sources']['combined_sha256']==digest(home/(mod+'.lean')),'source digest')
    check(set(rec['axioms'])==set(names),'missing axiom report')
    keys={'lean','leanchecker','leanexport','nanoda','con-leche','con-ron'}
    if mod==TOP:
        keys.add('examples')
    check(set(rec['checks'])==set(trace)==keys,'check inventory')
    for k,row in rec['checks'].items():
        check(row['rc']==0 and sha(trace[k].encode())==row['log_sha256'],mod+' '+k)
    check(trace['leanchecker'].strip()=='replaying '+mod,'wrong module replay')
    check('sorryAx' not in trace['lean'],'placeholder in transcript')
    for n,axs in rec['axioms'].items():
        check(set(axs)<=set(ALLOWED),n)
        line="'"+n+"' "+('depends on axioms: ['+', '.join(axs)+']'
                            if axs else 'does not depend on any axioms')
        check(line in trace['lean'].splitlines(),'axiom transcript for '+n)
    check(rec['checks']['con-leche']['accepted']==rec['checks']['con-ron']['accepted']>=len(names),
          'external counts')
    for k in ('con-leche','con-ron'):
        raw=trace[k].replace(',','')
        check('accepted '+str(rec['checks'][k]['accepted'])+' declarations (--verified)' in raw,k)
    check(rec['export']['bytes']>0 and tab['export_sha256']==rec['export']['sha256'],'export')
    check(set(tab['declarations'])==set(names) and set(tab['declared_axioms'])<=set(ALLOWED),'export records')
    for ent in tab['declarations'].values():
        check({'value_index','type_index'}<=set(ent) and ent['kind'] in ('thm','def'),'body absent')
    for label in (rec['olean_sha256'],rec['export']['sha256'],*rec['tools'].values()):
        check(re.fullmatch('[0-9a-f]{64}',label),'malformed SHA-256')

def verify_package(home):
    content=(home/'SHA256SUMS.txt').read_text('utf8').splitlines()
    hashes={}
    for entry in content:
        match=re.fullmatch(r'([0-9a-f]{64})  ([a-zA-Z0-9._/-]+)',entry)
        check(match,entry)
        val,rel=match.groups()
        check(rel in EXPECTED and rel not in hashes,'unexpected or duplicate path '+rel)
        hashes[rel]=val
    check(set(hashes)==EXPECTED,('missing inventory entries',sorted(EXPECTED-set(hashes))))
    for rel,val in hashes.items():
        p=home/rel
        check(p.resolve().is_relative_to(home.resolve()) and p.is_file() and digest(p)==val,rel)
    for path,dirs,files in os.walk(home):
        folder=Path(path)
        if folder==home:
            dirs[:]=[name for name in dirs if name!='.lake']
        for name in files:
            p=folder/name
            if p.suffix.lower() in {'.lean','.tex','.py','.json','.md','.toml'}:
                check(p.relative_to(home).as_posix() in EXPECTED,('unlisted source',p.name))
    pins=load(home,'reproduction')
    meta=json.loads((home/'lake-manifest.json').read_bytes())
    check(meta['name']=='ObserverFiniteness' and len(meta['packages'])==9,'Lake manifest')
    revs={item['name']:item['rev'] for item in meta['packages']}
    check(all(item['type']=='git' and re.fullmatch(r'[0-9a-f]{40}',item['rev'])
              and item['url'].startswith('https://github.com/') for item in meta['packages']),'Git pins')
    check(revs==pins['revisions'] and len(revs)==9 and
          revs['mathlib']=='56a005855ea17e0b0958f73ec801ae140b0a1679','Mathlib revision')
    check((home/'lean-toolchain').read_text('utf8').strip()=='leanprover/lean4:v4.35.0','toolchain')
    lake=(home/'lakefile.toml').read_text('utf8')
    check('rev = "'+revs['mathlib']+'"' in lake and 'defaultTargets = ["ScopeCheck"]' in lake,'Lake targets')
    for name in ('AHS_Q22_Complete','PaperStatements','ScopeCheck'):
        check(pins['sources'][name]==hashes[name+'.lean'],'replay source '+name)
    scope=(home/'ScopeCheck.lean').read_bytes()
    check(scope.startswith(b'import PaperStatements\n') and b'theorem question22 ' in scope,'published scope')
    check(pins['inputs']=={n:hashes[n] for n in ('lean-toolchain','lakefile.toml','lake-manifest.json')},
          'Lake inputs')
    core,extra=load(home,'receipt'),load(home,'statements')
    trace=load(home,'transcripts')
    check((len(ROOTS),len(MODULES),len(NAMES))==(52,19,9),'inventory sizes')
    with tempfile.TemporaryDirectory() as folder:
        result=assemble(home/'lean',Path(folder))
        check(result==core['sources'],'fresh assembly mismatch')
    audit_run(home,core,load(home,'export-audit'),trace[TOP],TOP,ROOTS)
    audit_run(home,extra,load(home,'statements-export-audit'),trace[MODULE],MODULE,NAMES)
    check(extra['tools']==core['tools'] and core['lean_version']==extra['lean_version'],'toolchain')
    check(extra['sources']['core_source_sha256']==result['combined_sha256'] and
          extra['sources']['core_olean_sha256']==core['olean_sha256'],'proof dependency')
    scope_record=load(home,'scope')
    spec=scope_record['receipt']
    scope_names=['PublishedScope.same_set','PublishedScope.question22']
    audit_run(home,spec,scope_record['export_audit'],scope_record['transcripts'],'ScopeCheck',scope_names)
    check(spec['tools']==core['tools'] and spec['lean_version']==core['lean_version'],'scope tools')
    check(spec['sources']['input_objects']=={TOP+'.olean':core['olean_sha256'],
          MODULE+'.olean':extra['olean_sha256']},'scope input objects')
    check(spec['sources']['statement_receipt']==hashes['verification/statements.json'],'scope input record')
    test=home/'Examples.lean'
    actual=test.read_bytes()
    check(digest(test)==core['examples_sha256'] and sha(actual)==core['examples_actual'],'examples')
    check(trace[TOP]['examples'].strip()=='[true, true, true, true, true]','Lean tests')
    for name,script in [('rational','verify_ahs_q22_independent.py'),('hull-controls','check_hulls.py')]:
        m=load(home,name)
        check(m['source']==digest(home/script) and m['rc']==0 and m['success'] is True and
              m['optimized_identical'] is True and sha(trace[script].encode())==m['log'],name)
    hull=json.loads(trace['check_hulls.py'])
    check(hull['controls']=={'valid':8,'invalid':4} and len(hull['examples'])==11,'controls')
    failed=[v['first_failure'] for v in hull['examples'] if v['first_failure']]
    check(len(failed)==5 and all(o['additional_point'] for o in failed),'counterexamples')
    deps=load(home,'dependency-fingerprints')
    check(deps['lean_version']==core['lean_version'] and
          set(deps['direct_imports'])=={n.removeprefix('import ') for n in result['imports']},'imports')
    old=load(home,'modular')
    check(old['source_sha']==digest(home/'lean'/('AHS_Q22_Effective.lean')) and
          old['status']==old['replay']['rc']==old['examples']['rc']==0,'modular evidence')
    check(set(old['modules'])==set(MODULES),'modular build inventory')
    for module,item in old['modules'].items():
        check(item['rc']==0 and item['source']==hashes['lean/'+module+'.lean'],'module '+module)
    check(old['example_source']==sha(actual.replace(b'import AHS_Q22_Complete',
                                                    b'import AHS_Q22_Effective')),'modular examples')
    doc=load(home,'manuscript')
    check(doc['scope_module_sha256']==hashes['ScopeCheck.lean'] and
          doc['scope_record_sha256']==hashes['verification/scope.json'] and
          doc['paper_statement_sha256']==hashes['PaperStatements.lean'],'statement files')
    check(doc['manuscript']==TEX and doc['tex_sha256']==digest(home/TEX),'paper source')
    check(doc['pdf']=='AHS_Q22_Observer_Finiteness.pdf','PDF filename')
    pdf=home.parent/doc['pdf']
    outer=home.parent/'SHA256SUMS.txt'
    cover=home.parent/'README.md'
    # The complete archive includes a second manifest at its top level.
    if home.name=='Source' and (outer.is_file() or
        (cover.is_file() and doc['pdf'].encode() in cover.read_bytes())):
        check(outer.is_file() and pdf.is_file() and cover.is_file(),'incomplete paper archive')
        listed={}
        expected={'Source/'+f:val for f,val in hashes.items()}
        expected.update({'Source/SHA256SUMS.txt':digest(home/'SHA256SUMS.txt'),
                         'README.md':digest(cover),doc['pdf']:doc['pdf_sha256']})
        for entry in outer.read_text('utf8').splitlines():
            item=re.fullmatch(r'([0-9a-f]{64})  ([a-zA-Z0-9._/-]+)',entry)
            check(item and item[2] in expected and item[2] not in listed,'outer inventory entry')
            listed[item[2]]=item[1]
        check(listed==expected,'outer inventory does not match the source archive')
    if pdf.is_file():
        check(digest(pdf)==doc['pdf_sha256'],'paper PDF')
    check(doc['combined_sha256']==result['combined_sha256'] and
          doc['verification_receipt_sha256']==hashes['verification/receipt.json'] and
          doc['statement_receipt_sha256']==hashes['verification/statements.json'],'paper evidence')
    corelines=(home/(TOP+'.lean')).read_text('utf8').splitlines()
    direct=(home/(MODULE+'.lean')).read_text('utf8').splitlines()
    def at(lines,line,key):
        stem=key.split('.')[-1]
        check(0<line<=len(lines) and re.search(r'\b(?:theorem|def|abbrev|lemma|structure|inductive) +'+
              re.escape(stem)+r'\b',lines[line-1]),(key,line))
    for name,lines in load(home,'source-lines').items():
        for line in lines:
            at(corelines,line,name)
    for part in doc['declarations_by_paper_result_with_combined_line_numbers'].values():
        for name,line in part.items():
            check(name in ROOTS,name)
            at(corelines,line,name)
    check(set(doc['paper_statement_lines'])==set(NAMES),'statement map')
    for name,line in doc['paper_statement_lines'].items():
        at(direct,line,name)
    print('Integrity checks passed for',len(hashes),'files and',len(ROOTS)+len(NAMES)+len(scope_names),'axiom reports.')
    print('Recorded evidence only. Use lake build for Lean or the README for external verification.')

if __name__=='__main__':
    verify_package(Path(__file__).resolve().parent)
