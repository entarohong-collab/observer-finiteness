"""Python 3 replay for AHS Question 22, using Lean 4.35.0 and compiled Mathlib.

Example: python verify.py --bin /path/to/bin --lean-path-file paths.txt --out fresh
If neither --lean-path-file nor --lean-path is supplied LEAN_PATH is read.
The output directory must be fresh.
"""
from pathlib import Path
import argparse, os, re, subprocess, time, json, sys
from assemble import assemble, ALLOWED, ROOTS, TOP, digest, check, write

def toolpaths(bindir):
    suffix = '.exe' if os.name=='nt' else ''
    names = ('lean','leanchecker','leanexport','nanoda_bin','con-leche','con-ron')
    return {s:bindir/(s+suffix) for s in names}

def environ(bindir, out, search):
    parts = [Path(x).resolve() for x in search.strip().split(os.pathsep) if x.strip()]
    missing=[p.name for p in parts if not p.is_dir()]
    if missing:
        print('Skipping',len(missing),'unavailable dependency path entries',flush=True)
    parts=[p for p in parts if p.is_dir()]
    check(any((p/'Mathlib').is_dir() for p in parts),'Provide compiled Mathlib paths')
    env = dict(os.environ)
    env['PATH'] = str(bindir)+os.pathsep+env.get('PATH','')
    env['LEAN_PATH'] = os.pathsep.join(map(str,[out]+parts))
    return env

def audit_axioms(log, roots=ROOTS):
    text=log.read_text(encoding='utf8')
    result={}
    for k,body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text):
        axs=[s.strip() for s in body.split(',') if s.strip()]
        check(set(axs)<=set(ALLOWED),'unexpected axioms for '+k)
        result[k]=axs
    for k in re.findall(r"'([^']+)' does not depend on any axioms",text):
        result[k]=[]
    check(set(result)==set(roots),('omitted roots',set(roots)-set(result)))
    return result

class Check:
    def __init__(self,bindir,out,search,info):
        self.out=out
        self.info=info
        self.tools=toolpaths(bindir)
        self.env=environ(bindir,out,search)
        self.rec={'verified':False,'sources':info,'tools':{},'checks':{}}
        for name,exe in self.tools.items():
            check(exe.is_file(),'Missing tool '+name)
            self.rec['tools'][name]=digest(exe)
        result=subprocess.run([self.tools['lean'],'--version'],env=self.env,cwd=out,
                              capture_output=True,check=True)
        self.rec['lean_version']=result.stdout.decode().strip()
        check('version 4.35.0,' in self.rec['lean_version'],self.rec['lean_version'])
        write(out/'receipt.json',self.rec)

    def record(self,key,rc,elapsed,log):
        self.rec['checks'][key]=dict(rc=rc,seconds=round(elapsed,2),log_sha256=digest(log))
        write(self.out/'receipt.json',self.rec)
        print(key,rc,round(elapsed,2),'s',flush=True)
        check(rc==0, log.read_text('utf8','replace')[-2500:])

    def execute(self,key,tool,*args,export=None):
        ts=time.monotonic()
        log=self.out/(key+'.log')
        with log.open('wb') as f:
            command=[self.tools[tool],*args]
            if export:
                with export.open('wb') as target:
                    proc=subprocess.run(command,cwd=self.out,env=self.env,stdout=target,stderr=f)
            else:
                proc=subprocess.run(command,cwd=self.out,env=self.env,stdout=f,stderr=f)
        self.record(key,proc.returncode,time.monotonic()-ts,log)
        return log

    def build(self, module=TOP):
        self.execute('lean','lean','-j','3','-DwarningAsError=true','-R','.',
                     '-o',module+'.olean',module+'.lean')
        self.execute('leanchecker','leanchecker','--tstack=400000','--verbose',module)

    def external(self, module=TOP, roots=ROOTS):
        out=self.out
        ck=self.rec['checks']
        check(ck['lean']['rc']==ck['leanchecker']['rc']==0,'build/replay required')
        check('replaying '+module in (out/'leanchecker.log').read_text('utf8'),'missing replay')
        check(digest(out/(module+'.lean'))==self.info['combined_sha256'],'source changed')
        self.rec['axioms']=audit_axioms(out/'lean.log',roots)
        self.rec['olean_sha256']=digest(out/(module+'.olean'))
        exp=out/(module+'.export')
        self.execute('leanexport','leanexport',module,'--',*roots,export=exp)
        self.rec['export']=dict(bytes=exp.stat().st_size,sha256=digest(exp))
        check(exp.stat().st_size>0,'empty export')
        cfg=out/'nanoda.json'
        write(cfg,dict(export_file_path=str(exp),use_stdin=False,permitted_axioms=ALLOWED,
              unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True))
        self.execute('nanoda','nanoda_bin',str(cfg))
        accepted=[]
        for tool in ('con-leche','con-ron'):
            log=self.execute(tool,tool,'--verified',exp.name)
            raw=log.read_text('utf8','replace')
            matched=re.search(r'accepted ([\d,]+) declarations',raw)
            check(matched and '--verified' in raw,raw)
            n=int(matched[1].replace(',',''))
            check(n>=len(roots),'too few declarations')
            self.rec['checks'][tool]['accepted']=n
            accepted.append(n)
        check(len(set(accepted))==1,'checker counts differ')
        check(digest(exp)==self.rec['export']['sha256'],'export changed')
        check(digest(out/(module+'.olean'))==self.rec['olean_sha256'],'object changed')
        write(self.out/'receipt.json',self.rec)

    def smoke(self,file):
        test=self.out/'Examples.lean'
        data=file.read_text('utf8')
        check(data.startswith('import AHS_Q22_Complete\n'),'unexpected examples header')
        test.write_bytes(file.read_bytes())
        self.rec['examples_sha256']=digest(file)
        self.rec['examples_actual']=digest(test)
        log=self.execute('examples','lean','-j','2','-DwarningAsError=true','-R','.',test.name)
        check(log.read_text('utf8').strip()=='[true, true, true, true, true]','execution tests failed')

    def finish(self):
        check(set(self.rec['checks'])=={'lean','leanchecker','leanexport','nanoda',
               'con-leche','con-ron','examples'},'missing checks')
        for k,entry in self.rec['checks'].items():
            check(entry['rc']==0 and digest(self.out/(k+'.log'))==entry['log_sha256'],k)
        check(digest(self.out/(TOP+'.lean'))==self.info['combined_sha256'],'changed source')
        self.rec['verified']=True
        write(self.out/'receipt.json',self.rec)
        print('Verified',len(ROOTS),'roots',len(self.info['files']),'files',flush=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bin',type=Path,required=True)
    ap.add_argument('--lean-path',default=os.environ.get('LEAN_PATH',''))
    ap.add_argument('--lean-path-file',type=Path)
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    pkg=Path(__file__).resolve().parent
    out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    lp=args.lean_path_file.read_text('utf8') if args.lean_path_file else args.lean_path
    info=assemble(pkg/'lean',out)
    runner=Check(args.bin.resolve(),out,lp,info)
    runner.build()
    runner.external()
    runner.smoke(pkg/'Examples.lean')
    runner.finish()

if __name__=='__main__':
    main()
