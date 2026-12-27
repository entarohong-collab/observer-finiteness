"""Construct an isolated single-module replay using only the submitted sources.
No body rewriting: collect import lines, preserve source order, add audit commands.
"""
from pathlib import Path
from hashlib import sha256
import json, re

MODULES = """
AHS_Q22_Defs AHS_Q22_Core AHS_Q22_RayDecide AHS_Q22_Main
Q22F_Basic Q22F_Poly Q22F_Unimod Q22F_Slice Q22F_Flat Q22F_Final
Q22K_Mink Q22K_Simplex Q22K_Flat Q22K_Final Q22H_Cert Q22H_Ray Q22H_Main
AHS_Q22_All AHS_Q22_Effective
""".split()
GEO = """
multi_point_flatness eta_inequality discrete_coset_finiteness
exists_int_kernel_of_real_kernel step5_common_kernel_exists
step7_arithmetic_line_closure growing_fiber_breaks_ray movingFiberClean_iff_forall_nat
constant_slope_ray_iff twoDelta4_latticeConvex twoDelta4_arith_line twoDelta4_infinite_obs
ahs_q22_theorem_A ahs_q22_ray_decidability_summary ahs_q22_width2_4d_witness
khinchin_flatness polyR_subset_convexHull_rat core_arith arith_line_of_infinite_obs
ahs_q22_theorem_1_1 exists_constantFiberSpec ray_test_iff ray_normalize
ahs_q22_ray_test obs_finite_iff_cert ahs_q22_certificates ahs_q22_dovetail
""".split()
ALGO = """
Digits.test_iff eliminate_iff judge_iff cone_iff hull_iff convexCheck_iff obsCheck_iff
covers_iff listCheck_iff gridCheck_iff ray_grid ticket_exact rayStops rayDecision_iff
stage_sound stage_stops solve ahs_q22_decision finiteDecision_iff decideObservers
run run_spec ahs_q22_all_dims width_twoDelta4 example_4d
""".split()
ROOTS = ['AHSQ22.'+s for s in GEO] + ['AHSQ22.Effective.'+s for s in ALGO]
ALLOWED = ['propext','Classical.choice','Quot.sound']
TOP = 'AHS_Q22_Complete'

def digest(p):
    h=sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):
            h.update(b)
    return h.hexdigest()

def check(cond,message):
    if not cond:
        raise RuntimeError(message)

def write(path,obj):
    path.write_bytes((json.dumps(obj,ensure_ascii=False,indent=2)+'\n').encode('utf8'))

def assemble(src,out):
    out.mkdir(parents=True,exist_ok=True)
    files,imports,parts={},[],[]
    for mod in MODULES:
        p=src/(mod+'.lean')
        raw=p.read_bytes()
        check(not raw.startswith(b'\xef\xbb\xbf') and b'\r' not in raw,'encoding: '+mod)
        text=raw.decode('utf8')
        code=re.sub(r'--[^\n]*','',re.sub(r'/-.*?-/','',text,flags=re.S))
        forbidden=re.findall(r'\b(?:sorry|sorryAx|admit|native_decide|axiom|unsafe|partial|implemented_by)\b',code)
        check(not forbidden,(mod,forbidden))
        rest=[]
        for line in text.split('\n'):
            if line.startswith('import '):
                dep=line.split()[1]
                if dep.startswith('Mathlib.'):
                    if line not in imports:
                        imports.append(line)
                else:
                    check(dep+'.lean' in files,'source order: '+dep)
            else:
                rest.append(line)
        files[p.name]=dict(sha256=digest(p),bytes=len(raw),lines=len(text.splitlines()))
        parts.append('-- Source file '+p.name+'\n'+'\n'.join(rest))
    audit='\n'.join('#print axioms '+s for s in ROOTS)
    contents='\n'.join(imports)+'\n\n'+'\n'.join(parts)+'\n'+audit+'\n'
    path=out/(TOP+'.lean')
    path.write_bytes(contents.encode('utf8'))
    info=dict(files=files,combined_sha256=digest(path),roots=ROOTS,imports=imports)
    write(out/'sources.json',info)
    return info

if __name__=='__main__':
    import sys
    data=assemble(Path(sys.argv[1]),Path(sys.argv[2]))
    print(len(data['files']), len(data['roots']),data['combined_sha256'],flush=True)
