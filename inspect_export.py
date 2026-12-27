"""Check the declaration records and axiom names in a Lean 4.35 JSON-lines export."""
import json
from pathlib import Path
from assemble import check, digest, ROOTS, ALLOWED, write

def inspect(path, required=ROOTS):
    names={0:''}
    expected=set(required)
    roots={}
    axioms=set()
    with path.open('rb') as stream:
        meta=json.loads(next(stream))['meta']
        check(meta['lean']['version']=='4.35.0','version')
        for line in stream:
            if not line.startswith((b'{"in":',b'{"thm":',b'{"def":',b'{"axiom":')):
                continue
            entry=json.loads(line)
            if 'in' in entry:
                item=entry.get('str') or entry.get('num')
                if item is not None:
                    p=names.get(item['pre'],'?')
                    sub=item.get('str',str(item.get('i','?')))
                    names[entry['in']]=p+'.'+sub if p else sub
            else:
                kind=next(iter(entry))
                decl=entry[kind]
                name=names.get(decl['name'],'?')
                if kind=='axiom':
                    axioms.add(name)
                elif name in expected:
                    check('value' in decl and 'type' in decl and name not in roots,name)
                    check(decl.get('safety','safe')=='safe',name)
                    roots[name]=dict(kind=kind,name_index=decl['name'],type_index=decl['type'],value_index=decl['value'])
    check(set(roots)==expected,sorted(expected-set(roots)))
    check(axioms<=set(ALLOWED),sorted(axioms))
    return dict(exporter=meta,export_sha256=digest(path),declared_axioms=sorted(axioms),
                declarations=dict(sorted(roots.items())))

if __name__=='__main__':
    import sys
    data=inspect(Path(sys.argv[1]))
    write(Path(sys.argv[2]),data)
    print('Found',len(data['declarations']),'required declarations and axiom records',data['declared_axioms'])
