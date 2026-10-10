# Role: lists the declaration names in a Lean export (ndjson), one per line with its kind.
import json,sys
names={0:''}; decls=[]
for line in open(sys.argv[1]):
    o=json.loads(line)
    if 'in' in o:
        k=o['str'] if 'str' in o else o['num']
        p=names[k['pre']]; s=str(k.get('str',k.get('i')))
        names[o['in']]=(p+'.'+s) if p else s
    else:
        for key in ('defn','thm','axiom','opaque','quot','inductive','ctor','rec','def','theorem','axiomInfo','defnInfo','thmInfo','inductInfo','ctorInfo','recInfo','quotInfo','opaqueInfo'):
            if key in o:
                v=o[key]
                if isinstance(v,dict) and 'name' in v: decls.append((key,names[v['name']]))
                elif isinstance(v,dict) and 'types' in v:
                    for t in v['types']: decls.append(('inductive',names[t['name']]))
                    for c in v.get('ctors',[]): decls.append(('ctor',names[c['name']]))
                    for r in v.get('recs',[]): decls.append(('rec',names[r['name']]))
for k,n in decls: print(k+'\t'+n)
