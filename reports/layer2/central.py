import json,re,collections as C,subprocess
MAP='/home/user/a-viable-fork/math_map'
m=json.load(open(MAP+'/map.json')); E=m['entries']; ids={e['id']:e for e in E}
clone=C.Counter(e['origin'].split(':')[1] for e in E if e['origin'].startswith('clone'))
textref=C.Counter()
for e in E:
    for k in ['description','input','output','preserved','broken']:
        for r in set(re.findall(r'D[1-8]-(?:X)?\d+',e.get(k) or '')):
            if r!=e['id'] and r in ids: textref[r]+=1
# composites: entries named in invariants/actsOn, wishlist, targeted audit with CHAIN/USE
comp=set(e['id'] for e in E if e.get('invariants') or e.get('actsOn'))
wish=set(re.findall(r'D[1-8]-(?:X)?\d+',open(MAP+'/lean/WISHLIST.md').read()))
tgt=open(MAP+'/audit/targeted-0_1.js').read()
chain=set(re.findall(r't\("(D[1-8]-(?:X)?\d+)", (?:CHAIN|USE)',tgt))
bridge={'algebra-bridge','topology-bridge','computation-bridge'}
rows=[]
for e in E:
    if e['origin'].startswith('clone'): continue
    i=e['id']
    s=clone[i]+textref[i]+3*(i in comp)+3*(i in chain)+3*(i in wish)+(1 if bridge & set(e['tags']) else 0)
    rows.append((s,i,e['name'],clone[i],textref[i],i in comp,i in chain,i in wish,bool(e.get('formal')),bool(e.get('lean'))))
rows.sort(key=lambda r:-r[0])
print('homes',len(rows),'clone homes',len(clone),'textref targets',len(textref),'composite',len(comp),'chain/use',len(chain),'wish',len(wish))
print('score dist',C.Counter(min(r[0],10) for r in rows))
for r in rows[:70]: print(r)
json.dump([dict(score=r[0],id=r[1],name=r[2],clones=r[3],textrefs=r[4],composite=r[5],chain=r[6],wishlist=r[7],mathlibLink=r[8],leanClaim=r[9]) for r in rows],open('central.json','w'),indent=0)
print('tag counts',C.Counter(t for e in E for t in e['tags'] if t in bridge))
