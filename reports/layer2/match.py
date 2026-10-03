# Port of math_map scripts/formal.mjs candidates(): an entry matches a library module when every
# name word of the entry occurs in the module's title or last two path components. Run over all
# libraries, all entries (linked ones included), report counts per domain.
import os,re,json,collections as C,random
MAP='/home/user/a-viable-fork/math_map/map.json'
base='clones'  # shallow clones under the scratchpad, deleted after the run
STOP=set("the of a an and or in on for to by with via from as at is theorem lemma construction map maps operation".split())
def tok(s):
    ws=re.sub(r'[^a-z0-9 ]+',' ',s.lower()).split()
    out=[]
    for w in ws:
        if len(w)<=2 or w in STOP: continue
        w=re.sub(r'ies$','y',w); w=re.sub(r's$','',w); out.append(w)
    return out
LIBS={ # clone dir -> source subdirs
 'Mathlib':('leanprover-community__mathlib4',['Mathlib']),
 'CSLib':('leanprover__cslib',['Cslib']),
 'complexitylib':('SamuelSchlesinger__complexitylib',['Complexitylib']),
 'circuit-complexity':('formalcs__circuit-complexity',None),
 'descriptive-complexity':('PierreSenellart__descriptive-complexity',None),
 'Foundation':('FormalizedFormalLogic__Foundation',['Foundation']),
 'PhysLean':('HEPLean__PhysLean',['Physlib','PhyslibAlpha','QuantumInfo']),
 'QuantumInfo':('Timeroot__Lean-QuantumInfo',None),
 'FLT':('ImperialCollegeLondon__FLT',['FLT']),
 'Carleson':('fpvandoorn__carleson',['Carleson']),
 'sphere-eversion':('leanprover-community__sphere-eversion',['SphereEversion']),
 'infinity-cosmos':('emilyriehl__infinity-cosmos',['InfinityCosmos']),
 'brownian-motion':('RemyDegenne__brownian-motion',['BrownianMotion']),
 'PFR':('teorth__pfr',['PFR']),
 'LeanCamCombi':('YaelDillies__LeanCamCombi',['CamCombi']),
}
def modules(lib):
    d,subs=LIBS[lib]; root=os.path.join(base,d); mods=[]
    dirs=[os.path.join(root,s) for s in subs] if subs else [root]
    for sd in dirs:
        if not os.path.isdir(sd): continue
        for dp,dn,fn in os.walk(sd):
            if '/.git' in dp or '/.lake' in dp or 'test' in dp.lower(): continue
            for f in fn:
                if not f.endswith('.lean'): continue
                p=os.path.join(dp,f); t=open(p,errors='ignore').read()
                m=re.search(r'/-!\s*\n#\s+([^\n]+)',t); rel=os.path.relpath(p,root)
                title=m.group(1).strip() if m else ''
                last=' '.join(rel.split('/')[-2:]); last=re.sub(r'([a-z])([A-Z])',r'\1 \2',last).replace('.lean','')
                mods.append((rel,title,set(tok(title+' '+last))))
    return mods
if __name__=='__main__':
    E=json.load(open(MAP))['entries']
    res={}
    for lib in LIBS:
        mods=modules(lib); hits={}
        for e in E:
            et=list(dict.fromkeys(tok(e['name'])))
            if not et: continue
            best=None
            for rel,title,ts in mods:
                if all(w in ts for w in et) and (best is None or len(ts)<len(best[2])): best=(rel,title,ts)
            if best: hits[e['id']]=best[0]
        res[lib]=dict(modules=len(mods),hits=hits)
        byd=C.Counter(i.split('-')[0] for i in hits)
        print(f"{lib:24s} modules={len(mods):5d} name-matches={len(hits):4d}",dict(sorted(byd.items())))
    json.dump({k:v for k,v in res.items()},open('matches.json','w'),indent=1)
