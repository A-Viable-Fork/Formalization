import os,re,json,sys
base='clones'  # shallow clones under the scratchpad, deleted after the run
pats={
 'axiom':re.compile(r'^\s*(?:private\s+|protected\s+|noncomputable\s+)*axiom\s+\S',re.M),
 'native_decide':re.compile(r'native_decide|decide\s*\+native|Lean\.ofReduceBool|ofReduceNat'),
 'bv_decide':re.compile(r'\bbv_decide\b'),
 'implemented_by':re.compile(r'implemented_by'),
 'extern':re.compile(r'@\[\s*extern|extern\s+"'),
 'unsafe':re.compile(r'\bunsafe\b'),
 'sorry':re.compile(r'\bsorry\b'),
 'skipKernelTC':re.compile(r'skipKernelTC|debug\.skipKernel'),
 'addDecl':re.compile(r'\baddDecl\b|addAndCompile'),
}
def strip_comments(s):
    s=re.sub(r'/-.*?-/','',s,flags=re.S)
    s=re.sub(r'--[^\n]*','',s)
    return s
out={}
for d in sorted(os.listdir(base)):
    root=os.path.join(base,d); files=0; lines=0; c={k:0 for k in pats}; fl={k:[] for k in pats}
    for dp,dn,fn in os.walk(root):
        if '/.git' in dp or '/.lake' in dp: continue
        for f in fn:
            if not f.endswith('.lean'): continue
            p=os.path.join(dp,f); t=open(p,errors='ignore').read(); files+=1; lines+=t.count('\n')
            s=strip_comments(t)
            for k,r in pats.items():
                n=len(r.findall(s))
                if n: c[k]+=n; fl[k].append(os.path.relpath(p,root))
    tcp=os.path.join(root,'lean-toolchain')
    tc=open(tcp).read().strip() if os.path.exists(tcp) else '-'
    deps=[]
    mf=os.path.join(root,'lake-manifest.json')
    if os.path.exists(mf):
        for p in json.load(open(mf)).get('packages',[]): deps.append((p['name'],p.get('rev','')[:12]))
    out[d]=dict(files=files,lines=lines,counts=c,files_with=fl,toolchain=tc,deps=deps)
    print(d,files,lines,tc,{k:v for k,v in c.items() if v},deps)
json.dump(out,open('scan.json','w'),indent=1)
