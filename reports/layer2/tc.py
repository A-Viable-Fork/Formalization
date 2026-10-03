import subprocess,sys
repos=sys.argv[1:]
for r in repos:
    try: h=subprocess.run(['git','ls-remote','https://github.com/'+r],capture_output=True,text=True,timeout=60).stdout
    except Exception as e: h=''
    lines=h.splitlines()
    head=[l.split()[0][:12] for l in lines if l.endswith('\tHEAD')]
    tags=[l.split('refs/tags/')[1] for l in lines if 'refs/tags/' in l and not l.endswith('^{}')]
    t35=[t for t in tags if 'v4.35' in t]
    tc=subprocess.run(['curl','-sS','-m','20','-L','https://raw.githubusercontent.com/%s/HEAD/lean-toolchain'%r],capture_output=True,text=True).stdout.strip()[:60]
    print(r,'head=',head,'tc=',tc,'ntags=',len(tags),'v4.35tags=',t35, 'lasttags=',tags[-3:])
