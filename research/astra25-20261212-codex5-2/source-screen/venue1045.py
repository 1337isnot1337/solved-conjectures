from pathlib import Path
import os, re, json, subprocess as sp
a=Path(os.environ["A"])
d=Path(os.environ["D"])/"repeat1045"
src=a/"audit"
pat=r"(?i)2603\.07088|erd[oőö]s.?1045\b|1045.{0,15}erd[oőö]s|herzog.{0,12}piranian|diameter.{0,18}product|product.{0,30}diameter|fekete.{0,18}diameter|diameter.{0,20}fekete|cambie.{0,12}decadt|nonregular.{0,10}polygon|ErdosProblems/1045\b"
s=re.compile(pat)
for p in sorted(src.glob("gh-*")):
    archive=json.load(p.open())
    repo=archive["url"].split('/repos/')[1].split('/git/')[0]
    branch="development" if repo.endswith("/trureturing") else "HEAD"
    target=d/p.name
    if not target.exists():
        cmd=['gh','api',f'repos/{repo}/git/trees/{branch}?recursive=1']
        try:r=sp.run(cmd,capture_output=True,timeout=120)
        except Exception as e:print("error",repo,e,flush=True);r=None
        if r and r.returncode==0:target.write_bytes(r.stdout)
        else:print("fallback",repo, r and r.stderr[:85],flush=True)
    tree=json.load(target.open()) if target.exists() else archive
    res=[item['path'] for item in tree['tree'] if s.search(item["path"])]
    print(repo,tree["sha"][:12],tree["truncated"],len(tree["tree"]),len(res),res[:12],flush=True)
for f in ['wiki','openai','mathdis','catalog','tt','fc','forum','claims','ai']:
    p=d/"1045"/f
    if p.is_file():
        text=p.read_text(errors='replace')
        print(f,len(s.findall(text)),[text[m.start()-17:m.end()+35] for m in list(s.finditer(text))[:3]],flush=True)
p=d/"lee-releases"
rec=sp.run(['gh','api','--paginate','repos/LeeMarshall1113/ai-math-results/releases?per_page=100'],capture_output=True)
if rec.returncode==0:p.write_bytes(rec.stdout)
print("Lee-releases",bool(s.search(rec.stdout.decode())),rec.returncode)
print("Principia",sp.check_output(["git","-C",str(a/"principia"),"rev-parse","HEAD"]).decode(),flush=True)
sp.run(["rg","-il",pat,str(a/"principia/mathdb/Principia/MathDB"),str(a/"principia/site-backup"),"-g","*.lean","-g","*-solution.tex"])
for ref in ['origin/main','origin/research']:
    result=sp.run(["git","grep","-ilP",pat,ref,"--","*.md","*.lean"],capture_output=True)
    print(ref,result.returncode,result.stdout.decode()[:1300],result.stderr.decode()[:100],flush=True)
