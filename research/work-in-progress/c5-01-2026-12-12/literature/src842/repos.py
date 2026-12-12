import subprocess,json,re,concurrent.futures,pathlib
repos=['LeeMarshall1113/ai-math-results','the-omega-institute/trureturing','PrincipiaMathOrg/math-solutions','google-deepmind/formal-conjectures','lefttosolve2/open-math-agents','10m-u/open-problems-catalog','graph-theory-AI/graph-conjectures','graph-theory-AI/Graph-Theory-LLM-Proofs','suvrit/count-ex-machina','TheJustinSunPrize/awards','leanprover-community/mathlib4']
def fetch(r):
 name=r.split('/')[-1]; f=pathlib.Path('tree-'+name)
 if not f.exists():
  p=('dev' if name=='trureturing' else 'HEAD')
  z=subprocess.run(['gh','api','repos/'+r+'/git/trees/'+p+'?recursive=1','--jq','(.truncated|tostring),.tree[].path'],capture_output=True)
  if z.returncode:print(name,z.stderr[:120],flush=True);return
  f.write_bytes(z.stdout)
 a=f.read_text().splitlines();print(name,a[0],len(a),[s[:145] for s in a if re.search('2406[.]12118|Bl.zsik|Lemons|(?:one|1)[_-]?intersection|114810',s,re.I)][:10],flush=True)
with concurrent.futures.ThreadPoolExecutor(2) as ex: list(ex.map(fetch,repos))
