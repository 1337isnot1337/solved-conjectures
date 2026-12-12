import urllib.parse as u, requests, json, subprocess as sp, pathlib, concurrent.futures,os,re,sys
root=pathlib.Path(os.environ['d'])
out=root/('gate'+(sys.argv[1] if len(sys.argv)>1 else '1'));out.mkdir(exist_ok=True)
rx=r"2610\.00720|[Mm]acdonald.{0,70}(?:ratio|Tur.n)|Tur.n.{0,60}(?:Macdonald|symmetric)|Sra.s conjecture|symmetric.{0,70}Tur.n"
enc=u.quote_plus
title="Monotonicity of Turán-ratios of symmetric polynomials"
urls={
 'arx':'https://export.arxiv.org/api/query?search_query=all:'+enc('"Macdonald" AND "Turan"')+'&max_results=100',
 'author':'https://suvrit.github.io/papers/sym-turan/', 'papers':'https://suvrit.github.io/papers/', 'author2':'https://suvrit.github.io/papers/jackratio/',
 'wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics',
 'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md',
 'sem':'https://api.semanticscholar.org/graph/v1/paper/search/match?query='+enc(title)+'&fields=title,externalIds,citations.title,citations.externalIds,citations.abstract',
 'oa':'https://api.openalex.org/works?filter=title.search:'+enc("Monotonicity of Turan-ratios")+'&per_page=50',
 'cross':'https://api.crossref.org/works?query.title='+enc(title)+'&query.author=Sra&rows=10',
 'mathdisc':'https://mathdiscoveries.org','aixiv':'https://aixiv.online','ep':'https://www.erdosproblems.com/search?q=Macdonald','epday':'https://erdosproblemaday.com',
 'math':'https://leanprover-community.github.io/mathlib4_docs/declarations/declaration-data.bmp'}
for j,x in enumerate(["2610.00720","Suvrit Sra","Macdonald polynomials","Turán-ratios","principal specialization"]):
 urls['hex'+str(j)]='https://hexagonmath.org/api/v1/works?per_page=100&q='+enc(x)
 urls['pal'+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+enc(x)
for i,x in enumerate(['"Turán-ratios"','"Turan ratios" AND (Macdonald OR symmetric)','"2610.00720"','"Suvrit Sra" AND "Macdonald"','"Macdonald polynomials" AND "principal specialization"','"principal specialisation" AND "Turan"','"Sra conjecture"','"Macdonald" AND "Turan"']):
 urls['data'+str(i)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+enc(x)
urls.pop('math')
def save(k,url):
 p=out/k
 if p.exists():return
 try:
  if url.startswith('gh '):
   r=sp.run(['gh','api',url[3:]],text=True,capture_output=True,timeout=60)
   if r.returncode:print(k,'error',r.stderr[:110],flush=True);return
   c=r.stdout; status=200
  else:
   r=requests.get(url,timeout=22); c=r.text; status=r.status_code
  p.write_text(c); n='';t=[]
  try:
   obj=json.loads(c)
   if type(obj)==dict:
    n=obj.get('total_count',obj.get('meta',{}).get('total',obj.get('meta',{}).get('count',''))); t=obj.get('items',obj.get('data',obj.get('citations',obj.get('results',[]))))
   else: t=obj
   if isinstance(t,list):t=[j.get('title') or j.get('citingPaper',{}).get('title') or j.get('attributes',{}).get('titles') for j in t]
   else:t=[]
   if k in ('oa','oaa','oa2') and 'id' in obj:
    save(k+'c','https://api.openalex.org/works?filter=cites:'+obj['id'].split('/')[-1]+'&per_page=200')
  except: pass
  print(k,status,len(c),'hits',len(re.findall(rx,c,re.I)),n,str(t)[:280],flush=True)
 except Exception as e:print(k,str(e)[:90])
with concurrent.futures.ThreadPoolExecutor(3) as pool:list(pool.map(lambda item:save(*item),urls.items()))
for k,s in [(str(i),q) for i,q in enumerate(['"macdonald" "Sra" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','"2610.00720"','"Sra" "Macdonald"','"Turan" "principal specialization"','"Sra" "Turán-ratios"','"Sra" repo:1337isnot1337/solved-conjectures','"Sra" repo:CGandGameEngineLearner/goldbach-proofs'])]+[('personal','"Macdonald" "Turan"'),('personal2','"Suvrit Sra"'),('personal3','Sra conjecture')]:
 save('gh'+k,'gh search/'+('repositories' if k.startswith("personal") else 'issues')+'?per_page=100&q='+enc(s))
save("srauser","gh users/suvrit/repos?per_page=100")
