import urllib.parse as u, requests, json, subprocess as sp, pathlib, concurrent.futures,os,re,sys
root=pathlib.Path(os.environ['d'])
out=root/('gate'+(sys.argv[1] if len(sys.argv)>1 else '1'));out.mkdir(exist_ok=True)
rx=r'bounded[- ]cost prime|prime[- ]cover|small sieve|small[- ]sieve|erd.s.?(?:problem)?.?1200|1200.{0,26}prime|90032-3|erd.s.{0,8}ruzsa'
enc=u.quote_plus
urls={}
for j,x in enumerate(['"linear sieve" AND "sifting limit"','"small sieve" AND "arbitrary residue classes"','"Erdős" AND "Ruzsa" AND "covering" AND "residue"','"Rosser" AND "sieve" AND "Selberg"','"Jacobsthal" AND "sieve"','"dimension one" AND "linear sieve"','"parity barrier" AND "sieve"','"bounded" AND "reciprocal sum" AND "prime" AND "residue"','"interval sieve" AND "primes"','prefix:10.83295 AND "linear sieve"','"bound" AND "small sieve" AND "primes"','"partial sieve" AND "sifting limit"','"lower bound" AND "linear sieve" AND "square root"','"incomplete sieve" AND "prime"']):
 urls["dc"+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+enc(x)
for j,x in enumerate(['sifting limit','linear sieve','small sieve','sieve parity','Selberg sieve','prime coverings','Iwaniec','Jacobsthal','prime reciprocal']):
 urls["hex"+str(j)]='https://hexagonmath.org/api/v1/works?per_page=100&q='+enc(x)
 urls["pal"+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+enc(x)
urls["oa"]='https://api.openalex.org/works/https://doi.org/10.4064/aa-36-2-171-202'
urls["sem"]='https://api.semanticscholar.org/graph/v1/paper/DOI:10.4064/aa-36-2-171-202?fields=title,citations.title,citations.abstract,citations.externalIds,citations.year'
urls["sem2"]='https://api.semanticscholar.org/graph/v1/paper/DOI:10.4064/aa-48-3-209-260?fields=title,citations.title,citations.abstract,citations.externalIds,citations.year'
urls["oa2"]="https://api.openalex.org/works/https://doi.org/10.1016/0022-314X(80)90032-3"
urls["cross"]='https://api.crossref.org/works?query.title='+enc('Linear sieve sifting limit primes Iwaniec sparse subsets sifting density')+'&rows=55'
urls["arb"]='https://export.arxiv.org/api/query?search_query=all:'+enc('"sifting limit" OR "sieve" AND "Jacobsthal"')+'&max_results=100'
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
for k,s in [(str(i),q) for i,q in enumerate(['"sifting limit" "sieve"','"small sieve" "linear sieve"','"Selberg" "Jacobsthal"','"reciprocal sum" "sieve" "prime" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','"linear sieve" "Ruzsa"','"prime covering" "square root" "sieve"','"arbitrary" "small sieve" repo:1337isnot1337/solved-conjectures','"small sieve" "Ruzsa" "prime"','"lower bound" "sifting limit" "interval"','"linear sieve" "missing primes"','"bounded reciprocal" "sieve"'])]+[('personal','"linear sieve" "sifting"'),('personal2','"sifting limit"'),('personal3','"small sieve" "Ruzsa"')]:
 save('gh'+k,'gh search/'+('repositories' if k.startswith("personal") else 'issues')+'?per_page=100&q='+enc(s))
