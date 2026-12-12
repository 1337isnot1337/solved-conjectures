import urllib.parse as u, requests, json, subprocess as sp, pathlib, concurrent.futures,os,re,sys
root=pathlib.Path(os.environ['d'])
out=root/('gate'+(sys.argv[1] if len(sys.argv)>1 else '1'));out.mkdir(exist_ok=True)
query='1-intersection graph'; arx='2406.12118';doi='10.1016/j.disc.2025.114810'
rx=r'bl[aá]zsik|2406.12118|114810|(?:one|1)[- ]intersection graph|hypergraph.{0,80}lemons|lemons.{0,80}hypergraph'
enc=u.quote_plus
urls={
 'cross':'https://api.crossref.org/works/'+doi,'sem':'https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'?fields=title,citations.title,citations.abstract,citations.externalIds',
 'sema':'https://api.semanticscholar.org/graph/v1/paper/arXiv:'+arx+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000',
 'oa':'https://api.openalex.org/works/https://doi.org/'+doi,'oaa':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+arx,
 'oasearch':'https://api.openalex.org/works?search='+enc('"1-intersection graph" hypergraph')+'&per_page=100',
 'wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics',
 'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','publ':'https://www.math.u-szeged.hu/~blazsik/publ_eng.html','dblp':'https://dblp.org/pid/77/8044.html',
 'arxiv':'https://arxiv.org/abs/'+arx,'mathdisc':'https://mathdiscoveries.org','graph':'https://graph-theory-ai.github.io/graph-conjectures/sitemap.xml','aixiv':'https://aixiv.online','omega':'https://trureturing.org/','ep':'https://www.erdosproblems.com/search?q=1-intersection','epday':'https://erdosproblemaday.com',
 'hex':'https://hexagonmath.org/api/v1/works?per_page=100&q='+enc(query),'hex2':'https://hexagonmath.org/api/v1/works?per_page=100&q=Blazsik',
 'pal':'https://data.palomar-registry.org/api/v1/results?q='+enc(query),'pal2':'https://data.palomar-registry.org/api/v1/results?q=Blazsik',
 'oa2':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.1509.00551',
 'arxiv2':'https://export.arxiv.org/api/query?search_query=all:'+enc('"1-intersection graph"')+'&max_results=60'
}
for i,s in enumerate(['"1-intersection graph"','"one-intersection graph"','Blazsik AND Lemons','creators.name:Blázsik','prefix:10.83295 AND hypergraph','"chromatic Ramsey number" AND hypergraph']):
 urls['data'+str(i)]='https://api.datacite.org/dois?page%5Bsize%5D=50&query='+enc(s)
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
for k,s in [('oth','"1-intersection graph" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards'),('nums','"2406.12118"'),('bl','"Blázsik" "Lemons"'),('named','"1-intersection graph" hypergraph'),('personal','"1-intersection graph"'),('personal2','"Blazsik" hypergraph')]:
 save(k,'gh search/'+('repositories' if k.startswith("personal") else 'issues')+'?per_page=100&q='+enc(s))
for j,repo in enumerate(['graph-theory-AI/graph-conjectures','graph-theory-AI/Graph-Theory-LLM-Proofs','10m-u/open-problems-catalog','suvrit/count-ex-machina','lefttosolve2/open-math-agents','google-deepmind/formal-conjectures','leanprover-community/mathlib4','rjwalters/lean-genius','LeeMarshall1113/ai-math-results']):
 save('tree'+str(j),'gh repos/'+repo+'/git/trees/HEAD?recursive=1')
save('releases','gh repos/LeeMarshall1113/ai-math-results/releases?per_page=100')
