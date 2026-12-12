from pathlib import Path
import os,sys,concurrent.futures,requests,re,json,time,urllib.parse as U
d=Path(os.environ['d'])
out=d/sys.argv[1]
out.mkdir(exist_ok=True)
q=sys.argv[2:];pat=re.compile(q[0],re.I)
ur={}
for i,s in enumerate(q[1:]):
 for name,p in {'datacite':'https://api.datacite.org/dois?query={}&page%5Bsize%5D=50','hexagon':'https://hexagonmath.org/api/v1/works?q={}&per_page=100','palomar':'https://data.palomar-registry.org/api/v1/results?q={}','openalex':'https://api.openalex.org/works?search={}&per_page=50','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22{}%22&max_results=20','crossref':'https://api.crossref.org/works?query.bibliographic={}&rows=12&select=title,DOI,abstract'}.items():
  ur[name+str(i)]=p.format(U.quote(s))
if out.name=='bl':
 for tag,ident in [('doi','DOI:10.1016/j.disc.2025.114810'),('arxiv','arXiv:2406.12118')]:
  ur['sem'+tag]='https://api.semanticscholar.org/graph/v1/paper/'+ident+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
  ur['oa'+tag]='https://api.openalex.org/works/https://doi.org/'+(ident[4:] if tag=='doi' else '10.48550/arXiv.2406.12118')
 ur['opencite']='https://api.opencitations.net/index/v2/citations/doi:10.1016/j.disc.2025.114810'
 ur['journal']='https://api.crossref.org/works/10.1016/j.disc.2025.114810'
ur.update({'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','mathdis':'https://mathdiscoveries.org/','mathsitemap':'https://mathdiscoveries.org/sitemap.xml','aixiv':'https://aixiv.online/sitemap.xml','erdos':'https://www.erdosproblems.com/all','erdosaday':'https://erdosproblemaday.com/sitemap.xml','ulam':'https://www.ulam.ai/research'})
for x in ['google-deepmind/formal-conjectures','leanprover-community/mathlib4','10m-u/open-problems-catalog','suvrit/count-ex-machina','lefttosolve2/open-math-agents','PrincipiaMathOrg/math-solutions','the-omega-institute/trureturing','TheJustinSunPrize/awards','rjwalters/lean-genius','LeeMarshall1113/ai-math-results','graph-theory-AI/graph-conjectures','graph-theory-AI/Graph-Theory-LLM-Proofs']:
 ur[x.split('/')[1]]='https://api.github.com/repos/'+x+'/git/trees/'+('dev' if 'omega' in x else 'HEAD')+'?recursive=1'
def get(t):
 k,url=t;p=out/k
 try:
  if p.exists() and p.stat().st_size>250:raw=p.read_text(errors='replace');code='cached'
  else:
   r=requests.get(url,timeout=20);raw=r.content.decode('utf-8','replace');code=r.status_code;p.write_text(raw)
  n=len(re.findall(pat,raw))
  extra=''
  if raw.startswith('{'):
   x=json.loads(raw)
   if k.startswith('oa') and 'id' in x: extra=x['id'];get(('cites'+k,'https://api.openalex.org/works?filter=cites:'+x['id'].split('/')[-1]+'&per_page=200'))
   elif k.startswith('datacite'):extra=x.get('meta',{}).get('total')
   elif 'tree' in x:extra='truncated='+str(x.get('truncated'))
  print(k,code,len(raw),n,extra,flush=True)
 except Exception as e: print(k,str(e)[:100],flush=True)
with concurrent.futures.ThreadPoolExecutor(4) as pool:list(pool.map(get,ur.items()))
