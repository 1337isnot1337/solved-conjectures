import requests,json,subprocess,concurrent.futures,re,sys,time,urllib.parse as u,pathlib
p=pathlib.Path('src808'); p.mkdir(exist_ok=True)
qs=['"nearly bipartite"','"fruit salad" Gyarfas','"10.37236/1293"']
urls={}
for i,q in enumerate(qs):
 s=u.quote(q)
 urls[f'dc{i}']=f'https://api.datacite.org/dois?query={s}&page%5Bsize%5D=100'
 urls[f'oa{i}']=f'https://api.openalex.org/works?search={s}&per_page=100'
 if not i:
  urls['hex']=f'https://hexagonmath.org/api/v1/works?q={s}&per_page=100'
  urls['pal']=f'https://data.palomar-registry.org/api/v1/results?q={s}'
  urls['arxiv']=f'https://export.arxiv.org/api/query?search_query=all:{s}&max_results=60'
  urls['crossref']=f'https://api.crossref.org/works?query.title={s}&rows=30'
  urls['gh']=f'api search/issues?q={s}+%22Gy%C3%A1rf%C3%A1s%22&per_page=100'
  urls['ghr']=f'api search/repositories?q={s}&per_page=100'
urls['sem']='https://api.semanticscholar.org/graph/v1/paper/DOI:10.37236/1293/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
urls['oadoi']='https://api.openalex.org/works/https://doi.org/10.37236/1293'
urls['openai']='https://raw.githubusercontent.com/openai/math/main/CONTENTS.md'
urls['wiki']='https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics'
urls['full']='https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i1r8/pdf'
urls['author']='https://users.renyi.hu/~gyarfas/Cikkek/ar2erdos.pdf'
urls['recent']='api repos/1337isnot1337/solved-conjectures/issues/808/comments?per_page=100'
urls['today']='api repos/1337isnot1337/solved-conjectures/issues/comments?since=2026-12-12T06:36:00Z&per_page=100'
def get(k):
 try:
  url=urls[k]; fn=p/k
  if url.startswith('api '):r=subprocess.run(['gh','api',url[4:]],capture_output=True,timeout=45); content=r.stdout;status=r.returncode
  else:r=requests.get(url,timeout=30);status=r.status_code;content=r.content
  fn.write_bytes(content)
  print(k,status,len(content),len(re.findall(rb'nearly.bipartite|fruit.salad|10.37236/1293',content,re.I)),flush=True)
  if k=='oadoi' and status==200:
   urls['oacites']='https://api.openalex.org/works?filter=cites:'+r.json()['id'].split('/')[-1]+'&per_page=200';get('oacites')
 except Exception as e:print(k,str(e)[:90])
with concurrent.futures.ThreadPoolExecutor(4) as pool:list(pool.map(get,list(urls) if len(sys.argv)==1 else sys.argv[1:]))
