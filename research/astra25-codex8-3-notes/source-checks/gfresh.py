import requests,json,subprocess,concurrent.futures,re,sys,time,urllib.parse as u,pathlib
tag='1516fresh'
p=pathlib.Path('src'+tag);p.mkdir(exist_ok=True)
n='1516'
doi='10.1090/S0002-9939-1978-0460619-7'
qs=['"Goodman conjecture"','"Lyzzaik"','creators.name:Lyzzaik','creators.name:Grinshpan','"univalent" AND "Goodman"','"p-valent functions" AND "coefficient"','"Lyzzaik-Styer"','"polynomial compositions" AND "univalent"']
idx=['https://www.ams.org/journals/tran/1948-063-01/S0002-9947-1948-0023910-X/S0002-9947-1948-0023910-X.pdf',
'https://www.ams.org/journals/proc/1978-069-01/S0002-9939-1978-0460619-7/S0002-9939-1978-0460619-7.pdf',
'https://www.mathnet.ru/links/c1221f62914fa434c70fa9f87aea898e/aa788.pdf',
'https://en.wikipedia.org/wiki/Goodman%27s_conjecture','https://openproofnetwork.org/problems/goodman-conjecture/',
'https://scispace.com/pdf/goodman-s-conjecture-and-the-coefficients-of-univalent-2er3o2o2dh.pdf',
'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1090/S0002-9947-1948-0023910-X/citations?fields=title,externalIds,publicationDate,abstract&limit=1000',
'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics',
'https://www.ams.org/journals/proc/1995-123-02/S0002-9939-1995-1242085-7/S0002-9939-1995-1242085-7.pdf',
'https://api.crossref.org/works/'+doi,
'https://www.mathnet.ru/eng/aa788']

urls={'extra'+str(i):url for i,url in enumerate(idx)}
for i,q in enumerate(qs):
 s=u.quote(q); simple=u.quote(q.strip('"'))
 urls[f'dc{i}']=f'https://api.datacite.org/dois?query={s}&page%5Bsize%5D=100'
 if i<2:
  urls[f'hex{i}']=f'https://hexagonmath.org/api/v1/works?q={simple}&per_page=100'
  urls[f'pal{i}']=f'https://data.palomar-registry.org/api/v1/results?q={simple}'
  urls[f'arxiv{i}']=f'https://export.arxiv.org/api/query?search_query=all:{s}&max_results=80'
  urls[f'crossref{i}']=f'https://api.crossref.org/works?query.title={simple}&rows=20'
urls['sem']='https://api.semanticscholar.org/graph/v1/paper/'+('' if doi.startswith('arXiv:') else 'DOI:')+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
urls['oadoi']='https://api.openalex.org/works/https://doi.org/'+doi.replace('arXiv:','10.48550/arXiv.')
urls['recent']=f'api repos/1337isnot1337/solved-conjectures/issues/{n}/comments?per_page=100'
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


with concurrent.futures.ThreadPoolExecutor(3) as pool:list(pool.map(get,[k for k in urls if not k.startswith("extra") or k in {"extra7","extra6","extra4"}]))
