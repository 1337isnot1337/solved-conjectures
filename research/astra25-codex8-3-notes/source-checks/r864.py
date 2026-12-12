import requests,json,pathlib,re,urllib.parse as u,concurrent.futures
p=pathlib.Path('src864');p.mkdir(exist_ok=True)
queries=['"A389182"','"Sidon" AND "repeated sum"','"Erdős 864"','"Erdos problem 864"','"10.1016/0022-314X(91)90083-N"']
doi='10.1016/0022-314X(91)90083-N'
urls={}
for i,q in enumerate(queries):
 s=u.quote(q)
 urls[f'dc{i}']=f'https://api.datacite.org/dois?query={s}&page%5Bsize%5D=50'
 if i<3:
  urls[f'hex{i}']=f'https://hexagonmath.org/api/v1/works?q={s}&per_page=100'
  urls[f'pal{i}']=f'https://data.palomar-registry.org/api/v1/results?q={s}'
  urls[f'arxiv{i}']=f'https://export.arxiv.org/api/query?search_query=all:{s}&max_results=50'
  urls[f'crossref{i}']=f'https://api.crossref.org/works?query.title={s}&rows=22'
urls['sem']='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
urls['oadoi']='https://api.openalex.org/works/https://doi.org/'+doi
urls['openai']='https://raw.githubusercontent.com/openai/math/main/CONTENTS.md'
urls['source']='https://hrj.episciences.org/125/pdf'
urls['aixiv']='https://aixiv.online/problems/erdos-864'
urls['oeis']='https://oeis.org/A389182'
urls['forum']='https://www.erdosproblems.com/forum/thread/864'
urls['db']='https://www.erdosproblems.com/864'
urls['wiki']='https://erdosproblems.ai/wiki/research/erdos_864'
urls['report']='https://www.erdosproblemaday.com/report/864'
urls['formal']='https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/864.lean'
urls['principia']='https://raw.githubusercontent.com/PrincipiaMathOrg/math-solutions/main/README.md'
urls['johnson']='https://zenodo.org/api/records/24766452'
urls['kawane']='https://zenodo.org/api/records/25120594'
urls['sem2']=urls['sem'].replace(doi,'10.46298/hrj.1992.125')
urls['ulam']='https://www.ulam.ai/research/erdos864-overview.pdf'
urls['dc5']='https://api.datacite.org/dois?query=%22reflected%20Sidon%22&page%5Bsize%5D=100'
urls['dc6']='https://api.datacite.org/dois?query=%22exceptional%20sum%22&page%5Bsize%5D=100'
def get(k):
 try:
  r=requests.get(urls[k],timeout=60); content=r.content
  (p/k).write_bytes(content)
  if k=='oadoi' and r.status_code==200:
   urls['oacites']='https://api.openalex.org/works?filter=cites:'+r.json()['id'].split('/')[-1]+'&per_page=200'
   get('oacites')
  if k=='sem' and r.status_code==200:
   (p/'citing').write_text('\n'.join((n['citingPaper']['title'] or '')+' '+(n['citingPaper']['abstract'] or '') for n in r.json()['data']))
  if k in ['johnson','kawane'] and r.status_code==200:
   for i,f in enumerate(r.json()['files']):
    if f['key'].endswith('.pdf'):
     urls[k+str(i)+'.pdf']=f['links']['self'];get(k+str(i)+'.pdf')
  print(k,r.status_code,len(content),len(re.findall(rb'A389182|repeated.sum|erd[oO].{0,4}s.{0,13}864',content,re.I)),flush=True)
 except Exception as e:print(k,str(e)[:120])
with concurrent.futures.ThreadPoolExecutor(3) as pool:list(pool.map(get,list(urls)))
