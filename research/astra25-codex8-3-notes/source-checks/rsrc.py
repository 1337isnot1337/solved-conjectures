import requests,json,pathlib,re,urllib.parse as u,concurrent.futures
p=pathlib.Path('src954');p.mkdir(exist_ok=True)
queries=['"A390642"','"Rosen" AND "greedy sequence"','"Erdős 954"','"Erdos problem 954"','"10.1007/BFb0063064"']
doi='10.1007/BFb0063064'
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
urls['source']='https://www.renyi.hu/~p_erdos/1977-27.pdf'
urls['aixiv']='https://aixiv.online/problems/erdos-954'
urls['oeis']='https://oeis.org/A390642'
urls['forum']='https://www.erdosproblems.com/forum/thread/954'
urls['db']='https://www.erdosproblems.com/954'
urls['wiki']='https://erdosproblems.ai/wiki/research/rosen_greedy_sequence'
urls['report']='https://www.erdosproblemaday.com/report/954'
urls['formal']='https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/954.lean'
urls['principia']='https://raw.githubusercontent.com/PrincipiaMathOrg/math-solutions/main/README.md'
urls['cubres']='https://raw.githubusercontent.com/cubres/erdos-954-computations/main/README.md'
urls['bitterlemma']='https://raw.githubusercontent.com/bitterlemma/erdos-954/main/README.md'
def get(k):
 try:
  r=requests.get(urls[k],timeout=60); content=r.content
  (p/k).write_bytes(content)
  if k=='oadoi' and r.status_code==200:
   urls['oacites']='https://api.openalex.org/works?filter=cites:'+r.json()['id'].split('/')[-1]+'&per_page=200'
   get('oacites')
  if k=='sem' and r.status_code==200:
   (p/'citing').write_text('\n'.join((n['citingPaper']['title'] or '')+' '+(n['citingPaper']['abstract'] or '') for n in r.json()['data']))
  print(k,r.status_code,len(content),len(re.findall(rb'A390642|greedy.sequence|erd[oO].{0,4}s.{0,13}954',content,re.I)),flush=True)
 except Exception as e:print(k,str(e)[:120])
with concurrent.futures.ThreadPoolExecutor(3) as pool:list(pool.map(get,list(urls)))
