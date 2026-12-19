import requests,json,subprocess,concurrent.futures,re,sys,time,urllib.parse as u,pathlib
tag=sys.argv[1]
d={
 '567':('1390','10.1017/S096354830000078X',['"Ramsey size linear"','"Ramsey size-linear"','"Erdos problem 567"','"Ramsey" AND "H5"','"Ramsey" AND "subdivision"'],['https://www.erdosproblems.com/567','https://www.erdosproblems.com/forum/thread/567','https://aixiv.online/problems/erdos-567','https://www.ulam.ai/research/erdos567.pdf','https://www.erdosproblemaday.com/problem/567','https://arxiv.org/pdf/2603.25453','https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/567.lean','https://aixiv.online/abs/2612.00276']),
 '804':('804','arXiv:1702.07822',['"Eulerian square"','"Wang" AND "Narayana matrices"','"Eulerian" AND "total positivity"','"ascent" AND "total positivity"'],['https://arxiv.org/pdf/1702.07822','https://arxiv.org/pdf/2608.29224','https://cfc.nankai.edu.cn/_upload/article/files/ca/07/264e89bc4d9bb418a6d91d482b90/ef62459f-bec2-470d-8199-b57a790de20a.pdf']),
}
d.update({'769': ('1225', '10.1006/jcta.1997.2837', ['"cube dissection"', '"dissecting cubes"', '"Erdos problem 769"', '"Hudelson" AND "cube"', '"prime" AND "hypercube" AND "tiling"'], ['https://users.renyi.hu/~p_erdos/1974-27.pdf', 'https://arxiv.org/pdf/1910.06206', 'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s00022-018-0424-4/citations?fields=title,externalIds,publicationDate,abstract&limit=100', 'https://www.erdosproblems.com/769', 'https://www.erdosproblems.com/forum/thread/769', 'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/769.lean', 'https://aixiv.online/search?q=Erdos+769', 'https://www.erdosproblemaday.com/problems/769', 'https://oeis.org/search?q=Erdos+769&fmt=json']), '158': ('1136', '10.1006/jnth.1994.1040', ['"generalized Sidon"', '"Sidon" AND "infinite"', '"Erdos problem 158"', '"two representations" AND "sum"', '"positive lower" AND "Sidon"'], ['https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf', 'https://arxiv.org/pdf/2607.23795', 'https://api.semanticscholar.org/graph/v1/paper/arXiv:2607.23795/citations?fields=title,externalIds,publicationDate,abstract&limit=100', 'https://www.erdosproblems.com/158', 'https://www.erdosproblems.com/forum/thread/158', 'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/158.lean', 'https://aixiv.online/search?q=Erdos+158', 'https://www.erdosproblemaday.com/problems/158', 'https://oeis.org/search?q=Erdos+158&fmt=json'])})
n,doi,qs,idx=d[tag]
p=pathlib.Path('src'+tag);p.mkdir(exist_ok=True)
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

with concurrent.futures.ThreadPoolExecutor(3) as pool:list(pool.map(get,list(urls) if len(sys.argv)==2 else sys.argv[2:]))
