import requests,concurrent.futures as cf,pathlib,json,subprocess,os
from urllib.parse import quote
q=quote
u={}
def add(k,t):u[k]=t
for i,s in enumerate(['"Komornik" "Pisot"','"universal expansions"','"limsup" "Pisot"','"Akiyama" "Komornik"','"gaps" "Pisot"','"On the structure of the spectrum of a real number"','"non-Pisot"','"gaps" "non-integer bases"']):
 add('d'+str(i),'https://api.datacite.org/dois?query='+q(s)+'&page%5Bsize%5D=100')
for i,s in enumerate(['Komornik','Pisot','universal expansions']):
 add('hex'+str(i),'https://hexagonmath.org/api/v1/works?q='+q(s)+'&per_page=100')
 add('pal'+str(i),'https://data.palomar-registry.org/api/v1/results?q='+q(s))
for i,a in enumerate(['1103.4508','1109.1407','1212.1349','math/0209247']):
 add('ar'+str(i),'https://arxiv.org/pdf/'+a)
 add('v'+str(i),'https://arxiv.org/abs/'+a)
 add('ss'+str(i),'https://api.semanticscholar.org/graph/v1/paper/arXiv:'+a+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000')
 add('oa'+str(i),'https://api.openalex.org/works/https://doi.org/10.48550/arxiv.'+a)
for i,d in enumerate(['10.4171/JEMS/587','10.4064/aa170323-16-2']):
 add('oaX'+str(i),'https://api.openalex.org/works/https://doi.org/'+d)
 add('ssX'+str(i),'https://api.semanticscholar.org/graph/v1/paper/DOI:'+d+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000')
u.update(dict(feng='https://ems.press/content/serial-article-files/32096?nt=1',daji='https://www.impan.pl/shop/publication/transaction/download/product/83910',akj='https://api.crossref.org/works?rows=10&query.bibliographic='+q('Akiyama Komornik Discrete Spectra Continuum'),op='https://raw.githubusercontent.com/openai/math/main/CONTENTS.md',cr='https://api.crossref.org/works?query.bibliographic='+q('gaps spectra non-integer bases universal expansions Komornik')+'&rows=50',wiki='https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics',mathd='https://mathdiscoveries.org/',ep='https://www.erdosproblems.com/search?q=Pisot',ed='https://erdosproblemaday.com/',eu='https://www.ulam.ai/research/',ai='https://aixiv.online/',arx='https://export.arxiv.org/api/query?search_query=all:%22Pisot%22+AND+all:%22gaps%22&max_results=40'))
for i,repo in enumerate(['10m-u/open-problems-catalog','suvrit/count-ex-machina','graph-theory-AI/graph-conjectures','graph-theory-AI/Graph-Theory-LLM-Proofs','lefttosolve2/open-math-agents','TheJustinSunPrize/awards','google-deepmind/formal-conjectures','leanprover-community/mathlib4','rainwangphy/aftd-platform']):
 add('tree'+str(i),'https://api.github.com/repos/'+repo+'/git/trees/HEAD?recursive=1')
def get(pair):
 k,url=pair
 try:
  r=requests.get(url,timeout=22);pathlib.Path(k+'.raw').write_bytes(r.content);print(k,r.status_code,len(r.content),flush=True)
  if k.startswith('oa')and r.ok:
   j=r.json().get('id','').split('/')[-1]
   if j:get(('c'+k,'https://api.openalex.org/works?filter=cites:'+j+'&per_page=200'))
 except Exception as e:print(k,str(e)[:128],flush=True)
if __name__=='__main__':
 pathlib.Path('urls.json').write_text(json.dumps(u))
 with cf.ThreadPoolExecutor(3) as pool:list(pool.map(get,u.items()))

