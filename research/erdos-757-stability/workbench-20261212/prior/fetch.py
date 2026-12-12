import requests, json, concurrent.futures as cf, pathlib
urls={'gg':'https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf','ss':'https://real.mtak.hu/162638/1/98.pdf','ggs':'https://arxiv.org/pdf/2011.13678','gy':'https://real.mtak.hu/162708/1/ejc40.pdf','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','mathdisc':'https://mathdiscoveries.org/','oai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','aixiv':'https://aixiv.online/?search=sail','epa':'https://www.erdosproblemaday.com/','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22steiner%20triple%22%20AND%20all:sail&max_results=100','ep':'https://www.erdosproblems.com/search?q=sail','tt':'https://trureturing.org/research','cross':'https://api.crossref.org/works/10.1002/jcd.21585'}
for w in ['W2755279689','W3107619927','W4296905093','W4318016882']: urls[w]='https://api.openalex.org/works?filter=cites:'+w+'&per_page=200&select=title,doi,publication_date,abstract_inverted_index'
for q in ['"monochromatic sail"','"sail" "Steiner"','"Steiner triple systems" Ramsey','"Gyárfás" "sail"','"Steiner triple system" "fan"','"3-fan" "linear"','"sail-free"']:
 urls['dc'+str(len(urls))]='https://api.datacite.org/dois?query='+requests.utils.quote(q)+'&page[size]=50'
for q in ['sail','Steiner triple']:
 urls['hex'+q[:2]]='https://hexagonmath.org/api/v1/works?q='+requests.utils.quote(q)+'&per_page=100'
 urls['pal'+q[:2]]='https://data.palomar-registry.org/api/v1/results?q='+requests.utils.quote(q)
for d in ['DOI:10.1002/jcd.21585','arXiv:2011.13678']:
 urls['sem'+d[:2]]='https://api.semanticscholar.org/graph/v1/paper/'+d+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
urls['oaq']='https://api.openalex.org/works?search='+requests.utils.quote('"Steiner triple" "sail"')+'&per_page=100&select=title,doi,publication_date,abstract_inverted_index'
def get(kv):
 k,v=kv
 try:
  r=requests.get(v,timeout=35)
  pathlib.Path(k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
 except Exception as e: print(k,str(e),flush=True)
pathlib.Path('sources.json').write_text(json.dumps(urls))
with cf.ThreadPoolExecutor(4) as e:list(e.map(get,urls.items()))
