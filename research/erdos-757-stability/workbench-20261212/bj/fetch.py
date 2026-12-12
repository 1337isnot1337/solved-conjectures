import requests,json,pathlib,concurrent.futures as cf
urls={"source":"https://ems.press/content/serial-article-files/49476","slides":"https://math.umd.edu/~rvbalan/PRESENTATIONS/RaduBalan_JMM2026_ILAS.pdf","aixiv":"https://aixiv.online/?search=positive%20factorization","mathdisc":"https://mathdiscoveries.org","oai":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md","wiki":"https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics","v4":"https://api.datacite.org/dois/10.5281/zenodo.25090762","val":"https://api.datacite.org/dois?query=prefix:10.83295%20AND%20factorization&page[size]=100","balan":"https://math.umd.edu/~rvbalan/","trure":"https://trureturing.org/research?q=Balan","zen":"https://zenodo.org/records/25090762"}
for ident in ['2405.06154','2409.20372','2002.00879','DOI:10.1016/j.acha.2024.101696']:
 q='arXiv:'+ident if ident[0]!='D' else ident
 urls["sem"+ident]="https://api.semanticscholar.org/graph/v1/paper/"+q+"/citations?fields=title,externalIds,publicationDate,abstract&limit=1000"
 if ident[0]!='D':
  urls["ar"+ident]="https://arxiv.org/abs/"+ident
  urls["pdf"+ident]="https://arxiv.org/pdf/"+ident
 urls["oa"+ident]="https://api.openalex.org/works/doi:"+('10.48550/arXiv.'+ident if ident[0]!='D' else ident[4:])
for i,q in enumerate(['"Balan" "Jiang"','"Bandeira" "Steinerberger" "Mixon"','"positive factorization" "semidefinite"','"positive rank-one" "decomposition"','"Balan" "factorization"','"positive semidefinite" "entrywise" "norm"','"Vaseghi" "Balan"','"matrix factorisation" "Bandeira"']):
 urls["dc"+str(i)]='https://api.datacite.org/dois?query='+requests.utils.quote(q)+'&page[size]=100'
for i,q in enumerate(['Balan Jiang','positive factorization','Bandeira Mixon Steinerberger']):
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q
def get(kv):
 k,v=kv
 try:
  r=requests.get(v,timeout=40)
  f=pathlib.Path(k.replace('/','_'));f.write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
  if k.startswith('oa') and r.ok:
   w=r.json()['id'].split('/')[-1];get(('cit'+w,"https://api.openalex.org/works?filter=cites:"+w+"&per_page=100"))
 except Exception as e:print(k,str(e)[:55],flush=True)
pathlib.Path('sources.json').write_text(json.dumps(urls))
with cf.ThreadPoolExecutor(4) as e:list(e.map(get,urls.items()))
