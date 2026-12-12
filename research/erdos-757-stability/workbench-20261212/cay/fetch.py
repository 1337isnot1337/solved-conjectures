import requests,json,pathlib,concurrent.futures as cf
urls={"source":"https://web.math.princeton.edu/~nalon/PDFS/randomss6.pdf","sumset":"https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf","chrom":"https://web.math.princeton.edu/~nalon/PDFS/colcayley6.pdf","entangled":"https://www.its.caltech.edu/~dconlon/random-cayley.pdf","alon":"https://web.math.princeton.edu/~nalon/","pham":"https://huytuanpham.github.io/","aixiv":"https://aixiv.online/?search=random%20Cayley","mathdisc":"https://mathdiscoveries.org","oai":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md","wiki":"https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics","ep":"https://www.erdosproblems.com/788","forum":"https://www.erdosproblems.com/forum/thread/788","epaday":"https://erdosproblemaday.com/report/788","ulam":"https://www.ulam.ai/research/erdos788.pdf","val":"https://api.datacite.org/dois?query=prefix:10.83295%20AND%20Cayley&page[size]=100","trure":"https://trureturing.org/research?q=Cayley","mo":"https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=random%20Cayley","W":"https://api.github.com/repos/ShouqiaoW/erdos/contents/788"}
for ident in ['2509.02561','2610.08629','2503.02100','2606.23762','DOI:10.1002/rsa.20390']:
 q='arXiv:'+ident if ident[0]!='D' else ident
 urls["sem"+ident]="https://api.semanticscholar.org/graph/v1/paper/"+q+"/citations?fields=title,externalIds,publicationDate,abstract&limit=1000"
 if ident[0]!='D':
  urls["ar"+ident]="https://arxiv.org/abs/"+ident
  urls["pdf"+ident]="https://arxiv.org/pdf/"+ident
 urls["oa"+ident]="https://api.openalex.org/works/doi:"+('10.48550/arXiv.'+ident if ident[0]!='D' else ident[4:])
for i,q in enumerate(['"random Cayley"','"random sumsets"','"Alon" "Pham" "sumset"','"random Latin square" "independence"','"non-sumsets"','"entangled graphs"','"sparse random" "Cayley"','"optimal sumset"','"2509.02561"','"sum graph" "independence"']):
 urls["dc"+str(i)]='https://api.datacite.org/dois?query='+requests.utils.quote(q)+'&page[size]=100'
for i,q in enumerate(['random Cayley','Alon Pham','non-sumsets','random sumsets']):
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q

def get(kv):
 k,v=kv
 try:
  r=requests.get(v,timeout=40)
  f=pathlib.Path(k.replace('/','_'));f.write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
  if k.startswith('oa') and k!='oai' and r.ok:
   w=r.json()['id'].split('/')[-1];get(('cit'+w,"https://api.openalex.org/works?filter=cites:"+w+"&per_page=100"))
 except Exception as e:print(k,str(e)[:55],flush=True)
pathlib.Path('sources.json').write_text(json.dumps(urls))
with cf.ThreadPoolExecutor(4) as e:list(e.map(get,urls.items()))
