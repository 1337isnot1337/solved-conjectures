import requests,json,pathlib,concurrent.futures as cf
urls={"source":"https://users.renyi.hu/~p_erdos/1989-10.pdf","ep":"https://www.erdosproblems.com/810","forum":"https://www.erdosproblems.com/forum/thread/810","mo":"https://mathoverflow.net/questions/243358/","aixiv":"https://aixiv.online/?search=rainbow%20four%20cycles","mathdisc":"https://mathdiscoveries.org","oai":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md","wiki":"https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics","epaday":"https://erdosproblemaday.com/report/810","val":"https://api.datacite.org/dois?query=prefix:10.83295%20AND%20rainbow&page[size]=100","formal":"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/810.lean","trure":"https://trureturing.org/research?q=rainbow","ulam":"https://www.ulam.ai/research/erdos810.pdf"}
for ident in ['1309.0133','2209.02180','2611.24564','DOI:10.1002/jgt.3190130302']:
 q='arXiv:'+ident if ident[0]!='D' else ident
 urls["sem"+ident]="https://api.semanticscholar.org/graph/v1/paper/"+q+"/citations?fields=title,externalIds,publicationDate,abstract&limit=1000"
 if ident[0]!='D':
  urls["ar"+ident]="https://arxiv.org/abs/"+ident
  urls["pdf"+ident]="https://arxiv.org/pdf/"+ident
 urls["oa"+ident]="https://api.openalex.org/works/doi:"+('10.48550/arXiv.'+ident if ident[0]!='D' else ident[4:])
for i,q in enumerate(['"Burr" "Graham" "Sós" "rainbow"','"rainbow" "four-cycle"','"rainbow" "Latin square"','"Erdos 810"','"nearly induced" "matching"','"fooling sets" "Burr"','"cross-free matching"','"Erdős 810"','"rainbow rectangles"','"Brown" "Sos" "7,4"']):
 urls["dc"+str(i)]='https://api.datacite.org/dois?query='+requests.utils.quote(q)+'&page[size]=100'
for i,q in enumerate(['Erdos 810','rainbow four-cycle','fooling set','rainbow C4']):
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
