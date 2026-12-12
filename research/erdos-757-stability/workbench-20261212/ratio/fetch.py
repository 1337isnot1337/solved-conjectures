import requests,json,pathlib,concurrent.futures as cf
urls={"ep":"https://www.erdosproblems.com/1013","ep1104":"https://www.erdosproblems.com/1104","forum":"https://www.erdosproblems.com/forum/thread/1013","forum1104":"https://www.erdosproblems.com/forum/thread/1104","ox":"https://www.renyi.hu/~p_erdos/1971-25.pdf","ulam":"https://www.ulam.ai/research/erdos1013.pdf","form":"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/1013.lean","euler":"https://oeis.org/A292528","epaday":"https://erdosproblemaday.com/report/1013","aixiv":"https://aixiv.online/?search=triangle-free","mathdisc":"https://mathdiscoveries.org","oai":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md","wiki":"https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics","new":"https://raw.githubusercontent.com/irreg/triangle-free-chromatic/27f99eb365f1ff65a462567267a2e27ef1fe8876/README.md"}
for ident in ['2510.19718','2107.12288','1707.07581']:
 urls["sem"+ident]="https://api.semanticscholar.org/graph/v1/paper/arXiv:"+ident+"/citations?fields=title,publicationDate,abstract&limit=1000"
 urls["ar"+ident]="https://arxiv.org/abs/"+ident
 urls["oa"+ident]="https://api.openalex.org/works/doi:10.48550/arXiv."+ident
for i,q in enumerate(['"triangle-free" "chromatic"','"triangle-free" "chromatic" "minimum order"','"Erdős 1013"','"triangle-free" "Mycielski"','"chromatic" "consecutive" "triangle free"','"Graver-Yackel"']):
 urls["dc"+str(i)]='https://api.datacite.org/dois?query='+requests.utils.quote(q)+'&page[size]=100'
for i,q in enumerate(['triangle-free','1013','chromatic']):
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q
def get(kv):
 k,v=kv
 try:
  r=requests.get(v,timeout=32);pathlib.Path(k).write_bytes(r.content);print(k,r.status_code,len(r.content),flush=True)
 except Exception as e:print(k,str(e)[:55],flush=True)
pathlib.Path('sources.json').write_text(json.dumps(urls))
with cf.ThreadPoolExecutor(4) as e:list(e.map(get,urls.items()))
