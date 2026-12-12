import requests,concurrent.futures,os,json,pathlib,time,sys
from urllib.parse import quote
P=pathlib.Path('.')
def call(pair):
 k,u=pair
 try:
  r=requests.get(u,timeout=50,headers={'User-Agent':'research-scope-check/1.0 (public mathematical scholarship)'})
  if r.ok and len(r.content)>0:(P/k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
 except Exception as e:print(k,str(e)[:120])
doi="10.1017/S0963548318000032"
q={"ssdoi":"https://api.semanticscholar.org/graph/v1/paper/DOI:"+doi+"/citations?fields=title,externalIds,publicationDate,abstract&limit=1000","ssref":"https://api.semanticscholar.org/graph/v1/paper/arXiv:1605.05599/citations?fields=title,externalIds,publicationDate,abstract&limit=1000","oa":"https://api.openalex.org/works/https://doi.org/"+doi,"oc":"https://api.opencitations.net/index/v2/citations/doi:"+doi,"wc":"https://woutercvb.github.io/","rk":"https://staff.fnwi.uva.nl/j.r.kang/","xiv":"https://arxiv.org/abs/1605.05599","cjournal":"https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/packing-graphs-of-bounded-codegree/95F60E36C02E097BF6C15DB74E6CA903","alg":"https://arxiv.org/abs/2612.10346","abss":"https://arxiv.org/abs/2607.17808","ix":"https://aixiv.online/search?q=packing%20graphs","opg":"https://raw.githubusercontent.com/graph-theory-AI/Graph-Theory-LLM-Proofs/main/attacks_opg/the_bollobas_eldridge_catlin_conjecture_on_graph_packing/output.md","lm":"https://raw.githubusercontent.com/graph-theory-AI/Graph-Theory-LLM-Proofs/main/attacks_landmark/the_bollobas_eldridge_catlin_conjecture_on_graph_packing/output.md"}
for i,t in enumerate(['"Packing graphs of bounded codegree"','"bounded codegree" AND "packing"','creators.name:Batenburg AND "packing"','creators.name:Kang AND "graph packing"','"S0963548318000032"','"1605.05599"','"packing" AND "Bollobás"','prefix:10.83295 AND "graph packing"','"bounded codegree" AND "logarithmic"']):
 q['srcdc'+str(i)]='https://api.datacite.org/dois?query='+quote(t)+'&page%5Bsize%5D=100'
for i,t in enumerate(['Batenburg','Packing graphs of bounded codegree','bounded codegree','1605.05599']):
 q['srcpal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(t)
 q['srchex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(t)+'&per_page=100'
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(call,q.items()))
if P.joinpath("oa").exists():
 wid=json.load(open("oa"))["id"].split("/")[-1]
 call(("ocites","https://api.openalex.org/works?filter=cites:"+wid+"&per_page=200"))
from bs4 import BeautifulSoup
for f in ["wc","rk","xiv","cjournal","alg","abss","ix"]:
 if P.joinpath(f).exists():open(f+'.txt','w').write(BeautifulSoup(open(f).read(),"html.parser").get_text("\n",strip=True))
for f in ["ssdoi","ssref"]:
 if P.joinpath(f).exists():
  for record in json.load(open(f)).get("data",[]): print(record["citingPaper"]["title"])
