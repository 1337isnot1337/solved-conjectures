import requests,concurrent.futures,os,json,pathlib,time,sys
from urllib.parse import quote
P=pathlib.Path('.')
num='1011'
def call(pair):
 k,u=pair
 try:
  r=requests.get(u,timeout=25,headers={'User-Agent':'research-scope-check/1.0 (public mathematical scholarship)'})
  if r.ok and len(r.content)>0:(P/k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
 except Exception as e:print(k,str(e)[:80])
q={"problem":"https://www.erdosproblems.com/"+num,"forum":"https://www.erdosproblems.com/forum/thread/"+num,"claims":"https://www.erdosproblems.com/forum/thread/"+num+"/proof-claims","source.pdf":"https://www.renyi.hu/~p_erdos/1971-25.pdf","simonovits.pdf":"https://www.renyi.hu/~miki/SimSymmDM.pdf","ulam.pdf":"https://www.ulam.ai/research/erdos"+num+".pdf","daily":"https://www.erdosproblemaday.com/report/"+num,"aixiv.pdf":"https://aixiv.online/pdf/2612.03871","formal.lean":"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/"+num+".lean","openai":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md","wiki":"https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics","mathdisc":"https://mathdiscoveries.org/","pal":"https://data.palomar-registry.org/api/v1/results?q="+num,"hex":"https://hexagonmath.org/api/v1/works?q="+num+"&per_page=100","hex2":"https://hexagonmath.org/api/v1/works?q=triangle-free&per_page=100","kit":"https://raw.githubusercontent.com/KitaKen1/erdos-1011-lean/main/README.md","ty.pdf":"https://arxiv.org/pdf/1409.8665","ow":"https://api.openalex.org/works?search="+quote('Simonovits extremal graph problems and graph coloring'),"tyc":"https://api.openalex.org/works/https://doi.org/10.37236/4717"}
for i,term in enumerate(['"Erdos 1011"','"Erdős" AND "1011" AND "triangle"','"chromatic" AND "triangle-free" AND "threshold"','"rainbow independent sets"','"Strong Turán stability"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(term)+'&page%5Bsize%5D=50'
for i,s in enumerate(['arXiv:1409.8665','arXiv:2404.07486','DOI:10.1016/0012-365X(74)90032-8']):
 q['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+s+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(call,q.items()))
