import concurrent.futures as cf, urllib.parse as p, urllib.request as r,pathlib,json,sys
u={'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','md':'https://mathdiscoveries.org','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','paper':'https://users.renyi.hu/~p_erdos/1984-11.pdf','alex':'https://arxiv.org/pdf/2510.19804','alex2':'https://arxiv.org/pdf/2604.25214','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2510.19804/citations?fields=title,abstract,year','arxiv':'https://export.arxiv.org/api/query?search_query=ti:sidon&sortBy=submittedDate&sortOrder=descending&max_results=100','oa':'https://api.openalex.org/works?search=extension%20sidon%20sets%20Erdos&per_page=50','crossref':'https://api.crossref.org/works?query=extension%20sidon%20sets%20Erdos&rows=50'}
for i in ['44','329']:
 for k,url in [('ep','https://www.erdosproblems.com/'),('forum','https://www.erdosproblems.com/forum/thread/'),('ulam','https://www.ulam.ai/research/erdos'),('fc','https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/'),('day','https://erdosproblemaday.com/report/'),('aixiv','https://aixiv.online/api/v1/problems/erdos-')]:
  u[k+i]=url+i+{'ulam':'.pdf','fc':'.lean'}.get(k,'')
for i,q in enumerate(['"Sidon" "extension"','"Sidon" "density"','"Erdos 44"','"Erdos 329"','Sidon']):
 for k,url in [('datacite','https://api.datacite.org/dois?page%5Bsize%5D=100&query='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  u[k+str(i)]=url+p.quote(q)
def go(kv):
 k,v=kv
 try:
  b=r.urlopen(r.Request(v,headers={'User-Agent':'ResearchPriorWorkCheck/1.0'}),timeout=18).read();pathlib.Path(k).write_bytes(b);print(k,len(b),flush=True)
 except Exception as e:print(k,e,flush=True)
with cf.ThreadPoolExecutor(4) as t:list(t.map(go,u.items()))
