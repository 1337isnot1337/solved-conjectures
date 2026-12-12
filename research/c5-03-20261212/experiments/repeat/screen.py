import concurrent.futures as cf, urllib.parse as p, urllib.request as r,pathlib,json,sys
u={'orig':'https://doi.org/10.46298/hrj.1992.125','ef':'https://doi.org/10.1016/0022-314X(91)90083-N','ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.46298/hrj.1992.125/citations?fields=title,abstract,year&limit=1000','ss2':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/0022-314X(91)90083-N/citations?fields=title,abstract,year&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/10.46298/hrj.1992.125','crossref':'https://api.crossref.org/works?query=Erdos%20Freud%20Sidon%20one%20repeated%20sum&rows=50','report':'https://www.erdosproblemaday.com/report/864'}
for i in ['864']:
 for k,url in [('ep','https://www.erdosproblems.com/'),('forum','https://www.erdosproblems.com/forum/thread/'),('ulam','https://www.ulam.ai/research/erdos'),('fc','https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/'),('day','https://erdosproblemaday.com/report/'),('aixiv','https://aixiv.online/api/v1/problems/erdos-')]:
  u[k+i]=url+i+{'ulam':'.pdf','fc':'.lean'}.get(k,'')
for i,q in enumerate(['"Erdos 864"','"Sidon" "repeated sum"','"Freud" "Sidon"','"symmetric Sidon"','"Erdős" "one sum"']):
 for k,url in [('datacite','https://api.datacite.org/dois?page%5Bsize%5D=100&query='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  u[k+str(i)]=url+p.quote(q)
def go(kv):
 k,v=kv
 try:
  b=r.urlopen(r.Request(v,headers={'User-Agent':'ResearchPriorWorkCheck/1.0'}),timeout=18).read();pathlib.Path(k).write_bytes(b);print(k,len(b),flush=True)
 except Exception as e:print(k,e,flush=True)
with cf.ThreadPoolExecutor(4) as t:list(t.map(go,u.items()))
