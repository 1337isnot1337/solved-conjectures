import concurrent.futures as cf, urllib.parse as p, urllib.request as r,pathlib,json,sys
u={"geneson":"https://arxiv.org/pdf/2609.25107","source":"https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf","fc":"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/349.lean"}
for i in ['349']:
 for k,url in [('ep','https://www.erdosproblems.com/'),('forum','https://www.erdosproblems.com/forum/thread/'),('ulam','https://www.ulam.ai/research/erdos'),('fc','https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/'),('day','https://erdosproblemaday.com/report/'),('aixiv','https://aixiv.online/api/v1/problems/erdos-')]:
  u[k+i]=url+i+{'ulam':'.pdf','fc':'.lean'}.get(k,'')
for i,q in enumerate(['"Erdos 349"','"Graham" "complete sequences"','"Geneson" "complete sequences"','"geometric progression" "complete sequence"','"subset sums" "van Doorn"']):
 for k,url in [('datacite','https://api.datacite.org/dois?page%5Bsize%5D=100&query='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  u[k+str(i)]=url+p.quote(q)
def go(kv):
 k,v=kv
 try:
  b=r.urlopen(r.Request(v,headers={'User-Agent':'ResearchPriorWorkCheck/1.0'}),timeout=18).read();pathlib.Path(k).write_bytes(b);print(k,len(b),flush=True)
 except Exception as e:print(k,e,flush=True)
with cf.ThreadPoolExecutor(4) as t:list(t.map(go,u.items()))
