import requests,os,concurrent.futures,urllib.parse,sys,json
def get(p):
 name,url=p
 try:
  r=requests.get(url,timeout=38);print(name,r.status_code,len(r.content),flush=True);open(name,'wb').write(r.content)
 except Exception as e:print(name,e,flush=True)
D={'p.pdf':'https://www.renyi.hu/~p_erdos/1977-27.pdf','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/949.lean','omega':'https://api.github.com/repos/the-omega-institute/trureturing/issues/9836','forum':'https://www.erdosproblems.com/forum/thread/949','report':'https://www.erdosproblemaday.com/report/949','primary':'https://api.openalex.org/works/W2113268225','oa':'https://api.openalex.org/works?filter=cites:W2113268225&per_page=200','mo':'https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=sum-free%20continuum','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22sum-free%22&max_results=40&sortBy=submittedDate&sortOrder=descending','oa949':'https://api.openalex.org/works?search=%22sum-free%22%20%22singular%20continuum%22&per_page=50','s2':'https://api.semanticscholar.org/graph/v1/paper/search/bulk?query=Erdos+949+sum-free&fields=title,publicationDate,abstract','cf':'https://api.crossref.org/works?query.title=Erdos+949+sum-free+continuum&rows=25'}
for i,t in enumerate(['"sum-free" AND "continuum"','"Erdos 949"','"Erdős 949"','"Erdős Problem 949"','"sum-free" AND "singular cardinal"','"sum-free" AND "real line"','"Erdős Problem #949"']):
 q=urllib.parse.quote(t)
 D['dc'+str(i)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=100&sort=-created'
 if i in [0,1,2]:
  D['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
  D['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q
json.dump(D,open('urls.json','w'))
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(get,D.items()))
