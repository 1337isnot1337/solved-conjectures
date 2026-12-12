import concurrent.futures as cf, urllib.parse as p, urllib.request as r,pathlib,json,sys
u={'koelsch':'https://arxiv.org/pdf/2611.18907','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2611.18907/citations?fields=title,year,abstract','zen':'https://zenodo.org/api/records/24987657','ds':'https://darrion.net','cro':'https://api.crossref.org/works?query=Dobbertin%20exclude%20multiplicity%20APN&rows=100','oa':'https://api.openalex.org/works?search=Dobbertin%20exclude%20multiplicities&per_page=50','arxiv':'https://export.arxiv.org/api/query?search_query=ti:Dobbertin&sortBy=submittedDate&sortOrder=descending&max_results=100','aixiv':'https://aixiv.online/api/v1/search?q=Dobbertin'}
for i,q in enumerate(['"Dobbertin" "APN"','"Dobbertin" "multiplicity"','"Dobbertin" "Sidon"','"Mihaila" "Dobbertin"','"Dobbertin" "exclude"','"Dobbertin" "distance"']):
 for k,url in [('datacite','https://api.datacite.org/dois?page%5Bsize%5D=100&query='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  u[k+str(i)]=url+p.quote(q)
def go(kv):
 k,v=kv
 try:
  b=r.urlopen(r.Request(v,headers={'User-Agent':'ResearchPriorWorkCheck/1.0'}),timeout=18).read();pathlib.Path(k).write_bytes(b);print(k,len(b),flush=True)
 except Exception as e:print(k,e,flush=True)
with cf.ThreadPoolExecutor(4) as t:list(t.map(go,u.items()))
