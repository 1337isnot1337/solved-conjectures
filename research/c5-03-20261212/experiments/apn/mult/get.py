import concurrent.futures as cf, urllib.parse as p, urllib.request as r,pathlib,json,sys
u={'mt':'https://arxiv.org/abs/2509.02280','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2509.02280/citations?fields=title,year,abstract','paper':'https://link.springer.com/article/10.1007/s12095-026-00908-9','crossref':'https://api.crossref.org/works?query=exclude%20multiplicities%20APN%20plateaued&rows=80','oa':'https://api.openalex.org/works/https://doi.org/10.1007/s12095-026-00908-9','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22exclude%20multiplicities%22&max_results=100'}
for i,q in enumerate(['"exclude multiplicities"','"Mihaila" "Thornburgh"','"plateaued" "APN"','"ortho-derivative"','"exclude multiplicity"']):
 for k,url in [('datacite','https://api.datacite.org/dois?page%5Bsize%5D=100&query='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  u[k+str(i)]=url+p.quote(q)
def go(kv):
 k,v=kv
 try:
  b=r.urlopen(r.Request(v,headers={'User-Agent':'ResearchPriorWorkCheck/1.0'}),timeout=18).read();pathlib.Path(k).write_bytes(b);print(k,len(b),flush=True)
 except Exception as e:print(k,e,flush=True)
with cf.ThreadPoolExecutor(4) as t:list(t.map(go,u.items()))
