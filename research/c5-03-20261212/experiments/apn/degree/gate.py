import concurrent.futures as cf, urllib.parse as p, urllib.request as r,pathlib,json,sys
u={'2016':'https://eprint.iacr.org/2016/143.pdf','2025':'https://arxiv.org/pdf/2509.02280','2026':'https://arxiv.org/pdf/2609.35689','bch':'https://isitsolved.com/open/IIS-O-0243','carlet':'https://opencryptology.org/2020/1587/versions/20240114T061314Z.pdf','ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1109/TIT.2017.2757938/citations?fields=title,abstract,year&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/10.1109/TIT.2017.2757938','crossref':'https://api.crossref.org/works?query=APN%20algebraic%20degree%20modification%20function&rows=80','arxiv':'https://export.arxiv.org/api/query?search_query=ti:APN&sortBy=submittedDate&sortOrder=descending&max_results=100'}
for i,q in enumerate(['"APN" "degree"','"APN" "one point"','"Budaghyan" "Sun"','"almost perfect nonlinear"','"APN" "single"','"APN"']):
 for k,url in [('datacite','https://api.datacite.org/dois?page%5Bsize%5D=100&query='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  u[k+str(i)]=url+p.quote(q)
u.update({"2016":"https://opencryptology.org/2016/143/versions/20190225T172456Z.pdf","aixiv":"https://aixiv.online/api/v1/search?q=APN","zen":"https://zenodo.org/api/records?q=%22APN%22\&size=100","open":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md","wp":"https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics","ep":"https://www.erdosproblemaday.com/","ls":"https://mathdiscoveries.org/","oi":"https://www.erdosproblems.com/search?q=APN"})
def go(kv):
 k,v=kv
 try:
  b=r.urlopen(r.Request(v,headers={'User-Agent':'ResearchPriorWorkCheck/1.0'}),timeout=18).read();pathlib.Path(k).write_bytes(b);print(k,len(b),flush=True)
 except Exception as e:print(k,e,flush=True)
with cf.ThreadPoolExecutor(4) as t:list(t.map(go,u.items()))
