import concurrent.futures as cf, urllib.parse as u, subprocess,json
q=u.quote
urls=dict(ems="https://ems.press/content/serial-article-files/49476",vase="https://api.datacite.org/dois/10.5281/zenodo.25090762",ver="https://zenodo.org/api/records/25090762",auth="https://jfsmath.github.io/publications.html",auth2="https://www.math.umd.edu/~rvbalan/PAPERS/papers.html",balan="https://math.umd.edu/~rvbalan/PRESENTATIONS/RaduBalan_JMM2026_ILAS.pdf")
queries=['"Balan-Jiang"','"positive factorization"','"positive semidefinite" AND "entrywise"','"Bandeira" AND "Steinerberger" AND "Balan"','"positive semidefinite" AND "summable entries"','"Balan-Jiang" AND prefix:10.83295','"factorization" AND "Balan" AND Jiang','"gamma" AND "entrywise" AND "matrix"']
for i,doi in enumerate(["10.48550/arXiv.2405.06154","10.48550/arXiv.2409.20372","10.5281/zenodo.25090762","10.1016/j.acha.2024.101725"]):
 urls['c'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 urls['a'+str(i)]='https://api.openalex.org/works/https://doi.org/'+doi
for i,t in enumerate(queries):
 urls['dc'+str(i)]='https://api.datacite.org/dois?query='+q(t)+'&page%5Bsize%5D=100'
 if i>=3:continue
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(t)+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(t)
 urls['aix'+str(i)]='https://aixiv.online/search?q='+q(t)
 if i==0:urls['arx']='https://export.arxiv.org/api/query?search_query=all:'+q(t)+'&sortBy=submittedDate&sortOrder=descending&max_results=120'
for i,p in enumerate(["2405.06154","2409.20372","2002.00879"]):
 urls['px'+str(i)]='https://arxiv.org/pdf/'+p
 urls['pc'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+p+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
def get(item):
 n,url=item
 status=subprocess.run(['curl','-LsS','--max-time','28','-o',n,'-w','%{http_code} %{size_download}',url],capture_output=True,text=True)
 print(n,status.stdout,status.stderr[:100],flush=True)
with cf.ThreadPoolExecutor(4) as p:list(p.map(get,urls.items()))
for i in range(15):
 try: oid=json.load(open('a'+str(i)))['id'].split('/')[-1]
 except: continue
 get(('ac'+str(i),'https://api.openalex.org/works?filter=cites:'+oid+'&per_page=200'))
