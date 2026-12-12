import concurrent.futures as cf, urllib.parse as u, subprocess,json
q=u.quote
urls=dict(authpdf='https://web.math.princeton.edu/~nalon/PDFS/randomss6.pdf',auth='https://web.math.princeton.edu/~nalon/publications.html',auth2='https://huytuanpham.github.io/',pro='https://www.erdosproblems.com/788',forum='https://www.erdosproblems.com/forum/thread/788',aday='https://www.erdosproblemaday.com/problem/788',ulam='https://www.ulam.ai/research/erdos788.pdf',fc='https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/788.lean',omega='https://trureturing.org/research/',db='https://mathdb.com/p/370105/optimal-covering-conjecture-for-small-doubling-sumsets')
queries=['"random Cayley"','"covering" AND "sumsets"','"2509.02561"','"Alon" AND "Pham" AND "sumsets"','"small doubling" AND "sumsets"','"Cayley" AND prefix:10.83295','"sparse" AND "Cayley" AND "independence"', '"shattering" AND "sumsets"','"smallest non-sumset"']
ps=['2509.02561','2610.08629','2610.18859','2607.15269','2503.02100']
for i,doi in enumerate(['10.48550/arXiv.'+pid for pid in ps]):
 urls['c'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 urls['a'+str(i)]='https://api.openalex.org/works/https://doi.org/'+doi
for i,t in enumerate(queries):
 urls['dc'+str(i)]='https://api.datacite.org/dois?query='+q(t)+'&page%5Bsize%5D=100'
 if i>=3:continue
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(t)+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(t)
 urls['aix'+str(i)]='https://aixiv.online/search?q='+q(t)
 if i==0:urls['arx']='https://export.arxiv.org/api/query?search_query=all:'+q(t)+'&sortBy=submittedDate&sortOrder=descending&max_results=120'
for i,p in enumerate(ps):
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
