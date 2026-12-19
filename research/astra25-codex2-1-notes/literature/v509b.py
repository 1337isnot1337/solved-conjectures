import os,sys,subprocess,json,concurrent.futures as cf,urllib.parse as u,pathlib,re,logging
logging.disable(logging.CRITICAL)
D=pathlib.Path(os.environ['D'])/sys.argv[1]
D.mkdir(exist_ok=True)
pairs=[('original','https://users.renyi.hu/~p_erdos/1961-22.pdf'),('forum','https://www.erdosproblems.com/forum/thread/509'),('statement','https://www.erdosproblems.com/509'),('ulam','https://www.ulam.ai/research/erdos509.pdf'),('aixiv','https://aixiv.online/problems/erdos-509'),('cooke','https://raw.githubusercontent.com/kmcooke22/Erdos-509/main/lemniscate_covering.pdf'),('ai','https://erdosproblems.ai/wiki/problems/polynomials/E0509'),('formal','https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/509.lean'),('semantic','https://api.semanticscholar.org/graph/v1/paper/DOI:10.1307/mmj/1028998561/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'),('openalex','https://api.openalex.org/works/https://doi.org/10.1307/mmj/1028998561'),('eday','https://www.erdosproblemaday.com/509'),('crossreg','https://api.crossref.org/works?query.title=covering%20lemniscates%20disks&rows=20'),('tt','https://trureturing.org/research'),('orb','https://api.github.com/repos/kmcooke22/Erdos-509/contents'),('formal_web','https://www.theoremdb.org/search?q=lemniscates')]
for i,t in enumerate(['"lemniscate" "covering"','"Erdos 509"','"Cartan" "lemniscates"','"lemniscates" "Piranian"','"logarithmic capacity" "Hausdorff content"','creators.name:Pommerenke','creators.name:Piranian','"inverse images" "disk coverings"','"lemniscates" "rotational symmetry"','"lemniscate" "quadratic composition"','"disk covering" "Erdős"']):
 pairs.append(('datacite'+str(i),'https://api.datacite.org/dois?query='+u.quote(t)+'&page%5Bsize%5D=50'))
 if i in (0,2,4):pairs.append(('arxiv'+str(i),'https://export.arxiv.org/api/query?search_query='+u.quote('all:'+t.replace('" "',' " AND all:"'))+'&max_results=100'))
for i,t in enumerate(['Erdős 509','lemniscate','Cartan covering']):
 pairs+= [('palomar'+str(i),'https://data.palomar-registry.org/api/v1/results?q='+u.quote(t)),('hexagon'+str(i),'https://hexagonmath.org/api/v1/works?q='+u.quote(t)+'&per_page=100')]
def fetch(p):
 name,url=p
 proc=subprocess.run(['curl','-sSL','--max-time','35','-w','%{http_code}','-o',str(D/name),url],capture_output=True)
 print(name,proc.stdout.decode(),os.stat(D/name).st_size if (D/name).exists() else None,flush=True)
 if name=='openalex' and proc.stdout==b'200':
  wid=json.loads((D/name).read_text())['id'].split('/')[-1];fetch(('openalexcites','https://api.openalex.org/works?filter=cites:'+wid+'&per_page=200'))
with cf.ThreadPoolExecutor(4) as pool:list(pool.map(fetch,pairs))
import pypdf
for name in ('original','ulam','cooke'):
 if (D/name).exists() and (D/name).read_bytes()[:4]==b'%PDF':(D/(name+'.txt')).write_text('\n'.join(page.extract_text() for page in pypdf.PdfReader(D/name).pages))
