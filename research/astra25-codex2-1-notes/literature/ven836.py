import os,sys,subprocess,json,concurrent.futures as cf,urllib.parse as u,pathlib,re,logging
logging.disable(logging.CRITICAL)
D=pathlib.Path(os.environ['D'])/sys.argv[1]
D.mkdir(exist_ok=True)
pairs=[('original','https://users.renyi.hu/~p_erdos/1982-11.pdf'),('forum','https://www.erdosproblems.com/forum/thread/75'),('statement','https://www.erdosproblems.com/75'),('ulam','https://www.ulam.ai/research/erdos75.pdf'),('aixiv','https://aixiv.online/problems/erdos-75'),('lh','https://arxiv.org/pdf/1902.08177'),('steiner','https://arxiv.org/pdf/2411.16465'),('formal','https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/75.lean'),('formal750','https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/750.lean'),('crossref','https://api.crossref.org/works?query.author=Hajnal%20Szemeredi%20Erdos&filter=from-pub-date:1981-01-01,until-pub-date:1983-12-31&rows=8'),('erweb','https://www.erdosproblems.com/forum/thread/750')]
for i,t in enumerate(['"Hall ratio"','"Erdos 75"','"chromatic number" "independent sets" "uncountable"','"uncountably chromatic"','"chromatic number" "Specker"','"Burling" "Hall ratio"','creators.name:Lambie-Hanson']):
 pairs.append(('datacite'+str(i),'https://api.datacite.org/dois?query='+u.quote(t)+'&page%5Bsize%5D=50'))
 if i<=3:pairs.append(('arxiv'+str(i),'https://export.arxiv.org/api/query?search_query='+u.quote('all:'+t)+'&max_results=100'))
for i,t in enumerate(['Erdős 75','Hall ratio','uncountable chromatic']):
 pairs+= [('palomar'+str(i),'https://data.palomar-registry.org/api/v1/results?q='+u.quote(t)),('hexagon'+str(i),'https://hexagonmath.org/api/v1/works?q='+u.quote(t)+'&per_page=100')]
def fetch(p):
 name,url=p
 proc=subprocess.run(['curl','-sSL','--max-time','55','-w','%{http_code}','-o',str(D/name),url],capture_output=True)
 print(name,proc.stdout.decode(),os.stat(D/name).st_size if (D/name).exists() else None,flush=True)
 if name=='crossref' and proc.stdout==b'200':
  for i in json.loads((D/name).read_text())['message']['items']:print(i.get('title'),i['DOI'],flush=True)
with cf.ThreadPoolExecutor(3) as pool:list(pool.map(fetch,pairs))
import pypdf
for name in ('original','ulam','lh','steiner'):
 if (D/name).exists() and (D/name).read_bytes()[:4]==b'%PDF':(D/(name+'.txt')).write_text('\n'.join(page.extract_text() for page in pypdf.PdfReader(D/name).pages))
