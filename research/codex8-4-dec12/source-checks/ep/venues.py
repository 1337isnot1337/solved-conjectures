import sys
import urllib.parse as u, requests as r, concurrent.futures as f, pathlib, subprocess
urls={'ed':'https://www.erdosproblems.com/734','forum':'https://www.erdosproblems.com/forum/thread/734','ulam.pdf':'https://www.ulam.ai/research/erdos734.pdf','original.pdf':'https://users.renyi.hu/~p_erdos/1978-42.pdf','er81.pdf':'https://users.renyi.hu/~p_erdos/1981-16.pdf','gy.pdf':'https://users.renyi.hu/~gyarfas/Cikkek/101_Gyarfas_ErdosProblemsOnIrregularitiesOfLineSizesAndPointDegrees.pdf','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics'}
for j,term in enumerate(['"Erdos 734"','"line sizes" Gyarfas','"block sizes" multiplicity Purdy','"pairwise balanced design" Erdős','"Erdős Problem 734"','"Erdős–Purdy"','"Erdős Problems on Irregularities"']):
 q=u.quote(term)
 urls[f'dc{j}']='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=50'
 if j in (1,2,3,6):
  urls[f'cross{j}']='https://api.crossref.org/works?query.bibliographic='+q+'&rows=15&select=title,DOI'
 if j in (0,1,3,4,5):
  for nm,pat in [('hex','https://hexagonmath.org/api/v1/works?q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
   urls[f'{nm}{j}']=pat+u.quote(term.strip('"').split('"')[0])+'&per_page=100'
def run(k):
 try:
  a=r.get(urls[k],timeout=25)
  pathlib.Path(k).write_bytes(a.content);print(k,a.status_code,len(a.content),flush=True)
  if k=='oa' and a.ok:
   urls['cites']='https://api.openalex.org/works?filter=cites:'+a.json()['id'].split('/')[-1]+'&per_page=200'
   run('cites')
  if k.endswith('.pdf') and a.content.startswith(b'%PDF'):subprocess.run([sys.executable,"-c", "import pymupdf,sys;open(sys.argv[1]+'.txt','w').write(''.join(p.get_text() for p in pymupdf.open(sys.argv[1])))",k])
 except Exception as e:print(k,str(e)[:130],flush=True)
with f.ThreadPoolExecutor(max_workers=5) as pool:list(pool.map(run,list(urls)))
