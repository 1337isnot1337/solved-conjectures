import sys
import urllib.parse as u, requests as r, concurrent.futures as f, pathlib, subprocess
urls={'original.pdf':'https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf','caleshu':'https://api.github.com/repos/Caleshu/math-conjectures/contents/ResearchNotes/BressoudGoulden','marsh':'https://api.github.com/repos/Lee-Marshall/ai-math-results/releases','wikipedia':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','smara':'https://api.datacite.org/dois/10.5281/zenodo.24799614'}
for j,term in enumerate(['"tournamented major index"','Bressoud Goulden unimodality','"tournamented"','"Bressoud" "Goulden"','"tournamented major"']):
 q=u.quote(term)
 urls[f'dc{j}']='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=50'
 if j in (0,1,2):
  urls[f'cross{j}']='https://api.crossref.org/works?query.bibliographic='+q+'&rows=15&select=title,DOI'
 if j in (0,1,2,4):
  for nm,pat in [('hex','https://hexagonmath.org/api/v1/works?q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
   urls[f'{nm}{j}']=pat+u.quote(term.strip('"'))
for i,doi in enumerate(['10.1090/S0002-9947-1985-0797055-8','10.1016/0012-365X(88)90131-8']):
 urls['sem'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 urls['oa'+str(i)]='https://api.openalex.org/works/doi:'+doi
def run(k):
 try:
  a=r.get(urls[k],timeout=30,headers={'User-Agent':'SC-Math-Research (https://github.com/1337isnot1337/solved-conjectures)'})
  pathlib.Path(k).write_bytes(a.content);print(k,a.status_code,len(a.content),flush=True)
  if k.startswith('oa') and a.ok:
   urls['cites'+k]='https://api.openalex.org/works?filter=cites:'+a.json()['id'].split('/')[-1]+'&per_page=200'
   run('cites'+k)
  if k.endswith('.pdf') and a.content.startswith(b'%PDF'):subprocess.run([sys.executable,"-c", "import pymupdf,sys;open(sys.argv[1]+'.txt','w').write(''.join(p.get_text() for p in pymupdf.open(sys.argv[1])))",k])
 except Exception as e:print(k,str(e)[:130],flush=True)
with f.ThreadPoolExecutor(max_workers=2) as pool:list(pool.map(run,[k for k in urls if k not in ("original.pdf","wikipedia","smara")]))
