import urllib.parse as u, requests as r, concurrent.futures as f, pathlib, subprocess
t='nearly bipartite'
q=u.quote('"'+t+'"')
urls={
'datacite':'https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=50',
'datacite2':'https://api.datacite.org/dois?query=Gyarfas%20bipartite%20conjecture&page%5Bsize%5D=50',
'sem':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.37236/1293/citations?fields=title,externalIds,publicationDate,abstract&limit=1000',
'oa':'https://api.openalex.org/works/doi:10.37236/1293',
'cross':'https://api.crossref.org/works?query.bibliographic='+q+'%20Gyarfas&rows=30&select=title,DOI',
'hex':'https://hexagonmath.org/api/v1/works?q=nearly%20bipartite&per_page=100',
'pal':'https://data.palomar-registry.org/api/v1/results?q=nearly%20bipartite',
'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md',
'report.pdf':'https://users.renyi.hu/~gyarfas/Cikkek/ar2erdos.pdf',
'fruit.pdf':'https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i1r8/pdf',
}
def run(k):
 try:
  a=r.get(urls[k],timeout=25)
  pathlib.Path(k).write_bytes(a.content);print(k,a.status_code,len(a.content),flush=True)
  if k=='oa' and a.ok:
   urls['cites']='https://api.openalex.org/works?filter=cites:'+a.json()['id'].split('/')[-1]+'&per_page=200'
   run('cites')
  if k.endswith('.pdf') and a.content.startswith(b'%PDF'):subprocess.run(['pdftotext',k,k+'.txt'])
 except Exception as e:print(k,str(e)[:130],flush=True)
with f.ThreadPoolExecutor(max_workers=5) as pool:list(pool.map(run,list(urls)))
