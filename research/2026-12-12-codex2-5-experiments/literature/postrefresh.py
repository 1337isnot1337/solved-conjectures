import concurrent.futures as cf, urllib.parse as u, pathlib, subprocess, re, os
q=u.quote
urls={
'semsch':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.37236/1293/citations?fields=title,externalIds,publicationDate,abstract&limit=1000',
'openAlex':'https://api.openalex.org/works/https://doi.org/10.37236/1293',
'cross':'https://api.crossref.org/works/10.37236/1293',
'wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics',
'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md',
'trure':'https://trureturing.org','mathdisc':'https://mathdiscoveries.org',
'truretree':'https://api.github.com/repos/the-omega-institute/trureturing/git/trees/dev?recursive=1',
'principia':'https://api.github.com/repos/PrincipiaMathOrg/math-solutions/git/trees/main?recursive=1',
'erdos':'https://www.erdosproblems.com/search?q=nearly%20bipartite',
'erdos2':'https://www.erdosproblems.com/search?q=Gy%C3%A1rf%C3%A1s',
'lee':'https://api.github.com/repos/Lee-Marshall/ai-math-results/releases?per_page=100',
'valency':'https://api.datacite.org/dois?prefix=10.83295&query='+q('"Lagrangian density" "linear"'),
'crtopic':'https://api.crossref.org/works?rows=40&query.title='+q('nearly bipartite gyarfas odd cycles'),
}
for i,t in enumerate(['"Lagrangian density" "linear"','"Lagrangian perfect"','"1810.13077"','"Yan" "Peng" "Lagrangian"','"2209.13250"']):
 urls['datacite'+str(i)]='https://api.datacite.org/dois?page%5Bsize%5D=50&query='+q(t)
 if i in (0,1,3):
  for k,v in [('palomar','https://data.palomar-registry.org/api/v1/results?q='),('hexagon','https://hexagonmath.org/api/v1/works?per_page=100&q='),('arxiv','https://export.arxiv.org/api/query?max_results=50&search_query=all:')]:urls[k+str(i)]=v+q(t if k=='arxiv' else t.replace('"',''))
urls={k:v for k,v in urls.items() if k.startswith(("palomar","hexagon","datacite","arxiv"))}
for i,k in enumerate(("1810.13077","2209.13250")):
 urls["pdf"+str(i)]="https://arxiv.org/pdf/"+k+"v1"
 urls["cites"+str(i)]="https://api.semanticscholar.org/graph/v1/paper/arXiv:"+k+"/citations?fields=title,externalIds,publicationDate,abstract&limit=1000"
urls.update(journal="https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/j.disc.2019.03.024/citations?fields=title,externalIds,publicationDate,abstract&limit=1000",openAlex="https://api.openalex.org/works/https://doi.org/10.1016/j.disc.2019.03.024")
urls.pop("pdf0")
urls.pop("pdf1")
urls.update(steiner="https://api.datacite.org/dois?page%5Bsize%5D=50&query="+q('"Steiner triple system" "Turan density"'),cross="https://api.crossref.org/works?rows=40&query.title="+q("Steiner triple systems Turan density Lagrangian perfection"),valency="https://api.datacite.org/dois?prefix=10.83295&query=lagrangian")
def get(it):
 k,url=it
 p='recheck-full/'+k
 a=subprocess.run(['curl','-Ls','-w','%{http_code}','--max-time','140','-o',p,url],capture_output=True)
 if os.path.isfile(p):
  txt=open(p,'rb').read().decode(errors='replace')
  print(k,a.stdout.decode(),len(txt),flush=True)
  if k=='openAlex' and 'openalex.org/W' in txt:get(('openCites','https://api.openalex.org/works?per_page=200&filter=cites:'+re.findall('openalex.org/(W[0-9]+)',txt)[0]))
 else:print(k,a.stdout.decode(),'error',flush=True)
with cf.ThreadPoolExecutor(5) as pool: list(pool.map(get,urls.items()))
