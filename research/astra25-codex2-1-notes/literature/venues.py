import os,sys,subprocess,json,concurrent.futures as cf,urllib.parse as u,pathlib,re
D=pathlib.Path(os.environ['D'])/sys.argv[1]
D.mkdir(exist_ok=True)
pairs=[("semantic","https://api.semanticscholar.org/graph/v1/paper/DOI:10.37236/1293/citations?fields=title,externalIds,publicationDate,abstract&limit=1000"),("openalex","https://api.openalex.org/works/https://doi.org/10.37236/1293"),("author","https://users.renyi.hu/~gyarfas/Cikkek/ar2erdos.pdf"),("original","https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i1r8/pdf"),("wikipedia","https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics"),("openai","https://raw.githubusercontent.com/openai/math/main/CONTENTS.md"),('palomar','https://data.palomar-registry.org/api/v1/results?q=nearly%20bipartite'),('hexagon','https://hexagonmath.org/api/v1/works?q=nearly%20bipartite&per_page=100'),('arxiv','https://export.arxiv.org/api/query?search_query=all:%22nearly%20bipartite%22&max_results=100'),('openalextitles','https://api.openalex.org/works?search=%22nearly%20bipartite%22&per_page=100')]
for i,t in enumerate(['"nearly bipartite"','"Fruit Salad" Gyárfás','"odd cycle transversal" "Gyárfás"','creators.name:Gyárfás','"odd subdivision" "K4"']): pairs.append(('datacite'+str(i),'https://api.datacite.org/dois?query='+u.quote(t)+'&page%5Bsize%5D=50'))
def fetch(p):
 name,url=p
 proc=subprocess.run(['curl','-sSL','--max-time','45','-w','%{http_code}','-o',str(D/name),url],capture_output=True)
 print(name,proc.stdout.decode(),os.stat(D/name).st_size if (D/name).exists() else None,flush=True)
 if name=='openalex' and proc.stdout==b'200':
  wid=json.loads((D/name).read_text())['id'].split('/')[-1];fetch(('openalexcites','https://api.openalex.org/works?filter=cites:'+wid+'&per_page=200'))
with cf.ThreadPoolExecutor(3) as pool:list(pool.map(fetch,pairs))
for name in ('original','author'):
 if (D/name).exists() and (D/name).read_bytes()[:4]==b'%PDF':subprocess.run(['pdftotext','-layout',str(D/name),str(D/(name+'.txt'))])
for name,_ in pairs:
 try:b=json.loads((D/name).read_text())
 except:continue
 if name.startswith('datacite'):t=[v['attributes']['titles'][0]['title'] for v in b['data']]
 elif name=='semantic':t=[v['citingPaper']['title'] for v in b['data'] if v.get('citingPaper') and v['citingPaper']['title']]
 elif name.startswith('openalex') and 'results' in b:t=[v['title'] or '' for v in b['results']]
 else:continue
 (D/(name+'.titles')).write_text('\n'.join(t));print(name,len(t),flush=True)
