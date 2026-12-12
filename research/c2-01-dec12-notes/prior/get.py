import concurrent.futures as cf, urllib.parse as u, subprocess
q=u.quote('"nearly bipartite"')
urls=dict(sem='https://api.semanticscholar.org/graph/v1/paper/DOI:10.37236/1293/citations?fields=title,externalIds,publicationDate,abstract&limit=1000', dc='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=50', dc2='https://api.datacite.org/dois?query=Gy%C3%A1rf%C3%A1s%20%22Fruit%20Salad%22&page%5Bsize%5D=50', hexa='https://hexagonmath.org/api/v1/works?q=nearly%20bipartite&per_page=100', pal='https://data.palomar-registry.org/api/v1/results?q=nearly%20bipartite', open='https://raw.githubusercontent.com/openai/math/main/CONTENTS.md',alex='https://api.openalex.org/works/https://doi.org/10.37236/1293',paper='https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i1r8/pdf',aut='https://users.renyi.hu/~gyarfas/Cikkek/ar2erdos.pdf',arx='https://export.arxiv.org/api/query?search_query=all:%22nearly%20bipartite%22&max_results=100',wiki='https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics',mathd='https://mathdiscoveries.org/',aix='https://aixiv.online/search?q=nearly%20bipartite',aday='https://www.erdosproblemaday.com/',ture='https://trureturing.org/')
def get(item):
 n,url=item
 status=subprocess.run(['curl','-LsS','--max-time','28','-o',n,'-w','%{http_code} %{size_download}',url],capture_output=True,text=True)
 print(n,status.stdout,status.stderr[:100],flush=True)
with cf.ThreadPoolExecutor(4) as p:list(p.map(get,urls.items()))
