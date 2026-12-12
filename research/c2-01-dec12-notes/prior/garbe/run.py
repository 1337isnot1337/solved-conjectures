import concurrent.futures as cf, urllib.parse as u, subprocess
q=u.quote('"Moore bound"')
urls=dict(sem='https://api.semanticscholar.org/graph/v1/paper/arXiv:2611.26037/citations?fields=title,externalIds,publicationDate,abstract&limit=1000', dc='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=75', dc2='https://api.datacite.org/dois?query=Garbe%20AND%20Moore&page%5Bsize%5D=50', hexa='https://hexagonmath.org/api/v1/works?q=Moore%20bound&per_page=100', pal='https://data.palomar-registry.org/api/v1/results?q=Moore%20bound',alex='https://api.openalex.org/works/https://doi.org/10.48550/arxiv.2611.26037',paper='https://arxiv.org/pdf/2611.26037',aut='https://arxiv.org/abs/2611.26037',arx='https://export.arxiv.org/api/query?search_query=all:%22Moore%20bound%22&sortBy=submittedDate&sortOrder=descending&max_results=40',aix='https://aixiv.online/search?q=Moore%20bound',dc3='https://api.datacite.org/dois?query=%22degree-diameter%22%20AND%20defect&page%5Bsize%5D=50')
def get(item):
 n,url=item
 status=subprocess.run(['curl','-LsS','--max-time','28','-o',n,'-w','%{http_code} %{size_download}',url],capture_output=True,text=True)
 print(n,status.stdout,status.stderr[:100],flush=True)
with cf.ThreadPoolExecutor(4) as p:list(p.map(get,urls.items()))
