import requests,os,concurrent.futures,urllib.parse,sys,json
def get(p):
 name,url=p
 try:
  r=requests.get(url,timeout=38);print(name,r.status_code,len(r.content),flush=True);open(name,'wb').write(r.content)
 except Exception as e:print(name,e,flush=True)
D={}
for ar in ['2509.02280','2608.23888']:
 D[ar+'.pdf']='https://arxiv.org/pdf/'+ar
 D[ar]='https://arxiv.org/abs/'+ar
 D['s2'+ar]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+ar+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 D['oa'+ar]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+ar
D['journal']='https://link.springer.com/article/10.1007/s12095-026-00908-9'
D['journal.pdf']='https://link.springer.com/content/pdf/10.1007/s12095-026-00908-9.pdf'
D['oaj']='https://api.openalex.org/works/https://doi.org/10.1007/s12095-026-00908-9'
D['s2j']='https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s12095-026-00908-9/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
D['jref']='https://api.crossref.org/works/10.1007/s12095-026-00908-9'
D['arxiv']='https://export.arxiv.org/api/query?search_query=all:APN&max_results=100&sortBy=submittedDate&sortOrder=descending'
D['s2']='https://api.semanticscholar.org/graph/v1/paper/search/bulk?query=APN+exclude+multiplicities&fields=title,publicationDate,abstract'
D['crossref']='https://api.crossref.org/works?query.title=APN+exclude+multiplicities&rows=40'
D['mo']='https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=plateaued%20APN&filter=withbody'
D['oma']='https://raw.githubusercontent.com/openai/math/main/CONTENTS.md'
D['wiki']='https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics'
D['carlet']='https://www.math.univ-paris13.fr/~carlet/pubs'
D['mathdb']='https://mathdb.com/search?q=APN'
for i,t in enumerate(['"Mihaila" AND "Thornburgh"','"exclude multiplicities"','"plateaued APN"','"quadratic APN"','"APN functions" AND "lower bound"','prefix:10.83295 AND "APN"','"Thornburgh" AND "multiplicity"','"2509.02280"']):
 q=urllib.parse.quote(t)
 D['dc'+str(i)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=100&sort=-created'
 if i in [0,1,2,3]:
  D['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
  D['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q
json.dump(D,open('urls.json','w'))
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(get,D.items()))
