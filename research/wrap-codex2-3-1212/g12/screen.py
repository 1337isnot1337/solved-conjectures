import requests,os,concurrent.futures,urllib.parse,sys,json
def get(p):
 name,url=p
 try:
  r=requests.get(url,timeout=38);print(name,r.status_code,len(r.content),flush=True);open(name,'wb').write(r.content)
 except Exception as e:print(name,e,flush=True)
D={'g.pdf':'https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf','rossman.pdf':'https://users.cs.duke.edu/~br148/sidorenko-mobius.pdf','aix':'https://aixiv.online/problems/sidorenkos-conjecture-for-mobius-ladder-k-5-5-c-10','pw.pdf':'https://aixiv.online/pdf/2612.03342','pw':'https://aixiv.online/abs/2612.03342','zenodo':'https://api.datacite.org/dois/10.5281/zenodo.25018435','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','mathdb':'https://mathdb.com/search?q=Sidorenko','arxiv':'https://export.arxiv.org/api/query?search_query=all:sidorenko&max_results=30&sortBy=submittedDate&sortOrder=descending','green':'https://people.maths.ox.ac.uk/greenbj/','openalex':'https://api.openalex.org/works?search=Sidorenko%20Mobius%20ladder&per_page=50','s2':'https://api.semanticscholar.org/graph/v1/paper/search/bulk?query=Sidorenko+ladder&fields=title,publicationDate,abstract','crossref':'https://api.crossref.org/works?query.title=Sidorenko%20Mobius%20ladder&rows=50'}
for i,t in enumerate(['Sidorenko Möbius ladder','Sidorenko Mobius ladder','"Sidorenko"','"Cayley" "Sidorenko"','prefix:10.83295 AND Sidorenko','"Green 12"','"K5,5" "Sidorenko"','"Sidorenko" AND creators.name:Peng']):
 q=urllib.parse.quote(t)
 D['datacite'+str(i)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=100&sort=-created'
 if i in [1,2,5]:
  D['hexagon'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
  D['palomar'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q
for ar in ['2507.15723','2606.23018','2606.15368']:
 D['s2'+ar]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+ar+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 D['oa'+ar]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+ar
json.dump(D,open('urls.json','w'))
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(get,D.items()))
