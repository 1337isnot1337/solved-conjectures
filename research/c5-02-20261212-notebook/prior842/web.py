import pathlib,concurrent.futures,requests,json,urllib.parse as u
p=pathlib.Path('sources');p.mkdir(exist_ok=True)
q=u.quote
urls={'paper':'https://arxiv.org/pdf/2406.12118','later':'https://arxiv.org/abs/2406.12118','author':'https://www.lanl.gov/people/nathan-lemons/','s2':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/j.disc.2025.114810/citations?fields=title,abstract,externalIds,publicationDate&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/10.1016/j.disc.2025.114810','zenodo':'https://zenodo.org/api/records?q='+q('"one-intersection"'),'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','disco':'https://mathdiscoveries.org/','aixiv':'https://aixiv.online/','ep':'https://www.erdosproblems.com/search?q=1-intersection%20graph','epday':'https://erdosproblemaday.com/','trure':'https://trureturing.org/','oa2':'https://api.openalex.org/works?search=1-intersection%20graph%20hypergraph&per_page=100','arxiv':'https://export.arxiv.org/api/query?search_query=all:%221-intersection%20graph%22&max_results=90','cross':'https://api.crossref.org/works/10.1016/j.disc.2025.114810','marshall':'https://api.github.com/repos/LeeMarshall1113/ai-math-results/releases?per_page=100'}
for i,v in enumerate(['"one-intersection"','"chromatic number" AND Lemons','"1-intersection graph" AND "hypergraph"','"Blázsik" AND "Lemons"','prefix:10.83295 AND hypergraph']):
 urls['dc'+str(i)]='https://api.datacite.org/dois?query='+q(v)+'&page%5Bsize%5D=50'
for i,v in enumerate(['one-intersection','Blázsik','1-intersection graph']):
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(v)+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(v)
def get(t):
 k,url=t
 try:
  r=requests.get(url,timeout=24)
  (p/k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
  if k=='oa' and r.ok: get(('oac','https://api.openalex.org/works?filter=cites:'+r.json()['id'].split('/')[-1]+'&per_page=200'))
 except Exception as e:print(k,str(e)[:115],flush=True)
for j,qry in enumerate(["creators.name:Blázsik AND hypergraph","\"Lemons\" AND \"odd intersection graph\"","\"chromatic Ramsey number\" AND hypergraph","\"weak coloring\" AND \"intersection graph\""]): urls["extra"+str(j)]="https://api.datacite.org/dois?query="+q(qry)+"&page%5Bsize%5D=70"
urls['ss2']='https://api.semanticscholar.org/graph/v1/paper/arXiv:2406.12118/citations?fields=title,abstract,externalIds,publicationDate&limit=1000'
urls['st3']='https://api.semanticscholar.org/graph/v1/paper/arXiv:1509.00551/citations?fields=title,abstract,externalIds,publicationDate&limit=1000'
for i,term in enumerate(['"1-intersection" AND hypergraph','creators.name:Lemons AND "intersection"', '"2406.12118"', 'creators.name:Blazsik AND color', '"chromatic Ramsey" AND stars', '"colouring" AND "one-intersection"']):
 urls["more"+str(i)]="https://api.datacite.org/dois?query="+q(term)+"&page%5Bsize%5D=75"
for i,term in enumerate(["Blazsik Lemons","1-intersection graph","2406.12118"]):
 urls['hx'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(term)+'&per_page=100'
 urls['pl'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(term)
if __name__=='__main__':
 with concurrent.futures.ThreadPoolExecutor(5) as ex:list(ex.map(get,urls.items()))
