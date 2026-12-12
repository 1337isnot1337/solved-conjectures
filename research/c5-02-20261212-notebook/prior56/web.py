import pathlib,concurrent.futures,requests,json,urllib.parse as u
p=pathlib.Path('sources');p.mkdir(exist_ok=True)
q=u.quote
terms=['Gyires','Minc conjecture 20','permanent ratio','Gram permanent','doubly stochastic permanent']
urls={'paper':'https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf','source':'https://yair-lavi.com/mincs-list/conjecture-20/index.html','author':'https://users.monash.edu.au/~iwanless/papers/','papex':'https://papex.org/problems/gyires-permanent-ratio-conjecture','zenodo':'https://zenodo.org/api/records?q='+q('Gyires permanent'),'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','disco':'https://mathdiscoveries.org/','aixiv':'https://aixiv.online/problems/gyiress-permanent-conjecture','ep':'https://www.erdosproblems.com/search?q=Gyires','epday':'https://erdosproblemaday.com/','trure':'https://trureturing.org/','oa2':'https://api.openalex.org/works?search=Gyires+permanent&per_page=100','arxiv':'https://export.arxiv.org/api/query?search_query=all:Gyires+AND+all:permanent&max_results=90','cross':'https://api.crossref.org/works?query.title=An+update+on+Minc%27s+survey+of+open+problems+involving+permanents&rows=2','marshall':'https://api.github.com/repos/LeeMarshall1113/ai-math-results/releases?per_page=100','cross2':'https://api.crossref.org/works?query=Gyires+permanent+doubly+stochastic&rows=50'}
for i,v in enumerate(terms+['"doubly stochastic" AND permanent','"permanent" AND "Birkhoff"', 'prefix:10.83295 AND permanent','creators.name:Gyires','"Gyires" AND permanent','"Minc" AND "permanents"','"permanental" AND "inequality"']):
 urls['dc'+str(i)]='https://api.datacite.org/dois?query='+q(v)+'&page%5Bsize%5D=60'
for i,v in enumerate(terms):
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(v)+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(v)
def get(t):
 k,url=t
 try:
  r=requests.get(url,timeout=24)
  (p/k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
  if k=='cross' and r.ok:
   first=r.json()['message']['items'][0]
   print(first.get('title'),first.get('DOI'))
   if 'minc' in str(first.get('title')).lower():
    get(('oa','https://api.openalex.org/works/https://doi.org/'+first['DOI']))
    get(('s2','https://api.semanticscholar.org/graph/v1/paper/DOI:'+first['DOI']+'/citations?fields=title,abstract,externalIds,publicationDate&limit=1000'))
  if k=='oa' and r.ok:get(('oac','https://api.openalex.org/works?filter=cites:'+r.json()['id'].split('/')[-1]+'&per_page=200'))
 except Exception as e:print(k,str(e)[:115],flush=True)
if __name__=='__main__':
 with concurrent.futures.ThreadPoolExecutor(3) as ex:list(ex.map(get,urls.items()))
