import pathlib,concurrent.futures,requests,json,urllib.parse as u
p=pathlib.Path('sources');p.mkdir(exist_ok=True)
q=u.quote
terms=['uncountable chromatic','Hall ratio','Erdos problem 75','Erdős Hajnal Szemerédi','uncountably chromatic','Burling graphs']
urls={'paper':'https://users.renyi.hu/~p_erdos/1982-11.pdf','source':'https://old.renyi.hu/~p_erdos/1982-11.pdf','author':'https://old.renyi.hu/~p_erdos/','ulam':'https://www.ulam.ai/research/erdos75.pdf','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/75.lean','zenodo':'https://zenodo.org/api/records?q='+q('"uncountably chromatic"'),'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','disco':'https://mathdiscoveries.org/','aixiv':'https://aixiv.online/','ep':'https://www.erdosproblems.com/75','epf':'https://www.erdosproblems.com/forum/thread/75','epday':'https://erdosproblemaday.com/','trure':'https://trureturing.org/','oa2':'https://api.openalex.org/works?search=uncountably%20chromatic&per_page=100','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22uncountably%20chromatic%22&max_results=90','cross':'https://api.crossref.org/works?query.title=on%20almost%20bipartite%20large%20chromatic%20graphs&rows=2','marshall':'https://api.github.com/repos/LeeMarshall1113/ai-math-results/releases?per_page=100'}
for i,v in enumerate(terms+['"On almost bipartite large chromatic"','"independence ratio" AND "uncountable"','"uncountably chromatic" AND "independent"','prefix:10.83295 AND chromatic','creators.name:Hajnal AND "chromatic"','"Erdős 75"','"Erdos 75"','"chromatic" AND "Specker graphs"','"linear independence ratio"']):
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
   if 'almost bipartite' in str(first.get('title')).lower():
    get(('oa','https://api.openalex.org/works/https://doi.org/'+first['DOI']))
    get(('s2','https://api.semanticscholar.org/graph/v1/paper/DOI:'+first['DOI']+'/citations?fields=title,abstract,externalIds,publicationDate&limit=1000'))
  if k=='oa' and r.ok:get(('oac','https://api.openalex.org/works?filter=cites:'+r.json()['id'].split('/')[-1]+'&per_page=200'))
 except Exception as e:print(k,str(e)[:115],flush=True)
if __name__=='__main__':
 with concurrent.futures.ThreadPoolExecutor(5) as ex:list(ex.map(get,urls.items()))
