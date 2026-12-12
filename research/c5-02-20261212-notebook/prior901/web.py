import pathlib,concurrent.futures,requests,json,urllib.parse as u
p=pathlib.Path('sources');p.mkdir(exist_ok=True)
q=u.quote
terms=['property B hypergraph','Erdős 901','Erdos Problem 901','non-two-colorable','two-colourable hypergraphs','Property B']
urls={'paper':'https://users.renyi.hu/~p_erdos/1975-34.pdf','source':'https://old.renyi.hu/~p_erdos/1975-34.pdf','author':'https://old.renyi.hu/~p_erdos/','ulam':'https://www.ulam.ai/research/erdos901.pdf','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/901.lean','zenodo':'https://zenodo.org/api/records?q='+q('"Property B"'),'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','disco':'https://mathdiscoveries.org/','aixiv':'https://aixiv.online/','ep':'https://www.erdosproblems.com/901','epf':'https://www.erdosproblems.com/forum/thread/901','epday':'https://erdosproblemaday.com/','trure':'https://trureturing.org/','oa2':'https://api.openalex.org/works?search=non%20two%20colorable%20hypergraph&per_page=100','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22non%20two%20colorable%20hypergraph%22&max_results=90','cross':'https://api.crossref.org/works?query.title=problems%20and%20results%20on%203-chromatic%20hypergraphs%20and%20some%20related%20questions&rows=2','marshall':'https://api.github.com/repos/LeeMarshall1113/ai-math-results/releases?per_page=100'}
for i,v in enumerate(terms+['"non-2-colorable"','"property B" AND hypergraphs','"3-chromatic hypergraphs"', 'prefix:10.83295 AND hypergraph','creators.name:Kozik AND hypergraph','"Erdős Problem 901"','"Erdos 901"','"uniform hypergraph" AND "two-colorable"','"Erdos-Lovasz" AND hypergraph','"minimal number of edges" AND hypergraph','"hypergraph two-coloring"','creators.name:Cherkashin AND "coloring"']):
 urls['dc'+str(i)]='https://api.datacite.org/dois?query='+q(v)+'&page%5Bsize%5D=60'
for i,v in enumerate(terms):
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(v)+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(v)
urls['site2']='https://erdosproblemaday.com/report/901'
urls['site3']='https://erdosproblems.ai/wiki/problems/set_systems/E0901'
urls['site4']='https://en.wikipedia.org/wiki/Property_B'
urls['site5']='https://www.renyi.hu/~lovasz/'
def get(t):
 k,url=t
 try:
  r=requests.get(url,timeout=24)
  (p/k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
  if k=='cross' and r.ok:
   first=r.json()['message']['items'][0]
   print(first.get('title'),first.get('DOI'))
   if '3-chromatic' in str(first.get('title')).lower():
    get(('oa','https://api.openalex.org/works/https://doi.org/'+first['DOI']))
    get(('s2','https://api.semanticscholar.org/graph/v1/paper/DOI:'+first['DOI']+'/citations?fields=title,abstract,externalIds,publicationDate&limit=1000'))
  if k=='oa' and r.ok:get(('oac','https://api.openalex.org/works?filter=cites:'+r.json()['id'].split('/')[-1]+'&per_page=200'))
 except Exception as e:print(k,str(e)[:115],flush=True)
if __name__=='__main__':
 with concurrent.futures.ThreadPoolExecutor(5) as ex:list(ex.map(get,urls.items()))
