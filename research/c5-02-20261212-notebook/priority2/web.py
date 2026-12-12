import pathlib,concurrent.futures,requests,json,urllib.parse as u
p=pathlib.Path('sources');p.mkdir(exist_ok=True)
q=u.quote
urls={'paper':'https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i1r8/pdf','later':'https://users.renyi.hu/~gyarfas/Cikkek/ar2erdos.pdf','author':'https://users.renyi.hu/~gyarfas/','s2':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.37236/1293/citations?fields=title,abstract,externalIds,publicationDate&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/10.37236/1293','zenodo':'https://zenodo.org/api/records?q='+q('"nearly bipartite"'),'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','disco':'https://mathdiscoveries.org/','aixiv':'https://aixiv.online/','ep':'https://www.erdosproblems.com/search?q=nearly%20bipartite','epday':'https://erdosproblemaday.com/','trure':'https://trureturing.org/','oa2':'https://api.openalex.org/works?search=nearly%20bipartite%20gyarfas&per_page=100','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22nearly%20bipartite%22&max_results=90','cross':'https://api.crossref.org/works/10.37236/1293','marshall':'https://api.github.com/repos/LeeMarshall1113/ai-math-results/releases?per_page=100'}
for i,v in enumerate(['"nearly bipartite"','"Fruit Salad" AND Gyarfas','"odd cycle transversal" AND "projective"','"totally odd" AND "subdivision"','prefix:10.83295 AND bipartite']):
 urls['dc'+str(i)]='https://api.datacite.org/dois?query='+q(v)+'&page%5Bsize%5D=50'
for i,v in enumerate(['nearly bipartite','Gyárfás','odd cycle transversal']):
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
for j,qry in enumerate(["creators.name:Gyárfás AND bipartite","\"Gyarfas\" AND \"odd cycles\"","\"half independent\" AND bipartite","\"odd K4\" AND \"cycles\""]): urls["extra"+str(j)]="https://api.datacite.org/dois?query="+q(qry)+"&page%5Bsize%5D=70"
if __name__=='__main__':
 with concurrent.futures.ThreadPoolExecutor(5) as ex:list(ex.map(get,urls.items()))
