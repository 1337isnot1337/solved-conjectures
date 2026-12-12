import requests,os,concurrent.futures,urllib.parse,sys,json
def get(p):
 name,url=p
 try:
  r=requests.get(url,timeout=38);print(name,r.status_code,len(r.content),flush=True);open(name,'wb').write(r.content)
 except Exception as e:print(name,e,flush=True)
D={'erdos.pdf':'https://users.renyi.hu/~p_erdos/1980-03.pdf','ruzsa.pdf':'https://link.springer.com/content/pdf/10.1007/BF01302934.pdf','s2ref':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/BF01302934/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oaj':'https://api.openalex.org/works/https://doi.org/10.1007/BF01302934','statement':'https://www.erdosproblems.com/1192','forum':'https://www.erdosproblems.com/forum/thread/1192','proofs':'https://www.erdosproblems.com/forum/thread/1192/proof-claims','fc':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/1192.lean','ad':'https://www.erdosproblemaday.com/report/1192','uly':'https://www.verdienste.com/erdos/1192','s2':'https://api.semanticscholar.org/graph/v1/paper/search/bulk?query=Ruzsa+additive+basis+representation+function&fields=title,publicationDate,abstract','s2r':'https://api.semanticscholar.org/graph/v1/paper/search/bulk?query=Erdos+1192+basis&fields=title,publicationDate,abstract','mathdis':'https://mathdiscoveries.org/','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','mo':'https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=thin%20additive%20basis&filter=withbody','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22additive%20bases%22&max_results=60&sortBy=submittedDate&sortOrder=descending','crossref':'https://api.crossref.org/works?query.title=Erdos+1192+additive+basis+representation&rows=40','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','wilder':'https://raw.githubusercontent.com/jaredwilder/erdos1192-representation-energy/main/README.md'}
for z in ['24896112','24988780']:D['z'+z]='https://zenodo.org/api/records/'+z
for i,t in enumerate(['"1192" AND "Erdős"','"1192" AND "Erdos"','"square-mean" AND "basis"','"thin additive basis"','"representation function" AND "Erdős"','"Ruzsa" AND "additive basis"','"additive bases" AND "energy"','"additive basis" AND "order three"','"1192" AND "representation"','prefix:10.83295 AND "basis"','"1192" AND "Ruzsa"']):
 q=urllib.parse.quote(t)
 D['dc'+str(i)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=100&sort=-created'
for i,t in enumerate(['Erdos problem 1192','1192','square mean basis','representation function','Ruzsa','additive basis']):
 q=urllib.parse.quote(t)
 D['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
 D['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q
json.dump(D,open('urls.json','w'))
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(get,D.items()))
