import requests,os,concurrent.futures,urllib.parse,sys,json
def get(p):
 name,url=p
 try:
  r=requests.get(url,timeout=38);print(name,r.status_code,len(r.content),flush=True);open(name,'wb').write(r.content)
 except Exception as e:print(name,e,flush=True)
D={'p.pdf':'https://old.renyi.hu/~p_erdos/1965-02.pdf','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/963.lean','forum':'https://www.erdosproblems.com/forum/thread/963','report':'https://www.erdosproblemaday.com/report/963','mo':'https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=dissociated%20subset','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22dissociated%22&max_results=40&sortBy=submittedDate&sortOrder=descending','oa963':'https://api.openalex.org/works?search=%22dissociated%22%20%22distinct%20sums%22&per_page=50','s2':'https://api.semanticscholar.org/graph/v1/paper/search/bulk?query=Erdos+963+dissociated&fields=title,publicationDate,abstract','cf':'https://api.crossref.org/works?query.title=Erdos+963+dissociated+subset&rows=25'}
for i,t in enumerate(['"dissociated" AND "subset"','"Erdos 963"','"Erdős 963"','"Erdős Problem 963"','"dissociated" AND "distinct sums"','"dissociated" AND "real numbers"','"Erdős Problem #963"']):
 q=urllib.parse.quote(t)
 D['dc'+str(i)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=100&sort=-created'
 if i in [0,1,2]:
  D['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
  D['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q
json.dump(D,open('urls.json','w'))
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(get,D.items()))
D2={'dcv':'https://api.datacite.org/dois?query=prefix%3A10.83295%20AND%20dissociated&page%5Bsize%5D=100','dd':'https://api.datacite.org/dois?query=%22dissociated%20subset%22&page%5Bsize%5D=100&sort=-created','ulam.pdf':'https://www.ulam.ai/research/erdos963.pdf','claims':'https://www.erdosproblems.com/forum/thread/963/proof-claims','prob':'https://www.erdosproblems.com/963','plasma':'https://raw.githubusercontent.com/plasma-ai/erdos/bdb2d5d5baaee57fc2dfe588810e501d6063c745/wiki/theory/number_theory/L212_bounded_ratio_dissociated_subset/_proof.md','erwiki':'https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch','zenodo':'https://api.datacite.org/dois/10.5281/zenodo.24740084'}
with concurrent.futures.ThreadPoolExecutor(3) as e:list(e.map(get,D2.items()))
