import concurrent.futures as cf, urllib.parse as p, urllib.request as r,pathlib,json,sys
u={'feng':'https://arxiv.org/pdf/1109.1407','fengj':'https://ems.press/content/serial-article-files/32096?nt=1','ak':'https://arxiv.org/pdf/1103.4508','wiki':'https://erdosproblems.ai/wiki/problems/number_theory/E1096','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:1109.1407/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','ssak':'https://api.semanticscholar.org/graph/v1/paper/arXiv:1103.4508/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','cr':'https://api.crossref.org/works?query.title=On%20the%20topology%20of%20polynomials%20with%20bounded%20integer%20coefficients&rows=5','oa':'https://api.openalex.org/works?search=On%20the%20topology%20of%20polynomials%20with%20bounded%20integer%20coefficients&per_page=5','oa1':'https://api.openalex.org/works?search=Discrete%20spectra%20and%20Pisot%20numbers&per_page=5','oai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','left':'https://mathdiscoveries.org','author':'https://www.math.cuhk.edu.hk/~djfeng/','wp':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics'}
for i in ['1096']:
 for k,url in [('ep','https://www.erdosproblems.com/'),('forum','https://www.erdosproblems.com/forum/thread/'),('ulam','https://www.ulam.ai/research/erdos'),('fc','https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/'),('day','https://erdosproblemaday.com/report/'),('aixiv','https://aixiv.online/api/v1/problems/erdos-')]:
  u[k+i]=url+i+{'ulam':'.pdf','fc':'.lean'}.get(k,'')
for i,q in enumerate(['"Komornik" "Pisot"','"discrete spectra" "Pisot"','"Erdős" "limsup" "gaps"','"Erdős" "Komornik" "spectra"','"Feng" "bounded integer coefficients"','"Komornik" "golden ratio"']):
 for k,url in [('datacite','https://api.datacite.org/dois?page%5Bsize%5D=100&query='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  u[k+str(i)]=url+p.quote(q)
def go(kv):
 k,v=kv
 try:
  b=r.urlopen(r.Request(v,headers={'User-Agent':'ResearchPriorWorkCheck/1.0'}),timeout=18).read();pathlib.Path(k).write_bytes(b);print(k,len(b),flush=True)
 except Exception as e:print(k,e,flush=True)
with cf.ThreadPoolExecutor(4) as t:list(t.map(go,u.items()))
