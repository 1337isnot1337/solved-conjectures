exec(open("prior1508.py").read().split("with F.ThreadPoolExecutor")[0].replace('screen1508','screenDKfinal'))
url={k:url[k] for k in ['openai','discoveries','omega','day','aixiv','lee','author']}
for j,q in enumerate(['"hard-core" "occupancy" "Caro"','"Davies" "Kang" "occupancy fraction"','"weighted" "hard-core" "degree sequence"','"hard-core model in graph theory"']):
 url['dc'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
for j,s in enumerate(['2501.03379','2605.05149','2505.13396','2602.02450','2608.17920']):
 url['sem'+str(j)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+s+'/citations?fields=title,abstract,externalIds,publicationDate&limit=1000'
 url['abs'+str(j)]='https://arxiv.org/abs/'+s
for j,q in enumerate(['"occupancy" repo:1337isnot1337/solved-conjectures','"2501.03379"','"2605.05149"','"Davies and Kang" "occupancy"','"Caro-Wei" "occupancy"','"occupancy" repo:the-omega-institute/trureturing created:>=2026-10-01','"hard-core model" "degree-sequence"','"occupancy" repo:leanprover-community/mathlib4 repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards']):
 url['iss'+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
for j,q in enumerate(['hard-core model','occupancy fraction','Davies Kang']):
 for a,b in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  url[a+str(j)]=b+u.quote(q)
for j,i in enumerate(["W4406186648","W7160539302"]):
 url["cit"+str(j)]="https://api.openalex.org/works?filter=cites:"+i+"&per_page=100"
url['ed']='https://www.ewandavies.org/'
url['rk']='https://staff.science.uva.nl/j.r.kang/'
url['em']='https://www.emergentmind.com/open-problems/hard-core-caro-wei-occupancy-conjecture'
url['cross']='https://api.crossref.org/works?rows=12&query.bibliographic='+u.quote("The hard-core model in graph theory Davies Ross Kang")
url['wiki']='https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics'
with F.ThreadPoolExecutor(max_workers=3) as ex:list(ex.map(save,url))
