exec(open("prior1508.py").read().split("with F.ThreadPoolExecutor")[0].replace('screen1508','screenDK'))
url={k:url[k] for k in ['openai','wiki','discoveries','omega','day','aixiv','lee','author']}
for j,q in enumerate(['"Davies" "Kang" "occupancy fraction"','"hard-core model" "Caro-Wei"','"hard-core" "degree-sequence" "occupancy"','"Davies-Kang"','"hard-core model in graph theory"','"Caro-Wei" "fugacity"','"2605.05149"','"2501.03379"','"occupancy" "degree sequence" independent sets','prefix:10.83295 "hard core model" Davies']):
 url['dc'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
venues=' repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:TheJustinSunPrize/awards repo:lefttosolve2/open-math-agents repo:1337isnot1337/solved-conjectures'
for j,q in enumerate(['"2501.03379"','"2605.05149"','"Davies" "Kang" "hard-core"'+venues,'"Caro-Wei" "occupancy"','"Davies-Kang" "conjecture"','"occupancy fraction"'+venues,'"occupancy fraction" repo:leanprover-community/mathlib4','"Caro Wei"'+venues,'"Davies" "Kang" "occupancy"','"hard-core model" "degree sequence" "Caro"']):
 url['ghq'+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
for j,q in enumerate(['"Davies-Kang" conjecture','"Caro-Wei" hard-core','"hard-core model" graph theory Lean','"occupancy fraction" graph','"degree sequence" occupancy']):
 url['repos'+str(j)]='gh:search/repositories?per_page=100&q='+u.quote(q)
for j,q in enumerate(['Davies Kang','occupancy fraction','hard-core model','Caro Wei']):
 for a,b in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  url[a+str(j)]=b+u.quote(q)
for j,s in enumerate(['https://www.ewandavies.org/','https://www.math.ru.nl/~rosskang/publications.html','https://aixiv.online/search?q=occupancy+fraction','https://www.erdosproblems.com/search?q=Caro+Wei','https://www.jaehyeonseo.com/','https://sites.google.com/view/jaehyeonseo/home']):
 url['p'+str(j)]=s
for i,s in enumerate(['2501.03379','2605.05149']):
 for j,b in enumerate(['https://api.semanticscholar.org/graph/v1/paper/arXiv:'+s+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+s,'https://arxiv.org/abs/'+s,'https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.'+s]):
  url['a'+str(i)+str(j)]=b
url['arx']='https://export.arxiv.org/api/query?max_results=100&sortBy=submittedDate&search_query='+u.quote('all:"occupancy fraction" OR all:"hard-core model" AND all:"degree sequence"')
url['cross']='https://api.crossref.org/works?rows=100&query.title='+u.quote('hard-core model occupancy fraction degree sequence Davies Kang')
for k in ('lee2','gcai','gcllm','10mu','suvrit','mathlib'):
 d='../screen228/'+k+'.res'
 if os.path.isfile(d):os.symlink(d,k+'.res') if not os.path.lexists(k+'.res') else None
with F.ThreadPoolExecutor(max_workers=3) as ex: list(ex.map(save,url))
