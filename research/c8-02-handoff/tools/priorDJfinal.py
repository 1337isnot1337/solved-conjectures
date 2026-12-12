exec(open("prior1508.py").read().split("with F.ThreadPoolExecutor")[0].replace('screen1508','screenDJfinal'))
url={a:b for a,b in url.items() if a in {'openai','omega','aixiv','lee','discoveries'}}
url['frieze']='https://www.math.cmu.edu/~af1p/Texfiles/indgnp.pdf'
url['coe']='https://arxiv.org/abs/1007.1378v3'
slugs=['On the average size of independent sets in triangle-free graphs','"average size" "independent sets" triangle-free graph','"Davies" "Jenssen" "Perkins" "Roberts" "Conjecture"','"independence number" "occupancy fraction"','"maximum" "average" triangle-free ratio','"Davies" "Jenssen" "4/3"','"Ramsey" "triangle free" occupancy','"1606.01043"','"ratio" "triangle-free" "independent sets" "4/3"','"expandability" "independent sets"','"independent set" "maximum" "typical" "triangle-free"']
for j,q in enumerate(slugs):
 url['dc'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
for j,q in enumerate(['"1606.01043"','"Davies" "Jenssen" "average size"','"Davies" "Jenssen" "4/3"','"triangle-free" "average independent"','"occupancy" "independence" repo:1337isnot1337/solved-conjectures','"DJPR" "triangle-free"','"Davies" "Jenssen" "ratio" repo:the-omega-institute/trureturing repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards repo:google-deepmind/formal-conjectures','"Davies" "Jenssen" repo:leanprover-community/mathlib4','"average size" "independent" repo:1337isnot1337/solved-conjectures','"triangle-free" "independence number" repo:1337isnot1337/solved-conjectures','"independent sets" repo:Okidoki9903/unsolved-science','"4/35" "triangle-free" graph','"overlap" "independent sets" "girth"','"ratio" "triangle-free" repo:1337isnot1337/solved-conjectures','"extension" "independent set" repo:1337isnot1337/solved-conjectures']):
 url['iss'+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
for j,q in enumerate(['"Davies" "Jenssen" triangle-free','"average size" "independent sets"','"DJPR" "independent sets"']):
 url['gh'+str(j)]='gh:search/repositories?per_page=100&q='+u.quote(q)
for j,q in enumerate(['independent sets','triangle free graphs','Davies Jenssen','independence number']):
 for k,s in [('pal','https://data.palomar-registry.org/api/v1/results?q='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q=')]:url[k+str(j)]=s+u.quote(q)
url['sem']='https://api.semanticscholar.org/graph/v1/paper/ArXiv:1606.01043/citations?fields=title,abstract,externalIds,publicationDate&limit=1000'
url['cross']='https://api.crossref.org/works?rows=6&query.title='+u.quote(slugs[0])
url['oa']='https://api.openalex.org/works?per_page=5&search='+u.quote(slugs[0])
url['abs']='https://arxiv.org/abs/1606.01043'
url['arx']='https://export.arxiv.org/api/query?max_results=200&search_query='+u.quote('all:"triangle-free graphs" AND all:"independent sets"')
url['lse']='https://eprints.lse.ac.uk/86642/1/Davies_Average%20size%20of%20independent%20sets_2018.pdf'
url['will']='https://willperkins.org/'
url['jen']='https://www.maths.ox.ac.uk/people/matthew.jenssen'
url['erd']='https://www.erdosproblems.com/165'
url['day']='https://www.erdosproblemaday.com/report/165'
url['wiki']='https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics'
url['x']='https://x.com/search?q=DJPR%20independent%20sets'
url['em']='https://www.emergentmind.com/papers/1606.01043'
with F.ThreadPoolExecutor(3) as ex: list(ex.map(save,url))
