source=open("prior1508.py").read().split("with F.ThreadPoolExecutor")[0].replace('screen1508','screenClique')
exec(source)
url.clear()
for j,q in enumerate(['"clique-free" "correspondence packing"','"clique-free" "independent transversals"','"independent transversal packing"', '"strong coloring" "forbidden clique"', '"correspondence packings"','"correspondence colouring" "forbidden clique"','"full correspondence packing"', '"packing" "Cambie" "Davies"','"packing" "K_r-free" "correspondence"','"packing correspondence colorings"','creators.name:Cambie']):
 url['dc'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
for j,q in enumerate(['"correspondence packing" "clique"','"Cames van Batenburg" "Conjecture 15"','"independent transversal packing"','"K_r-free" "transversals"','"AKS" "coloring" repo:1337isnot1337/solved-conjectures', '"packing" "clique-free" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:TheJustinSunPrize/awards repo:lefttosolve2/open-math-agents','"2110.05230"']):
 url['ghq'+str(j)]='gh:search/issues?per_page=80&q='+u.quote(q)
for j,q in enumerate(['clique-free','independent transversal','forbidden clique','correspondence coloring']):
 for a,b in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  url[a+str(j)]=b+u.quote(q)
url['dcnext']='https://api.datacite.org/dois?page%5Bnumber%5D=2&page%5Bsize%5D=100&query=creators.name%3ACambie'
url['arx']='https://export.arxiv.org/api/query?max_results=75&sortBy=submittedDate&search_query='+u.quote('all:"independent transversal" OR all:"correspondence packing"')
with F.ThreadPoolExecutor(max_workers=2) as ex: list(ex.map(save,url))
