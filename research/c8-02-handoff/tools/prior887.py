exec(open("prior1508.py").read().split("with F.ThreadPoolExecutor")[0].replace('screen1508','screen887'))
url.clear()
for j,q in enumerate(['"proper conflict-free"','"proper conflict free" coloring','"proper conflict free" colouring','"Caro" "Petruševski"','"Petruševski" "Škrekovski" "coloring"','"conflict free" "maximum degree"','"conflict-free" "chromatic"','"2203.01088"','"2401.02155"']):
 url['dc'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
for j,q in enumerate(['"proper conflict-free" in:title,body','"proper conflict free" in:title,body','"Caro" "Petruševski" in:body','"2203.01088"','"2401.02155"','"proper conflict-free" repo:1337isnot1337/solved-conjectures','"conflict-free" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards', '"10.1016/j.disc.2022.113221"', '"proper conflict-free" in:comments repo:1337isnot1337/solved-conjectures']):
 url['ghq'+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
for j,q in enumerate(['"proper conflict-free"', '"PCF coloring"', '"conflict-free coloring" graph','"conflict free colouring"']):
 url['ghr'+str(j)]='gh:search/repositories?per_page=100&q='+u.quote(q)
for j,q in enumerate(['proper conflict-free','conflict free coloring','Petruševski','Caro Škrekovski']):
 for a,b in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  url[a+str(j)]=b+u.quote(q)
for j,d in enumerate(['10.1016/j.disc.2022.113221','10.1002/rsa.21285','10.1137/23M1563281']):
 for k,s in {'cr':'https://api.crossref.org/works/'+d,'oa':'https://api.openalex.org/works/https://doi.org/'+d,'ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:'+d+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oc':'https://api.opencitations.net/index/v2/citations/doi:'+d}.items():url[k+str(j)]=s
for id in ['2203.01088','2401.02155','2211.02818','2212.08936','2610.41668']:url[id]='https://arxiv.org/pdf/'+id
url.update({'arx':'https://export.arxiv.org/api/query?max_results=100&sortBy=submittedDate&search_query='+u.quote('all:"proper conflict-free" OR all:"conflict-free proper"'),'cross':'https://api.crossref.org/works?rows=100&query.title=proper+conflict+free+coloring&select=DOI,title,published','er':'https://www.erdosproblems.com/search?q=proper+conflict-free','ai':'https://aixiv.online/search?q=proper+conflict-free','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','math':'https://mathdiscoveries.org/','val':'https://api.datacite.org/dois?prefix=10.83295&query='+u.quote('"conflict-free"'),'issue':'gh:repos/1337isnot1337/solved-conjectures/issues/887','comments':'gh:repos/1337isnot1337/solved-conjectures/issues/887/comments?per_page=100'})
with F.ThreadPoolExecutor(max_workers=3) as ex:list(ex.map(save,url))
