source=open("prior1508.py").read().split("with F.ThreadPoolExecutor")[0].replace('screen1508','screenStrong')
exec(source)
url.clear()
doi='10.1007/s00493-007-2086-y'
lin='10.1017/S0963548318000561'
url.update({'abz':'https://math.haifa.ac.il/berger/weightedisrs.ps','abzpdf':'https://link.springer.com/content/pdf/'+doi+'.pdf','journal':'https://link.springer.com/article/'+doi,'abzpub':'https://math.haifa.ac.il/berger/','author':'https://ron-aharoni.net.technion.ac.il/publications/', 'dblp':'https://dblp.org/rec/journals/combinatorica/AharoniBZ07.html','arx':'https://export.arxiv.org/api/query?max_results=80&sortBy=submittedDate&search_query='+u.quote('all:"strong chromatic number" OR all:"independent transversals"'), 'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','cross':'https://api.crossref.org/works?rows=50&query.title=strong+chromatic+number&select=DOI,title,published','er':'https://www.erdosproblems.com/search?q=strong+chromatic+number','ai':'https://aixiv.online/search?q=strong+chromatic+number','math':'https://mathdiscoveries.org/', 'val':'https://api.datacite.org/dois?prefix=10.83295&query='+u.quote('"strong chromatic"')})
for idx,d in enumerate([doi,lin,'10.1002/jgt.21702']):
 url['ss'+str(idx)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+d+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 url['oa'+str(idx)]='https://api.openalex.org/works/https://doi.org/'+d
 url['oc'+str(idx)]='https://api.opencitations.net/index/v2/citations/doi:'+d
for j,q in enumerate(['"strong chromatic number"','"strong coloring" "Haxell"','"strong colouring" "transversals"','"independent transversal" "Aharoni"', '"Aharoni" "Berger" "Ziv"','"disjoint independent transversals"','"packing independent transversals"','"strong chromatic" "graph"','"independent systems of representatives"','"partition into independent transversals"','"Haxell" "strong" "chromatic"','"strong coloring conjecture"']):
 url['dc'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
for j,q in enumerate(['"strong chromatic number"','"strong coloring conjecture"','"strong colouring conjecture"','"independent systems of representatives in weighted graphs"','"1711.08214"','"Aharoni" "Ziv" "Berger" repo:1337isnot1337/solved-conjectures','"strong chromatic" repo:1337isnot1337/solved-conjectures','"independent transversals" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:TheJustinSunPrize/awards repo:lefttosolve2/open-math-agents','"10.1007/s00493-007-2086-y"','"packing" "independent transversals"']):
 url['ghq'+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
for j,q in enumerate(['"strong chromatic number"', '"independent transversals"', '"strong coloring" graph']):
 url['ghr'+str(j)]='gh:search/repositories?per_page=100&q='+u.quote(q)
for j,q in enumerate(['strong chromatic number','independent transversals','strong colouring','Aharoni Berger Ziv']):
 for a,b in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  url[a+str(j)]=b+u.quote(q)
with F.ThreadPoolExecutor(max_workers=3) as ex:list(ex.map(save,url))
