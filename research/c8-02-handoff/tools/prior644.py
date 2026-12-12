source=open("prior1508.py").read().split("with F.ThreadPoolExecutor")[0].replace("screen1508","screen644")
exec(source)
url.clear()
for j,q in enumerate(['"Erdős Problem 644"','"Erdos 644"','"Tuza" "Small transversals"','"Kostochka" "property (p,2)"','"Kostochka" "Woodall" "transversals"','"local two-point" transversal','"Fon-der-Flaass" "transversals"','"Erdos problem 644"', '"Erdős 644"', '"7" "two-point transversals" "uniform hypergraphs"']):
 url['dc'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
for j,q in enumerate(['"Erdős Problem 644" in:title,body','"Erdos644" in:title,body','"Fon-Der-Flaass" "Tuza" in:title,body','"transversals" "Kostochka" in:body','"Erdős 644" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:TheJustinSunPrize/awards repo:lefttosolve2/open-math-agents','"ErdosProblems/644" repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents','"644" repo:1337isnot1337/solved-conjectures in:title,body','"transversal" "Woodall" in:body']):
 url['ghq'+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
for j,q in enumerate(['erdos644','"Erdos problem 644"','"transversals" "Kostochka"','"Fon-Der-Flaass" Tuza']):
 url['ghr'+str(j)]='gh:search/repositories?per_page=30&q='+u.quote(q)
for j,q in enumerate(['Erdős 644','small transversals','Fon-Der-Flaass','Kostochka','property (p,2)']):
 for a,b in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  url[a+str(j)]=b+u.quote(q)
for k,s in {'page':'https://www.erdosproblems.com/644','forum':'https://www.erdosproblems.com/forum/thread/644','slow':'https://www.ulam.ai/research/erdos644.pdf','wiki':'https://erdosproblems.ai/wiki/problems/set_systems/E0644','day':'https://erdosproblemaday.com/report/644','1999':'https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf','1992':'https://eprints.sztaki.hu/110/','author':'https://kostochk.web.illinois.edu/','papers':'https://kostochk.web.illinois.edu/publications.html','renyi':'https://users.renyi.hu/~p_erdos/1992.html', 'tuza':'https://www.renyi.hu/~tuza/','prim':'https://erdosproblems.ai/wiki/library/set_systems/kostochka_2002_transversals_uniform_hypergraphs_property_p_2','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/644.lean','somani':'https://raw.githubusercontent.com/neelsomani/gpt-erdos/main/data/solutions/644/candidate_solution.md','oaip':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','cross':'https://api.crossref.org/works?rows=10&query.title=Transversals+in+uniform+hypergraphs+Kostochka'}.items():url[k]=s
for j,doi in enumerate(['10.1007/s004930200013']):
 for k,s in {'cr':'https://api.crossref.org/works/'+doi,'oa':'https://api.openalex.org/works/https://doi.org/'+doi,'ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oc':'https://api.opencitations.net/index/v2/citations/doi:'+doi}.items():url[k+str(j)]=s
url['arx']='https://export.arxiv.org/api/query?max_results=75&search_query='+u.quote('all:"small transversals" OR all:"Erdos problem 644" OR all:"Erdős problem 644"')
with F.ThreadPoolExecutor(max_workers=3) as ex: list(ex.map(save,url))
