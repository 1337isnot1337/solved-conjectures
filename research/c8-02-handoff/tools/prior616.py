source=open("prior1508.py").read().split("with F.ThreadPoolExecutor")[0].replace('screen1508','screen616')
exec(source)
url.clear()
doi="10.1016/0097-3165(91)90074-Q"
for j,q in enumerate(['"Erdős Problem 616"','"Erdos 616"','"Erdős" "transversal number" "616"','"local constraints ensuring small representing sets"','"Erdos" "Hajnal" "Tuza" "transversal"','"Tuza" "small representing sets"','"Erdős" "3r-3" "transversal"','"Erdos problem 616"', 'creators.name:Tuza "representing sets"','"Erdős 616"']):
 url['dc'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
for j,q in enumerate(['"Erdős Problem 616" in:title,body', '"small representing sets" "Tuza" in:body', '"Erdos616" in:title,body','"local transversal" repo:1337isnot1337/solved-conjectures', '"Erdős 616" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:TheJustinSunPrize/awards repo:lefttosolve2/open-math-agents','"ErdosProblems/616" repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents', '"3r-3" "Hajnal" in:body']):
 url['ghq'+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
for j,q in enumerate(['Erdős 616','small representing sets','Tuza','transversal number']):
 for a,b in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  url[a+str(j)]=b+u.quote(q)
for j,s in enumerate(['https://www.erdosproblems.com/616','https://www.erdosproblems.com/forum/thread/616','https://www.ulam.ai/research/erdos616.pdf','https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0616','https://api.scinet.pub/f/e18b081e-6e0d-4664-a08e-3f2013f0897a','https://api.crossref.org/works/'+doi,'https://api.openalex.org/works/https://doi.org/'+doi,'https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','https://api.opencitations.net/index/v2/citations/doi:'+doi,'https://www.sciencedirect.com/science/article/pii/009731659190074Q','https://users.renyi.hu/~p_erdos/1991.html', 'https://www.maths.tcd.ie/EMIS/classics/Erdos/1991.htm','https://www.renyi.hu/~tuza/','https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0616/claims/1991_09_01_erdos_hajnal_tuza','https://api.datacite.org/dois/10.5281/zenodo.23441106','https://api.datacite.org/dois/10.5281/zenodo.24765926']):
 url['p'+str(j)]=s
url['arx']='https://export.arxiv.org/api/query?max_results=75&sortBy=submittedDate&search_query='+u.quote('all:"small representing sets" OR all:"Erdos problem 616" OR all:"Erdős problem 616"')
with F.ThreadPoolExecutor(max_workers=3) as ex: list(ex.map(save,url))
