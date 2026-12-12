exec(open('../dob/get.py').read().split('u={')[0])
u={'open':'https://api.openalex.org/works?search=decomposing%20jacobians%20absence%20algebraic%20structure&per_page=4','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:1409.8510/citations?fields=title,year,abstract,externalIds&limit=1000','cross':'https://api.crossref.org/works?query.title=decomposing%20Jacobians%20Absence%20algebraic%20structure&rows=5','ax':'https://export.arxiv.org/api/query?search_query=all:%22Decomposing%20Jacobians%22&max_results=100'}
for i,q in enumerate(['"Ahmadi" "Rojas" "McGuire"','"1409.8510"','"L-polynomials" "Kholosha"','"Artin-Schreier" "Jacobian" "Helleseth"']):
 for k,url in [('datacite','https://api.datacite.org/dois?page%5Bsize%5D=100&query='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  u[k+str(i)]=url+p.quote(q)
exec('def go'+open('../dob/get.py').read().split('def go')[1])
