exec(open('../dob/get.py').read().split('u={')[0])
doi="10.1109/TIT.2009.2032854"
u={'curves':'https://personal.us.es/arojas/files/Jacobian-Decomp.pdf','rg':'https://www.researchgate.net/publication/224078305_Further_Results_on_m-Sequences_With_Five-Valued_Cross_Correlation','journal':'https://doi.org/'+doi,'cross':'https://api.crossref.org/works/'+doi,'open':'https://api.openalex.org/works/https://doi.org/'+doi,'withdrawn':'https://arxiv.org/abs/2010.09805','gcc':'https://mathdb.com/p/326371/the-gcd-dependence-conjecture-for-gold-exponent-exponential','ax':'https://export.arxiv.org/api/query?search_query=all:%22Johansen%22+AND+all:%22Helleseth%22&max_results=100','ai':'https://aixiv.online/api/v1/search?q=Helleseth','z':'https://zenodo.org/api/records?q=%22Johansen%22%20%22Helleseth%22&size=70'}
for k,n in [('liu','1309.5674'),('hl','2407.16072'),('g','2010.09805v1')]:
 u[k]='https://arxiv.org/pdf/'+n
for i,x in enumerate(['DOI:'+doi,'arXiv:1309.5674','arXiv:2407.16072','arXiv:2010.09805','arXiv:2608.23888']):
 u['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+x+'/citations?fields=title,year,abstract,externalIds&limit=1000'
for i,q in enumerate(['"Johansen" "Helleseth"','"Kholosha" "exponential"','"Decomposing Jacobians"','"Gold exponent" "exponential"','"Artin-Schreier" "Helleseth"','"five-valued" "m-sequences"']):
 for k,url in [('datacite','https://api.datacite.org/dois?page%5Bsize%5D=100&query='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  u[k+str(i)]=url+p.quote(q)
exec('def go'+open('../dob/get.py').read().split('def go',1)[1])
if pathlib.Path("open").exists():go(("refs","https://api.openalex.org/works?filter=cites:"+json.load(open("open"))['id'].split('/')[-1]))
