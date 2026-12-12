from pathlib import Path
g=Path('runER.py').read_text()
g=g[:g.index('rx=')]+'''rx=r'jaeger.{0,10}tarsi|alon.{0,12}jaeger|nowhere.zero point|AJT conjecture|A.J.T. conjecture|2604.26320|25056221|25063292|permanent.rank boundary'
enc=u.quote_plus
urls={}
for j,x in enumerate(['"Jaeger" AND "Tarsi"','"Alon" AND "Tarsi" AND "prime"','"AJT conjecture"','"nowhere-zero point"','"invertible" AND "nowhere-zero"','"Nagy" AND "Pach" AND "Tarsi"','"permanent-rank" AND "Alon"','"25056221"','"25063292"','"2604.26320"','"covering" AND "hypercube" AND "Jaeger"','prefix:10.83295 AND "Tarsi"','"additive bases" AND "Tarsi"','"linear mappings" AND "Jaeger"','"Alon-Jaeger-Tarsi"','"Alon–Jaeger–Tarsi"']):
 urls["dc"+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+enc(x)
for j,x in enumerate(['Jaeger','Alon Jaeger Tarsi','Tarsi','nowhere-zero','AJT conjecture','Nagy Pach','2604.26320','linear mappings','additive basis conjecture']):
 urls["hex"+str(j)]='https://hexagonmath.org/api/v1/works?per_page=100&q='+enc(x)
 urls["pal"+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+enc(x)
urls['publ']='https://www.math.tau.ac.il/~nogaa/publications.html'
urls['pach']='https://users.renyi.hu/~pachp/'
urls['prn']='https://www.preprints.org/manuscript/202608.1194'
urls['arx']='https://arxiv.org/abs/2604.26320'
urls["cross"]='https://api.crossref.org/works?query.title='+enc('A nowhere-zero point in linear mappings Alon Tarsi')+'&rows=30'
urls["cross2"]='https://api.crossref.org/works?query.title='+enc('Alon Jaeger Tarsi conjecture')+'&rows=75'
urls["arb"]='https://export.arxiv.org/api/query?search_query=all:'+enc('"Alon-Jaeger-Tarsi" OR "nowhere-zero point"')+'&max_results=100'
for j,doi in zip(['','a','2'],['10.4171/JEMS/1640','10.48550/arXiv.2604.26320','10.1007/BF02125351']):
 urls["oa"+j]='https://api.openalex.org/works/https://doi.org/'+doi
 urls["sem"+j]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'?fields=title,citations.title,citations.abstract,citations.externalIds,citations.year'
for u0 in ('25056221','25063292'):
 urls['data'+u0]='https://api.datacite.org/dois/10.5281/zenodo.'+u0
 urls['zen'+u0]='https://zenodo.org/records/'+u0
''' + g[g.index('def save'):g.index('for k,s in [(')]+'''for k,s in [(str(i),q) for i,q in enumerate(['"Jaeger" "Tarsi" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','"Alon" "Jaeger" "Tarsi"','"AJT conjecture"','"nowhere-zero" "linear mappings"','"Jaeger" "Tarsi" repo:1337isnot1337/solved-conjectures','"Jaeger" "Tarsi" repo:CGandGameEngineLearner/goldbach-proofs','"2604.26320"','"Nagy" "Pach" "Tarsi"','"AJT" "nowhere-zero"','"Alon–Jaeger–Tarsi"','"nowhere-zero" "prime fields"','"25063292" "Tarsi"','"25056221" "Tarsi"'])]+[('personal','"Jaeger" "Tarsi"'),('personal2','"AJT" "conjecture"'),('personal3','"nowhere-zero" "Alon"'),('personal4','"Alon-Jaeger-Tarsi"')]:
 save('gh'+k,'gh search/'+('repositories' if k.startswith("personal") else 'issues')+'?per_page=100&q='+enc(s))
'''
Path('runAJ.py').write_text(g)
