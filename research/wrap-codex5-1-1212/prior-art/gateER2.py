from pathlib import Path
g=Path('runER.py').read_text()
g=g[:g.index('urls={}')] + '''urls={}
for j,x in enumerate(['"linear sieve" AND "sifting limit"','"small sieve" AND "arbitrary residue classes"','"Erdős" AND "Ruzsa" AND "covering" AND "residue"','"Rosser" AND "sieve" AND "Selberg"','"Jacobsthal" AND "sieve"','"dimension one" AND "linear sieve"','"parity barrier" AND "sieve"','"bounded" AND "reciprocal sum" AND "prime" AND "residue"','"interval sieve" AND "primes"','prefix:10.83295 AND "linear sieve"','"bound" AND "small sieve" AND "primes"','"partial sieve" AND "sifting limit"','"lower bound" AND "linear sieve" AND "square root"','"incomplete sieve" AND "prime"']):
 urls["dc"+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+enc(x)
for j,x in enumerate(['sifting limit','linear sieve','small sieve','sieve parity','Selberg sieve','prime coverings','Iwaniec','Jacobsthal','prime reciprocal']):
 urls["hex"+str(j)]='https://hexagonmath.org/api/v1/works?per_page=100&q='+enc(x)
 urls["pal"+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+enc(x)
urls["oa"]='https://api.openalex.org/works/https://doi.org/10.4064/aa-36-2-171-202'
urls["sem"]='https://api.semanticscholar.org/graph/v1/paper/DOI:10.4064/aa-36-2-171-202?fields=title,citations.title,citations.abstract,citations.externalIds,citations.year'
urls["sem2"]='https://api.semanticscholar.org/graph/v1/paper/DOI:10.4064/aa-48-3-209-260?fields=title,citations.title,citations.abstract,citations.externalIds,citations.year'
urls["oa2"]="https://api.openalex.org/works/https://doi.org/10.1016/0022-314X(80)90032-3"
urls["cross"]='https://api.crossref.org/works?query.title='+enc('Linear sieve sifting limit primes Iwaniec sparse subsets sifting density')+'&rows=55'
urls["arb"]='https://export.arxiv.org/api/query?search_query=all:'+enc('"sifting limit" OR "sieve" AND "Jacobsthal"')+'&max_results=100'
''' + g[g.index('def save'):g.index('for k,s in [(')] + '''for k,s in [(str(i),q) for i,q in enumerate(['"sifting limit" "sieve"','"small sieve" "linear sieve"','"Selberg" "Jacobsthal"','"reciprocal sum" "sieve" "prime" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','"linear sieve" "Ruzsa"','"prime covering" "square root" "sieve"','"arbitrary" "small sieve" repo:1337isnot1337/solved-conjectures','"small sieve" "Ruzsa" "prime"','"lower bound" "sifting limit" "interval"','"linear sieve" "missing primes"','"bounded reciprocal" "sieve"'])]+[('personal','"linear sieve" "sifting"'),('personal2','"sifting limit"'),('personal3','"small sieve" "Ruzsa"')]:
 save('gh'+k,'gh search/'+('repositories' if k.startswith("personal") else 'issues')+'?per_page=100&q='+enc(s))
'''
Path('runER2.py').write_text(g)
