from check import cf,get,q,pathlib,json
v={}
for i,x in enumerate(['"quasi-periodic" "Pisot"','"cut languages" "expansions"','"finite orbits" "Bernoulli"','"quasi-periodic numbers"','"Šíma" "Savický"','"non-Pisot" "golden"','"QPer" "Pisot"','"universal" "Sidorov" "beta-expansions"','"β-expansions" "golden ratio"','creators.name:Savický']):
 v['d'+str(i)]='https://api.datacite.org/dois?query='+q(x)+'&page%5Bsize%5D=100'
for i,x in enumerate(['quasi-periodic numbers','cut languages','beta-expansions','finite orbits']):
 v['h'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(x)+'&per_page=100'
 v['p'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(x)
for i,w in enumerate(['10.1016/j.tcs.2018.02.028','10.1016/j.aim.2017.11.011','10.1016/j.aim.2016.10.008']):
 v['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+w+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 v['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+w
 v['cr'+str(i)]='https://api.crossref.org/works/'+w
v['ss4']='https://api.semanticscholar.org/graph/v1/paper/arXiv:1509.08672/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
v['s5']='https://api.semanticscholar.org/graph/v1/paper/arXiv:1212.1349/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
v['qcr']='https://api.crossref.org/works?rows=30&query.bibliographic='+q('Quasi-periodic beta-expansions and cut languages Pisot Savicky')
v['qsearch']='https://export.arxiv.org/api/query?search_query='+q('all:"non-Pisot" AND all:"expansions"')+'&sortBy=submittedDate&sortOrder=descending&max_results=100'
v['sima']='https://www.cs.cas.cz/~sima/'
v['bandt']='https://math-inf.uni-greifswald.de/bandt/'
pathlib.Path('urls.json').write_text(json.dumps(v))
with cf.ThreadPoolExecutor(3) as pool:list(pool.map(get,v.items()))
