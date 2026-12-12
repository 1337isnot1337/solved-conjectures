import sys
sys.path.insert(0,'..')
from check import get,q,pathlib,json,cf
urls={}
for i,s in enumerate(['"Garsia" "convolutions"','"Garsia numbers"','"Garsia parameters"','"Bernoulli convolutions" "continuous"','"Bernoulli convolution" "self-affine"','"Bernoulli" "Hölder" "convolutions"','"Garsia" "tiles"','"Bernoulli" "convolution" "tile"','"continuous Bernoulli convolutions"','"Garsia" "Komornik"','"Garsia" "Yu"']):
 urls['d'+str(i)]='https://api.datacite.org/dois?query='+q(s)+'&page%5Bsize%5D=100'
for i,s in enumerate(['Garsia','Bernoulli convolutions','Garsia numbers','Bernoulli convolution']):
 urls['h'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(s)+'&per_page=100'
 urls['p'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(s)
for i,a in enumerate(['2108.01008','1203.0758','2611.17277','1409.2744','1604.00308','1103.4508']):
 urls['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+a+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 urls['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/10.48550/arxiv.'+a
 urls['a'+str(i)]='https://arxiv.org/pdf/'+a
for i,s in enumerate(['all:"Garsia number" OR all:"Garsia parameters" OR all:"Garsia entropy"','all:"Bernoulli convolutions" OR all:"Bernoulli convolution"','all:"self-affine tiles" AND (all:"projections" OR all:"Bernoulli" OR all:"sections" OR all:"density")']):
 urls['ax'+str(i)]='https://export.arxiv.org/api/query?search_query='+q(s)+'&sortBy=submittedDate&sortOrder=descending&max_results=250'
urls['ly']='https://www.math.hkust.edu.hk/~yangwang/Reprints/jfaa97.pdf'
urls['y']='https://www.maths.cam.ac.uk/person/hy351'
urls['yu']='https://www.maths.cam.ac.uk/~hy351/'
urls['yuar']='https://api.crossref.org/works?query.title='+q("Bernoulli convolutions with Garsia parameters have continuous density functions")+'&rows=6'
pathlib.Path('urls.json').write_text(json.dumps(urls))
with cf.ThreadPoolExecutor(3) as pool:list(pool.map(get,urls.items()))
