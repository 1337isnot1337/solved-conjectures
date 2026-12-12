import sys
sys.path.insert(0,'..')
from check import get,q,pathlib,json,cf
urls={}
for i,s in enumerate(['"Perron" "universal expansions"','"beta-expansions" "conjugates"','"universal expansions" "Pisot"','"finite orbits" "Perron"','"Pisot" "universal coding"','"universal expansions" "overlaps"','"finite orbits" "Bernoulli convolutions"','"Perron units" "expansions"','"Perron" "Komornik"','"upper gaps" "non-Pisot"','"positive conjugate" "expansions"']):
 urls['d'+str(i)]='https://api.datacite.org/dois?query='+q(s)+'&page%5Bsize%5D=100'
for i,s in enumerate(['Perron Pisot','beta expansions','universal expansions','Komornik']):
 urls['h'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(s)+'&per_page=100'
 urls['p'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(s)
for i,a in enumerate(['1509.08672','math/0209247','1212.1349','1703.02172','1103.4508']):
 urls['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+a+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
urls['arx']='https://export.arxiv.org/api/query?search_query='+q('all:"universal expansion" OR all:"universal coding" OR (all:"Perron" AND all:"Pisot" AND all:"expansion")')+'&sortBy=submittedDate&sortOrder=descending&max_results=130'
urls['arx2']='https://export.arxiv.org/api/query?search_query='+q('(all:"Komornik" AND all:"expansions") OR (all:"Sidorov" AND all:"expansions") OR (all:"finite orbits" AND all:"convolutions")')+'&sortBy=submittedDate&sortOrder=descending&max_results=120'
pathlib.Path('urls.json').write_text(json.dumps(urls))
with cf.ThreadPoolExecutor(3) as pool:list(pool.map(get,urls.items()))
