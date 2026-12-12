from check import cf,get,q,pathlib,json
from subprocess import check_output
u=json.load(open('../urls.json'))
l=json.load(open('../urls2.json'))
u.update({k:v for k,v in l.items() if k in ('ssb','ssdj','aks','sss','ep2','ep3','ttr','ftarg','arxivexp','tdev') or k.startswith('dc')})
u={k:v for k,v in u.items() if k not in {'daji','ar0','ar1','ar2','ar3','v3','cr','akj','ep','feng','arx','tree2','tree3','tree4','tree8','tree7','ssX0','ssX1','oa3','oa2','oaX0','oaX1'}}
for j,t in enumerate(['"universal codings"','"universal expansion" "beta"','"Komornik" "exact overlap"','"beta-expansions" "universal"','"points without universal expansions"','"discrete spectra" "universal"','"golden ratio" "universal expansions"','"universal coding" "self-similar"','"porous" "sumset"','"Dajani" "Jiang" "universal"']):
 u['ku'+str(j)]='https://api.datacite.org/dois?query='+q(t)+'&page%5Bsize%5D=100'
for j,t in enumerate(['universal coding','universal expansions','non-Pisot','Komornik','beta-expansion']):
 u['hku'+str(j)]='https://hexagonmath.org/api/v1/works?q='+q(t)+'&per_page=100'
 u['pku'+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+q(t)
base='prior-repos/'
for name in ['ai-math-results','trureturing','math-solutions']:
 repo=check_output(['git','-C',base+name,'remote','get-url','origin'],text=True).strip().split('github.com/')[-1].removesuffix('.git')
 sha=check_output(['git','-C',base+name,'rev-parse','HEAD'],text=True).strip()
 u['recent-'+name]='https://api.github.com/repos/'+repo+'/compare/'+sha+'...'+('dev' if name=='trureturing' else 'HEAD')
 if name=='ai-math-results':u['lm']='https://api.github.com/repos/'+repo+'/releases?per_page=100'
u['asrch']='https://export.arxiv.org/api/query?search_query='+q('cat:math.* AND (all:"Komornik" OR all:"universal coding" OR all:"non-Pisot" OR all:"universal expansions")')+'&sortBy=submittedDate&sortOrder=descending&max_results=100'
u['cnrep']='https://api.crossref.org/works?rows=60&query.bibliographic='+q('universal beta-expansions points universal codings expansions non-integer bases Akiyama Komornik Dajani')
pathlib.Path('urls.json').write_text(json.dumps(u))
with cf.ThreadPoolExecutor(3) as pool:list(pool.map(get,u.items()))
