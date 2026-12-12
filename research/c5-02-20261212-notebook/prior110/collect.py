import sys
sys.path.insert(0,'..')
from web import get,q,urls,concurrent
terms=['shifted lonely runner','lonely runner','2608.13599','Poliakova','2609.23952']
U={k:urls[k] for k in ('openai','wiki','disco','epday','trure','marshall','aixiv')}
U.update({'ep':'https://www.erdosproblems.com/search?q=lonely+runner','zenodo':'https://zenodo.org/api/records?q='+q('"shifted lonely runner"'),'arxiv':'https://export.arxiv.org/api/query?search_query=all:%22lonely%20runner%22&max_results=150','oe':'https://api.openalex.org/works?search=shifted+lonely+runner&per_page=100','cross2':'https://api.crossref.org/works?query=shifted+lonely+runner&rows=60','author':'https://arxiv.org/abs/2608.13599'})
for i,x in enumerate(['2608.13599','2609.23952','2603.24784']):
 U['oa' if i==0 else 'oa'+str(i)]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+x
 U['s2'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+x+'/citations?fields=title,abstract,externalIds,publicationDate&limit=1000'
 U['p'+str(i)+'.pdf']='https://arxiv.org/pdf/'+x
for i,v in enumerate(terms+['"lonely runner" AND Zhang','"shifted" AND "lonely runner"','prefix:10.83295 AND runner','"Beck" AND "Schymura"','"lonely runners" AND "covering"','"lonely runner" AND "Ma"','"lonely runner" AND "counterexamples"']):
 U['dc'+str(i)]='https://api.datacite.org/dois?query='+q(v)+'&page%5Bsize%5D=100'
for i,v in enumerate(terms):
 U['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(v)+'&per_page=100'
 U['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(v)
with concurrent.futures.ThreadPoolExecutor(4) as ex:list(ex.map(get,U.items()))
