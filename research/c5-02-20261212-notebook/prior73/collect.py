import sys
sys.path.insert(0,'../prior56')
from web import get,q,urls,concurrent
terms=['essential component','Erdos 1146','Schnirelmann','digit changes','3-smooth numbers']
U={k:urls[k] for k in ('openai','wiki','disco','epday','trure','marshall')}
U.update({'ep':'https://www.erdosproblems.com/1146','forum':'https://www.erdosproblems.com/forum/thread/1146','ulam':'https://www.ulam.ai/research/erdos1146.pdf','aixiv':'https://aixiv.online/abs/2612.03224','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/1146.lean','zenodo':'https://zenodo.org/api/records?q='+q('"Schnirelmann" OR "Erdos 1146"'),'arxiv':'https://export.arxiv.org/api/query?search_query=all:Schnirelmann+OR+all:%22Erdos+1146%22&max_results=100','oe':'https://api.openalex.org/works?search=essential+component+schnirelmann&per_page=60','cross2':'https://api.crossref.org/works?query=Schnirelmann+essential+component&rows=60','cross3':'https://api.crossref.org/works?query=nonzero+binary+digits+powers+of+three&rows=40','oa':'https://api.openalex.org/works/https://doi.org/10.1006/jnth.1999.2395','s2':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1006/jnth.1999.2395/citations?fields=title,abstract,externalIds,publicationDate&limit=1000','s3':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.5281/zenodo.24875375/citations?fields=title,abstract,externalIds,publicationDate&limit=1000','s4':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.5802/jtnb.369/citations?fields=title,abstract,externalIds,publicationDate&limit=1000'})
for i,v in enumerate(terms+['"Schnirelmann" AND component','"binary digits" AND "powers"','prefix:10.83295 AND Schnirelmann','creators.name:"Jessica Liu" AND "digit"','"essential component" AND "Erdos"','"digital expansion" AND "powers"','"digit sum" AND "powers of three"','"pairs of bases" AND "coprime"','"digits" AND "multiplicatively independent"','"Schnirelman" AND density']):
 U['dc'+str(i)]='https://api.datacite.org/dois?query='+q(v)+'&page%5Bsize%5D=100'
for i,v in enumerate(terms):
 U['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(v)+'&per_page=100'
 U['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(v)
with concurrent.futures.ThreadPoolExecutor(3) as ex:list(ex.map(get,U.items()))
