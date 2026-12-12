import sys
sys.path.insert(0,'../..')
from web import get,q,urls,concurrent
U={}
for i,z in enumerate(['"relative lonely runner"', '"lonely runner spectra"', '"cosimple zonotope"', '"shifted" AND "lonely runner"', '"lonely runner" AND "minimi*"','"lonely runner" AND "torus"','"lonely runner" AND "finite"','2304.01462','2411.12684','2411.06903','"lonely runner" AND "Kravitz"']):
 U['dc'+str(i)]='https://api.datacite.org/dois?query='+q(z)+'&page%5Bsize%5D=100'
for i,z in enumerate(['lonely runner spectra','cosimple zonotopes','shifted lonely runner','Zhang 8.5']):
 U['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(z)+'&per_page=100'
 U['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(z)
 U['cross'+str(i)]='https://api.crossref.org/works?query='+q(z)+'&rows=50'
for i,z in enumerate(['2304.01462','2411.12684','2411.06903','2603.24784','2608.13599']):
 U['s2'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+z+'/citations?fields=title,abstract&limit=100'
 U['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+z
 U['ar'+str(i)]='https://arxiv.org/abs/'+z
U['arxivq']='https://export.arxiv.org/api/query?search_query=all:%22lonely%20runner%22&max_results=180'
U['zent']='https://zenodo.org/api/records?q='+q('"lonely runner"')
with concurrent.futures.ThreadPoolExecutor(4) as ex:list(ex.map(get,U.items()))
import json
for i in range(5):
 try:
  x=json.load(open('sources/oa'+str(i)))['id'].split('/')[-1]
 except:continue
 get(('oca'+str(i),'https://api.openalex.org/works?filter=cites:'+x+'&per_page=100'))
