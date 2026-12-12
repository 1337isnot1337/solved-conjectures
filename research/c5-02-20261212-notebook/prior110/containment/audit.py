import sys
sys.path.insert(0,'../..')
from web import get,q,urls,concurrent
U={}
for i,z in enumerate(['"cosimple zonotope"', '"lonely vector property"', '"cosimple zonotopes"','"zonotopes" AND "Blanco"', '"covering radii" AND "zonotopes"', '"coloopless zonotopes"','"zonotope" AND "Criado"', '"zonotopes" AND "Santos"', '2603.24784', '10.1007/s13163-026-00609-0']):
 U['dc'+str(i)]='https://api.datacite.org/dois?query='+q(z)+'&page%5Bsize%5D=100'
for i,z in enumerate(['lonely vector property','cosimple zonotopes','strong lonely runner zonotope','zonotope inclusion lattice']):
 U['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(z)+'&per_page=100'
 U['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(z)
 U['cross'+str(i)]='https://api.crossref.org/works?query='+q(z)+'&rows=50'
U['bcs']='https://link.springer.com/article/10.1007/s13163-026-00609-0'
U['acs']='https://arxiv.org/pdf/2506.13379'
U['crd']='https://www.labri.fr/perso/fcriado/'
U['san']='https://personales.unican.es/santosf/'
U['blan']='https://www.ugr.es/~mblancoc/'
U['s2']='https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s13163-026-00609-0/citations?fields=title,abstract&limit=1000'
U['oa']='https://api.openalex.org/works/https://doi.org/10.1007/s13163-026-00609-0'
U['open']='https://api.opencitations.net/index/v2/citations/doi:10.1007/s13163-026-00609-0'
U['s2a']='https://api.semanticscholar.org/graph/v1/paper/ARXIV:2603.24784/citations?fields=title,abstract&limit=1000'
U['s2b']='https://api.semanticscholar.org/graph/v1/paper/ARXIV:2411.06903/citations?fields=title,abstract&limit=1000'
U['bcs4']='https://arxiv.org/pdf/2603.24784v4'
U['bcsabs']='https://arxiv.org/abs/2603.24784'
U['mss']='https://arxiv.org/pdf/2411.06903'
U['arquery']='https://export.arxiv.org/api/query?search_query='+q('all:"cosimple zonotopes" OR all:"lonely vector property"')
U['mathaudit']='https://mathaudit.org/paper/2603.24784'
U['marshall']=urls['marshall']
U['trure']=urls['trure']
with concurrent.futures.ThreadPoolExecutor(4) as ex:list(ex.map(get,U.items()))
