import sys
sys.path.insert(0,'../..')
from web import get,q,urls,concurrent
U={}
for i,z in enumerate(['"lonely runner" AND "15/94"', '"lonely vector property"', '"shifted lonely runner" AND ("unique" OR "five" OR "5")','"lonely runner" AND "Blanco"', '"covering radii" AND "zonotopes"', '"coloopless zonotopes"','"lonely runner" AND "Criado"', '"lonely runner" AND "Santos"', '2603.24784', '10.1007/s13163-026-00609-0']):
 U['dc'+str(i)]='https://api.datacite.org/dois?query='+q(z)+'&page%5Bsize%5D=100'
for i,z in enumerate(['lonely vector property','4-zonotopes','shifted lonely runner five','shifted lonely runner 15/94']):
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
with concurrent.futures.ThreadPoolExecutor(4) as ex:list(ex.map(get,U.items()))
