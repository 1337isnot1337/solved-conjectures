exec(open('prior1508.py').read().split('with F.ThreadPoolExecutor')[0])
url.clear()
for j,q in enumerate(['"Cames van Batenburg" "packing"', 'Cambie "correspondence packing"', '"independent transversal factor"', '"packing independent transversals"', '"triangle-free" "correspondence packing"', 'creators.name:Cambie', 'creators.name:"Cames van Batenburg"', 'creators.name:"Zhang, Xin" "transversals"', '"disjoint correspondence colorings"','"DP-packing"', '10.83295 "correspondence packing"']):
 url['dcp'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
url['citOA']='https://api.openalex.org/works?filter=cites:W4385458881&per_page=100'
url['citSS']='https://api.semanticscholar.org/graph/v1/paper/arXiv:2611.20504/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
url['crosscite']='https://api.opencitations.net/index/v2/citations/doi:10.1002/rsa.21181'
url['ar1']='https://arxiv.org/pdf/2110.05230v1'
url['ar2']='https://arxiv.org/pdf/2110.05230v2'
for j,ar in enumerate(['2612.00775', '2611.26259','2402.02815','2611.24832','2411.10046','2401.01332','2410.02695','2303.01944','2602.16692','2402.03520','2603.26187']):
 url['other'+str(j)]='https://arxiv.org/pdf/'+ar
for j,q in enumerate(['transversal factor','disjoint correspondence','list packing','Cambie']):
 for a,b in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  url[a+'p'+str(j)]=b+u.quote(q)
with F.ThreadPoolExecutor(max_workers=3) as ex: list(ex.map(save,url))
