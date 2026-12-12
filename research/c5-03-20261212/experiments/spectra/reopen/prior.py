import concurrent.futures as cf, urllib.parse as p, urllib.request as r,pathlib,json,sys
u={'baker':'https://arxiv.org/pdf/1212.1349','dajani':'https://research-portal.uu.nl/ws/files/60826611/dajani2.pdf','erdos-sid':'https://arxiv.org/pdf/math/0209247','sid':'https://arxiv.org/pdf/0902.0488'}
for i,q in enumerate(['"non-Pisot" "orbit"','"upper gaps" "Pisot"', '"Komornik" "upper limit"','"without universal" "expansions"','"Pisot square" "Komornik"']):
 for k,url in [('datacite','https://api.datacite.org/dois?page%5Bsize%5D=100&query='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  u[k+str(i)]=url+p.quote(q)
def go(kv):
 k,v=kv
 try:
  b=r.urlopen(r.Request(v,headers={'User-Agent':'ResearchPriorWorkCheck/1.0'}),timeout=18).read();pathlib.Path(k).write_bytes(b);print(k,len(b),flush=True)
 except Exception as e:print(k,e,flush=True)
with cf.ThreadPoolExecutor(4) as t:list(t.map(go,u.items()))
