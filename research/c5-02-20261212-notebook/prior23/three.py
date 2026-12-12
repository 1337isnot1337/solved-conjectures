import check as c
from pathlib import Path
c.P=Path("refresh3"); c.P.mkdir(exist_ok=True)
urls=c.urls
for k in ('authors','original.pdf','original2.pdf','fer.pdf','bcl.pdf','hexnew.pdf','hexpaper','cr','ferhome','fer','pach'):
    urls.pop(k,None)
for i,t in enumerate(['"3-colorable" AND "triangle-free" AND cut', '"three-colourable" AND "triangle-free" AND bipartite', '"3-partite" AND "triangle-free" AND "max cut"', 'creators.name:Sorbalo AND "Erdős"', '"Erdos Problem 23"', 'creators.name:Clemen AND "max cuts"', 'creators.name:Faudree AND "bipartite"', '"triangle-free" AND "bipartisation"']):
    urls['tc'+str(i)]='https://api.datacite.org/dois?query='+c.q(t)+'&page%5Bsize%5D=75'
for i,t in enumerate(['Erdos 23 triangle-free 3-colorable','triangle-free three colourable bipartite maximum cut', 'Erdős problem 23 triangle free max cut','tripartite triangle-free bipartization']):
    urls['oat'+str(i)]='https://api.openalex.org/works?search='+c.q(t)+'&per_page=60'
    urls['hxt'+str(i)]='https://hexagonmath.org/api/v1/works?q='+c.q(t)+'&per_page=100'
    urls['plt'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+c.q(t)
urls['sorb.pdf']='https://certxiv.org/pdf/certxiv:2612.00021.pdf'
urls['wiki']='https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics'
with c.cf.ThreadPoolExecutor(4) as ex:list(ex.map(c.get,urls.items()))
