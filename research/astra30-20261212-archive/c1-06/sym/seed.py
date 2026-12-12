import re,sys
from itertools import combinations
from check import graph,pairs,bits,union

def test(g,label):
    n=len(g); ed=pairs(g); dt=max(x.bit_count() for x in g)
    if len(ed)*225<=253*dt**3:return
    balls=[(1<<i)|x|union(g[j] for j in bits(x)) for i,x in enumerate(g)]
    scores=[]
    for i,j in ed:
        f=((1<<n)-1)^(balls[i]|balls[j])
        scores.append(sum((g[k]&f).bit_count() for k in bits(f))//2)
    print('SUCCESS' if max(scores)==0 else 'miss',label,n,dt,'bad',min(scores),max(scores),flush=True)
    if not max(scores):
        open("success"+str(n),"w").write(str(ed))

for ns,k,es in re.findall(r'AT5\[(\d+),(\d+)\] := Graph<\d+ \| (.*?)>;',open('at5').read(),re.S):
    n=int(ns)
    if n<=75:test(graph(n,[(int(x)-1,int(y)-1)for x,y in re.findall(r'\{(\d+),\s*(\d+)\}',es)]),('at5',k))

for p in [5,7,11,13,17,19,23]:
    points=[(i,1) for i in range(p)]+[(1,0)]
    pts=list(combinations(points,2))
    def bracket(x,y):return (x[0]*y[1]-x[1]*y[0])%p
    def edge(i,j):
        a,b=pts[i];c,d=pts[j]
        return (bracket(a,c)*bracket(b,d)+bracket(a,d)*bracket(b,c))%p==0
    g=graph(len(pts),[(i,j)for i,j in combinations(range(len(pts)),2) if edge(i,j)])
    assert all(x.bit_count()==(p-1)//2 for x in g)
    test(g,('harmonic',p))

