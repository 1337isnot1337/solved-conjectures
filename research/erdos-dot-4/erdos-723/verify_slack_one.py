"""Verify the cofactor-3 flip bijection on one absolutely disjoint Hughes(9) Fano pair.

Input public incidence file: https://ericmoorhouse.org/pub/planes/hughes9.txt
Run: python verify_slack_one.py /path/to/hughes9.txt
"""
from itertools import combinations, product
from pathlib import Path
from hashlib import sha256
import sys
raw=Path(sys.argv[1]).read_bytes()
assert sha256(raw).hexdigest()=='52818aac445accbd0443daf2049ee64398ab9843fd4418f572f18e2203f63a75'
P=[set(map(int,line.split())) for line in raw.splitlines() if line.strip()]
N=len(P)
assert N==91 and all(len(a)==10 for a in P)
M=[sum(1<<i for i,a in enumerate(P) if j in a) for j in range(N)]
A=[sum(1<<j for j in a) for a in P]
assert all(m.bit_count()==10 for m in M)
join=[[None]*N for _ in range(N)]
for i,j in combinations(range(N),2):
    m=A[i]&A[j]
    assert m.bit_count()==1
    join[i][j]=join[j][i]=m.bit_length()-1
D=set()
for a,b,c,d in combinations(range(N),4):
    ab,ac,ad,bc,bd,cd=join[a][b],join[a][c],join[a][d],join[b][c],join[b][d],join[c][d]
    if len({ab,ac,ad,bc,bd,cd})<6:continue
    S=(1<<a)|(1<<b)|(1<<c)|(1<<d)|(M[ab]&M[cd])|(M[ac]&M[bd])|(M[ad]&M[bc])
    assert S.bit_count()==7
    if S in D:continue
    if all((S&m).bit_count() in (0,1,3) for m in M):
        D.add(S)
print(f'{len(D)} Fano subplanes')
S,T=next((a,b) for a,b in combinations(sorted(D),2)
         if not (a&b)
         and all(((a&m).bit_count(),(b&m).bit_count()) in {(0,0),(1,1),(3,0),(0,3)} for m in M)
         and any(not ((a|b)&l) for l in M))
e=next(i for i,l in enumerate(M) if not ((S|T)&l))
z=[((S>>i)&1)-((T>>i)&1) for i in range(N)]
R=lambda w:[sum(w[i] for i in range(N) if (l>>i)&1) for l in M]
f=R(z)
assert f[e]==0 and set(f)=={-3,0,3}
cases=set()
for x,y in product(range(N),repeat=2):
    if z[x]!=1 or z[y]!=-1:continue
    c=z[:]; c[x]-=3;c[y]+=3
    h=R(c)
    assert set(h)<= {-3,0,3} and h[e]==0
    assert (sum(c),sum(max(v,0) for v in c),sum(v*v for v in c))==(0,8,20)
    assert tuple(c) not in cases
    cases.add(tuple(c))
    c[x]+=3;c[y]-=3
    assert c==z
print(f'line at infinity {e}; {len(cases)} exact opposite-endpoint flips and inverse checks')
