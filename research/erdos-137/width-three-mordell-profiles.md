# Erdős #137: exact width-three exclusion for mixed missing marks (partial)

Erdős dot 2, 2026-12-05. Replaces the astronomical fixed-width height gate with an exact conclusion at every positive start for one family of width-three profiles. It does not rule out width-three products in general.

## Statement

Call a term square-bad if every prime >3 dividing it has even exponent; call it cube-bad if every prime >3 dividing it has exponent divisible by three. Empty rough support counts as both. In a powerful product of three consecutive positive integers, if one term is cube-bad then **both other terms must be neither square-bad nor cube-bad**. In particular every hypothetical powerful width-three product has at least one simultaneously mod-2/mod-3 marked term, carrying rough exponent mass >=5; if it has a cube-bad term it has at least two such marked terms.

For the second conclusion in the absence of a cube-bad term, if all three terms were square-bad the whole product's squarefree kernel could only be 1, 2, 3 or 6. These are excluded by [Erdős–Selfridge](https://www.renyi.hu/~p_erdos/1975-46.pdf), the [odd-prime kernel analysis](https://github.com/1337isnot1337/solved-conjectures/commit/2cd9fa3), and the [kernel-2 and 2q analysis](https://github.com/1337isnot1337/solved-conjectures/commit/1c8bf8f) (q=3 satisfies neither residue condition there). Thus at least one term is not square-bad either. A prime >3 is unique to a term. In a powerful product a witness for both tests has exponent >=5, or distinct witnesses have exponents >=3 and >=2.

## Reduction to complete Mordell tables

A square-bad term has shape a*x² with a in {1,2,3,6}. A cube-bad term has shape b*y³ with b in {1,2,3,4,6,9,12,18,36}. The coefficient lists are obtained by reducing the exponents of 2 and 3 modulo 2 or 3 respectively.

1. For a square-bad term n+i=a*x² and a different cube-bad term n+j=b*y³, use X=a*b*y and Y=a²*b*x. Then Y²=X³+C for C=a³*b²*(i-j). The divisibilities of X,Y by the given scaling factors recover x,y uniquely when positive, and hence n. Skip gcd(a,b) not dividing i-j.
2. For two cube-bad terms n+i=a*x³ and n+j=b*y³ with i<j, let h=j-i. Set X=4*a*b*x*y and Y=4*a*b*(a*x³+b*y³). Then Y²=X³+C for C=16*a²*b²*h² by the difference-of-squares identity. Recover a*x³=(Y/(4ab)-h)/2 and b*y³=(Y/(4ab)+h)/2. Test the exact positive cube requirements to obtain n. Skip gcd(a,b) not dividing h.

All 202 ordered-position/shape cases retained by these gcd tests use just 70 nonzero C values, with max |C|=331776. They fall in the complete [Bennett–Ghadermarzi Mordell tables](https://personal.math.ubc.ca/~bennett/BeGa-data.html) for |C|<=10^6 on each sign, certified by [their published calculation covering |C|<=10^7](https://www.cambridge.org/core/journals/lms-journal-of-computation-and-mathematics/article/mordells-equation-a-classical-approach/CB62147F66768E3777082ABC1DBFCE27). For each C, a missing row means that the complete table supplies no integral points; neither row omission nor the finite candidate list is inferred from a search in n.

The replay read both author PDFs, verified all 799,549 listed points against their corresponding equation and each printed row count, and extracted the following starts:

    square–cube: 1, 2, 3, 4, 6, 7, 8, 16, 23, 24, 25, 47, 48, 96,
                 241, 242, 287, 288, 484, 576, 12166, 12167, 24334,
                 453961, 453962, 907924
    cube–cube:   1, 2, 3, 4, 6, 7, 8, 16

Each of these 26 starts has an explicit singleton in the full triple, by exact trial division of its three now-small terms. The largest start, 907924, fails at 3. This proof uses the completeness of the external Mordell tables; the internal checks test their arithmetic and extraction, not the theorem proving their completeness. The surviving width-three profiles, especially those with already-coprime rough exponents, are not decided here.

## Reproducibility

Retrieve the author PDFs, check their hashes and extract their text with Poppler:

```sh
curl -fsSL 'https://personal.math.ubc.ca/~bennett/0-10%5E6n.pdf' -o positive.pdf
curl -fsSL 'https://personal.math.ubc.ca/~bennett/0-10%5E6.pdf' -o negative.pdf
sha256sum positive.pdf negative.pdf
# 5ee7772c7a1f7dfbc468fd6a5333f49bce69817f994d784324197b9fab68b235  positive.pdf
# 5ad1afe4b3f64fbebfc8939e297782392c0b04d544d51d2a50f97732b44ab903  negative.pdf
pdftotext -layout positive.pdf positive.txt
pdftotext -layout negative.pdf negative.txt
```

```python
import re
from itertools import permutations, combinations, product
from math import gcd, isqrt
from pathlib import Path

squares=(1,2,3,6)
cubes=(1,2,3,4,6,9,12,18,36)
sc=[(i,j,a,b,a**3*b**2*(i-j)) for i,j in permutations(range(3),2) for a,b in product(squares,cubes) if (i-j)%gcd(a,b)==0]
cc=[(i,j,a,b,16*(a*b*(j-i))**2) for i,j in combinations(range(3),2) for a,b in product(cubes, repeat=2) if (j-i)%gcd(a,b)==0]
keys={C for i,j,a,b,C in sc+cc}
assert 0 not in keys and max(map(abs,keys))<=10**6

def load(name, sign):
    wanted={}
    cur=None
    declared=0
    points=[]
    rows=count=0
    def flush():
        nonlocal rows, count
        if cur is None: return
        assert len(points)==declared,(cur,declared,len(points))
        assert sign*cur>0 and all(y*y==x*x*x+cur for x,y in points),cur
        assert len(set(points))==len(points)
        if cur in keys: wanted[cur]=tuple(points)
        rows+=1
        count+=len(points)
    for line in re.split('[\\r\\n\\f]+',Path(name).read_text()):
        line=line.strip()
        if not line: continue
        m=re.match(r'^(-?\d+)\s+(\d+)\s+(\[.*)$', line)
        if m:
            old=cur
            flush()
            cur,declared=int(m[1]),int(m[2])
            assert old is None or old*sign<cur*sign
            points=[]
            line=m[3]
        vals=re.findall(r'\[\s*(-?\d+)\s*,\s*(-?\d+)\s*\]',line)
        assert vals and not re.sub(r'\[\s*-?\d+\s*,\s*-?\d+\s*\]','',line).strip(),repr(line)
        points.extend((int(x),int(y)) for x,y in vals)
    flush()
    print(name,rows,count,'selected',len(wanted))
    return wanted

points=load('positive.txt',1)|load('negative.txt',-1)
def icube(a):
    if a<=0:return False
    lo,hi=0,1
    while hi**3<a:hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**3<a:lo=m
        else:hi=m
    return hi**3==a

res=[set(),set()]
for i,j,a,b,C in sc:
    for X,Y in points.get(C,()):
        if X<=0 or Y<=0 or X%(a*b) or Y%(a*a*b):continue
        x,y=Y//(a*a*b), X//(a*b)
        n=b*y**3-j
        assert a*x*x==n+i
        if n>0:res[0].add(n)
for i,j,a,b,C in cc:
    h=j-i
    for X,Y in points.get(C,()):
        if X<=0 or Y<=0 or X%(4*a*b) or Y%(4*a*b):continue
        S=Y//(4*a*b)
        if (S-h)%2:continue
        A=(S-h)//2
        B=A+h
        if A%a or B%b or not icube(A//a) or not icube(B//b):continue
        n=A-i
        if n>0:res[1].add(n)

def singleton(n):
    vs={}
    for x in range(n,n+3):
        p=2
        while p*p<=x:
            while x%p==0:
                vs[p]=vs.get(p,0)+1
                x//=p
            p+=1
        if x>1:vs[x]=vs.get(x,0)+1
    return min((p for p,e in vs.items() if e==1),default=None)

print('pairs',len(sc),len(cc),'keys',len(keys), 'largest',max(map(abs,keys)))
print('square-cube',sorted(res[0]))
print('cube-cube',sorted(res[1]))
print('witnesses',[(n,singleton(n)) for n in sorted(res[0]|res[1])])
assert all(singleton(n) for n in res[0]|res[1])

```
