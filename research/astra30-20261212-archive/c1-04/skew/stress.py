from check_skew import diagrams
from collections import Counter
from itertools import groupby
from random import Random
def check(lam,mu,b):
    n=sum(lam)-sum(mu)
    h=len(mu)
    r=[a-c for a,c in zip(lam,mu)]
    blocks={}
    mark={}
    for selected,group in groupby(range(h),lambda i:r[i]>b):
        run=list(group)
        if not selected or max(r[i] for i in run)<2*b: continue
        x=run[0];z=run[-1]
        left=mu[z]+b;right=lam[x]-b
        assert left<=right
        for i in run:
            blocks[i]=x
            for j in range(mu[i]+1,lam[i]+1):
                mark[(i,j)]=0 if j<=left else 2 if j>right else 1
    for i in range(h):
        for j in range(mu[i]+1,lam[i]+1):
            for x,y in ((i-1,j),(i,j-1)):
                if x<0 or not mu[x]<y<=lam[x]:continue
                a=mark.get((x,y),1);c=mark.get((i,j),1)
                assert a<=c
                if a==c==1:assert blocks.get(x)==blocks.get(i)
    assert max((r[i] for i in range(h)if i not in blocks),default=0)<=2*b
    C=Counter(i for (i,j),m in mark.items() if m!=1)
    assert max(C.values(),default=0)<=2*b
    return bool(blocks),sum(1 for m in mark.values()if m==1)
num=active=0
for n in range(1,10):
    for lam,mu in diagrams(n):
        for b in range(1,max(x-y for x,y in zip(lam,mu))//2+1):
            a,u=check(lam,mu,b);num+=1;active+=a
print('Small cuts',num,active,flush=True)
rng=Random(1760)
for t in range(2000):
    h=rng.randrange(2,50);r=[rng.randrange(0,55) for i in range(h)]
    mu=[0]*h
    for i in reversed(range(h-1)):
        mu[i]=mu[i+1]+r[i+1]-rng.randrange(-3,min(r[i],r[i+1])+1)
    lam=[l+d for l,d in zip(mu,r)]
    check(lam,mu,rng.randrange(1,29))
print('Random with empty lines',t+1)
