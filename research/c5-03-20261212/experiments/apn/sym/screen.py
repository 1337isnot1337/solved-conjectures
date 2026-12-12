from math import gcd
from collections import Counter
def table(p,n):
    q=p**n
    if p==2:
        neg=0
    else:neg=(q-1)//2
    for r in range(1,q):
        if r%p==0:continue
        x=1
        exp=[]
        log=[-1]*q
        while x and log[x]<0:
            log[x]=len(exp)
            exp.append(x)
            a,x=divmod(x*p,q)
            if a:
                if p==2:x^=r
                else:x=sum(((x//i-a*(r//i))%p)*i for i in [p**j for j in range(n)])
        if len(exp)==q-1:break
    assert len(exp)==q-1
    addone=[log[x+1 if x%p!=p-1 else x-p+1] for x in exp]
    pairs=[(i,addone[(i+neg)%(q-1)]) for i in range(1,q-1)]
    assert all(x>0 and y>0 for x,y in pairs)
    return addone,pairs

def vp(x,p):
    i=0
    while x and x%p==0:x//=p;i+=1
    return i
def scan(p,n):
    q=p**n;m=q-1
    add,ps=table(p,n)
    wt=[0]
    for i in range(1,q):wt.append(wt[i//p]+i%p)
    norm=wt[m]
    seen=set()
    cnt=Counter()
    for d in range(1,m,p-1):
        if d in seen or gcd(d,m)>1:continue
        e=pow(d,-1,m)
        for v in (d,e):
            for _ in range(n):
                seen.add(v);v=v*p%m
        if d==1:continue
        a=min(wt[i]+norm-wt[d*i%m] for i in range(1,m))//(p-1)
        z=Counter()
        for i,j in ps:
            h=add[(j-i)*d%m]
            assert h>=0
            z[(i*d+h)%m]+=1
        v=z.pop(0,0)+2
        g=gcd(*z.values())
        c=g//(p**vp(g,p))
        label=(2*a>n,c)
        cnt[label]+=1
        if c>2 or (2*a>n and v>p**a):
            print('exception',p,n,d,'vp',a,'V1',v,'g',g,'c',c,Counter(z.values()).most_common(6))
    print(p,n,q,dict(cnt),flush=True)
for p,n in [(2,12),(3,8),(5,5),(7,4),(11,3),(13,3),(17,3)]:
    for j in range(2,n+1):scan(p,j)
