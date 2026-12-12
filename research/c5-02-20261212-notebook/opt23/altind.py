# Independent implementation using recursive neighbourhood enumeration.
import json
from functools import lru_cache
from itertools import product,permutations,combinations
from collections import defaultdict
from fractions import Fraction
def load(file):
    return json.load(open(file))
A=load('independence.json')
B=load('large_independent_set.json')
# vertex insertion, degrees increase by one only along an independent set
def extend(G=(),L=()):
    n=len(L)
    if n==5:
        yield G,L
        return
    for c in range(3):
        for b in product(range(2),repeat=n):
            N=[i for i,x in enumerate(b) if x]
            if not c and any(not L[i] for i in N): continue
            if any(G[i][j] for i,j in combinations(N,2)): continue
            yield from extend(tuple(line+(x,) for line,x in zip(G,b))+(b+(0,),),L+(c,))
def rotate(G,L,p):
    return tuple(tuple(G[i][j] for j in p) for i in p),tuple(L[i] for i in p)
def walks(st):
    orbit=set()
    queue=[st]
    while queue:
        x=queue.pop()
        if x in orbit:continue
        orbit.add(x)
        g,c=x
        for j in range(4):
            p=list(range(5))
            p[j],p[j+1]=p[j+1],p[j]
            queue.append(rotate(g,c,p))
        queue.append((g,tuple([0,2,1][i] for i in c)))
    return orbit
def number(G,L,n):
    val=0
    for j in reversed(range(n)):
        for i in reversed(range(j)):val=val*2+G[j][i]
    for i in reversed(range(n)):
        val=4*val+L[i]
    return val
@lru_cache(None)
def signature(n,num,distinguished,unsigned):
    digits=[(num//4**i)%4 for i in range(n)]
    matrix=[[0]*n for _ in range(n)]
    h=num//4**n
    for j in range(n):
        for i in range(j):
            matrix[i][j]=matrix[j][i]=h%2
            h//=2
    scores=[]
    for perm in permutations(range(n)):
        if distinguished and perm[0]:continue
        t,ls=rotate(matrix,digits,perm)
        scores.append(number(t,ls,n))
        if not unsigned:scores.append(number(t,[[0,2,1][a] for a in ls],n))
    return min(scores)
ones=defaultdict(list)
cuts=defaultdict(list)
grams=defaultdict(list)
for a in [A,B]:
    isnew=a is B
    for line in a['linear']:
        pt,t,num,*p,wt=line if isnew else [-1]+line
        n=3 if t in ('side','stat','square') else 4
        sig=(n,t=='square' or n==4,t in ('stat','square'))
        ones[sig,signature(n,num,*sig[1:])].append((isnew,pt,t,wt))
    for line in a['cuts']:
        pt,n,num,pos,zero,wt=line if isnew else [-1]+line
        cuts[n,num].append((isnew,pt,wt,pos,zero))
    for line,types,matrix in a['squares']:
        pt,t,n,num,*v=line if isnew else [-1]+line
        nfree=2 if (t=='core' and n==1) or n==0 else 1
        grams[n,num,t in ('sl','sh')].append((isnew,pt,t,v[0] if v else 0,nfree,types,matrix))
def evaluate(G,L):
    I=[int(x==0) for x in L]
    no=[1-x for x in I]
    def ff(i,j):
        return G[i][j]*no[i]*(L[i]==L[j])
    @lru_cache(None)
    def label(n,start,k):
        def one(p):
            seq=[G[i][j] for i in range(n) for j in p]
            if k==2:seq.append(G[p[0]][p[1]])
            out=int('0'+''.join(map(str,seq)),2)
            for i in p:out=out*4+L[i]
            return out
        return min(one(p) for p in permutations(range(start,start+k)))
    sums=[0]*3
    def channels(b,pt):
        if not b:return [0]
        if pt==-1:return [1,2]
        return [pt+1]
    def add(b,pt,t,wt,i=0):
        for j in channels(b,pt):
            # all tests in units of 10000
            u=0 if j==1 else 800
            v=1600-u
            if t=='high':val=3200-10000*G[3][4]
            elif t=='mass':val=10000*I[4]-5000
            elif t=='al':val=10000*I[4]-4700
            elif t=='ah':val=5000-10000*I[4]
            elif t=='stat':val=10000*ff(3,4)-800+(u if b else 1600*I[3])
            elif t=='side':val=10000*G[3][4]*no[3]*no[4]-800
            elif t=='min':val=10000*G[i][4]-2*(u*I[i]+v*no[i])
            elif t=='max':val=10000*(I[4]-G[i][4])
            elif t=='mono':val=10000*(G[i][4]-2*ff(i,4))
            elif t=='sl':val=v-10000*ff(0,4)
            elif t=='sh':val=10000*(ff(0,4)+I[4]*G[0][4])-v
            elif t=='square':
                assert I[0]
                val=64-(32*u)//100+4*u*G[0][3]-20000*G[0][3]*G[0][4]*(L[3]!=L[4])
            else:assert t=='core';val=10000
            sums[j]+=wt*val*47
    for n in range(5):
        num=number(G,L,n)
        raw=number(G,no,n)
        if n>=3:
            for hide in (True,False):
                for fix in (True,False):
                    idx=signature(n,raw if hide else num,fix,hide)
                    for args in ones.get(((n,fix,hide),idx),()):add(*args)
        for b,pt,w,pos,zero in cuts.get((n,num),()):
            def sign(i):
                code=label(n,i,1)
                return 1 if code in pos else 0 if code in zero else -1
            x=sign(n);y=sign(n+1)
            loss=8*10000*b if not x and not y else 470000*G[n][n+1]*(1+x*y)
            if not x and not y and not b:continue
            for j in channels(b,pt):sums[j]+=w*(loss-75200)
        for key,hide in ((num,False),(raw,True)):
            for b,pt,t,v,k,types,mat in grams.get((n,key,hide),()):
                if hide:codes=[G[0][i]*2+I[i] for i in (1,2)]
                else:codes=[label(n,n,k),label(n,n+k,k)]
                s,f=map(types.index,codes)
                add(b,pt,t,sum(row[s]*row[f] for row in mat),v)
    label.cache_clear()
    return sums
domain=set(extend())
print('domain',len(domain))
seen=0
top=[-10**100]*3
while domain:
    orbit=walks(next(iter(domain)))
    assert orbit<=domain
    domain.difference_update(orbit)
    values=[evaluate(*x) for x in orbit]
    means=[Fraction(sum(col),len(orbit)*470000) for col in zip(*values)]
    assert max(means)<0,means
    top=list(map(max,means,top))
    seen+=1
print('orbits',seen,'maxima',*top)

