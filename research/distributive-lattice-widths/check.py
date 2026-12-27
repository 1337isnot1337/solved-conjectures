# (B) L_{m,r}: size, intersection closed, meet-distributive by definition, width. (A) inequality and bound on random distributive lattices, with exact widths.
import itertools, random, math, sys
from math import comb
sys.setrecursionlimit(10000)
def width(S):              # sets as bitmasks, order = inclusion; width = n - max matching in the comparability graph (Dilworth)
    S=sorted(S,key=lambda x:(bin(x).count('1'),x)); n=len(S)
    up=[[j for j in range(n) if j!=i and S[i]&S[j]==S[i]] for i in range(n)]
    mt=[-1]*n
    def aug(i,seen):
        for j in up[i]:
            if j not in seen:
                seen.add(j)
                if mt[j]<0 or aug(mt[j],seen): mt[j]=i; return True
        return False
    return n-sum(aug(i,set()) for i in range(n))
def Lmr(m,r):
    full=(1<<m)-1; out=[]
    for K in range(1<<m):
        c=full&~K
        if c==0 or bin(K&((1<<(c.bit_length()-1))-1)).count('1')<=r-1: out.append(K)
    return out
for m,r in [(2,1),(5,2),(6,2),(6,3),(8,3),(7,4),(9,3)]:
    L=Lmr(m,r); Ls=set(L); full=(1<<m)-1
    ok=len(L)==sum(comb(m,s) for s in range(r+1)) and all(a&b in Ls for a in L for b in L) and 0 in Ls and full in Ls
    for K in L:            # definition: interval [meet of lower covers, K] is Boolean, computed in the poset L itself
        below=[x for x in L if x!=K and x&K==x]; cov=[x for x in below if not any(y!=x and x&y==x for y in below)]
        if cov:
            mu=K
            for x in cov: mu&=x
            ok&= mu in Ls and sum(1 for x in L if x&K==x and x&mu==mu)==2**len(cov) and len({K&~x for x in cov})==len(cov) and all(bin(K&~x).count('1')==1 for x in cov)
    w=width(L); print('L',m,r,'size',len(L),'ok',ok,'width',w,'C(m,r-1)',comb(m,r-1),'ratio',round(w/len(L),4))
def ideals(n,below):
    out=[0]
    for p in range(n): out+= [x|1<<p for x in out if below[p]&x==below[p]]
    return out
random.seed(1); worst=0; d=(3-math.log2(5))/4; k=(1-d)/math.log(1/d); C=1/(2*math.sqrt(math.log(2))*k); print('delta',d,'kappa',k,'C',C)
cnt=0
for t in range(150):
    n=random.randint(1,10); q=random.choice([.05,.1,.2,.4,.7]); below=[0]*n
    for p in range(n):
        for a in range(p):
            if random.random()<q: below[p]|=1<<a|below[a]
    L=ideals(n,below); N=len(L)
    if N<2 or N>260: continue
    cnt+=1; f=[sum(x>>p&1 for x in L)/N for p in range(n)]; assert any(d<=y<=1-d for y in f)
    worst=max(worst,width(L)*math.sqrt(math.log(N))/N)
print('random distributive lattices',cnt,'max w*sqrt(ln N)/N =',round(worst,4),'<= C',worst<=C)
print('Boolean', [round(comb(n,n//2)*math.sqrt(n*math.log(2))/2**n,4) for n in (1,2,5,10,50,400)])
