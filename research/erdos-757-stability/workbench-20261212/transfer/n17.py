from itertools import combinations, permutations, product
from collections import Counter
from functools import cache

def bits(x):
    while x:
        y=x&-x
        yield y
        x-=y

def inc(d):
    n=len(d)
    cand=[sum(c) for k in (2,3) for c in combinations([1<<i for i in range(n)],k)]
    def go(edges,left,start):
        row=edges+tuple(1<<i for i,x in enumerate(left) for _ in range(x))
        if len(row)<=13:
            yield tuple(sorted(row+(0,)*(13-len(row))))
        for j in range(start,len(cand)):
            q=cand[j]
            if any((x&q).bit_count()>1 for x in edges):continue
            r=tuple(x-int(bool(q&1<<i)) for i,x in enumerate(left))
            if min(r)>=0:yield from go(edges+(q,),r,j+1)
    used=set()
    maps=[{q:sum(1<<p[i] for i in range(n) if q&1<<i) for q in range(1<<n)}
          for p in permutations(range(n)) if tuple(d[x] for x in p)==d]
    for row in go((),d,0):
        if row in used:continue
        used.update(tuple(sorted(m[x] for x in row)) for m in maps)
        yield row

@cache
def disjoint(z):
    return int.from_bytes(bytes(sum(1<<b for b in range(8) if not ((8*i+b)&z)) for i in range(1024)), 'little')

def bad(rows):
    # A chosen set of high-degree points and a matching of residual degree-two
    # points can complete to a cover of size six by one point per other edge.
    no=0
    n=max(rows).bit_length()
    for s in range(1<<n):
        r=sum(1<<i for i,x in enumerate(rows) if not (s&x))
        need=r.bit_count()+s.bit_count()-6
        if need<=0:return 1
        u=r
        while u:
            if u.bit_count()>=2*need:no |= 1<<u
            u=(u-1)&r
    return no

def complete(rows):
    no=bad(rows)
    if no&1:return
    free=[3-x.bit_count() for x in rows]
    adj=[0]*13
    def search(match):
        # Process a line all at once. Lines with identical pasts can be
        # permuted, so in each such class use an initial segment.
        k=max(free)
        if not k:
            yield tuple(adj)
            return
        i=free.index(k)
        free[i]=0
        choices=[]
        pred={}
        last={}
        for j in range(13):
            if free[j] and not rows[j]&rows[i]:
                w=rows[j],adj[j]
                if w in last:pred[j]=last[w]
                last[w]=j
                choices.append(j)
        for ns in combinations(choices,k):
            if any(j in pred and pred[j] not in ns for j in ns):continue
            M=match
            for j in ns:
                z=1<<i|1<<j
                M |= (match & disjoint(z))<<z
            if no&M:continue
            for j in ns:
                free[j]-=1
                adj[j]|=1<<i
                adj[i]|=1<<j
            yield from search(M)
            for j in ns:
                free[j]+=1
                adj[j]^=1<<i
                adj[i]^=1<<j
        free[i]=k
    yield from search(1)

def build(A,B):
    rows=list(A)
    for i,m in enumerate(B):
        for j in range(i+1,13):
            if m&1<<j:
                p=1<<max(rows).bit_length()
                rows[i]|=p
                rows[j]|=p
    return tuple(rows)

if __name__=="__main__":
 from delta import F,twinF
 out=open("save17","w")
 for d in [(4,4,3),(4,3,3,3),(3,3,3,3,3)]:
    for i,r in enumerate(inc(d)):
        if bad(r)&1:continue
        print(d,i,r,flush=True)
        c=z=0
        for m in complete(r):
            c+=1
            H=build(r,m)
            if F(H) or twinF(H):continue
            z+=1
            print('case',*H,file=out)
        print('count',c,z)
