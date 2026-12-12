from collections import Counter

for m,mod in ((3,0xB),(4,0x13),(5,0x25),(6,0x43)):
    q=1<<m
    def mul(a,b):
        x=0
        while b:
            if b&1: x^=a
            b>>=1
            a<<=1
            if a&q: a^=mod
        return x
    u=[[mul(a,b) for b in range(q)]for a in range(q)]
    cub=[u[x][u[x][x]] for x in range(q)]
    def P(x,y,c): return cub[x]^(u[x][u[y][y]] if m%2 else 0)^u[c][cub[y]]
    c=next(c for c in range(q) if all(P(x,1,c) for x in range(q)))
    f=[(u[x][y]<<m)|P(x,y,c) for x in range(q) for y in range(q)]
    cnt=Counter()
    for x in range(1,q*q):
        for y in range(x+1,q*q):
            if y<x^y:cnt[f[x]^f[y]^f[x^y]]+=1
    assert not cnt[0]
    sub=Counter()
    for a,b in [(a,1)for a in range(q)]+[(1,0)]:
        g=[f[(u[x][a]<<m)|u[x][b]] for x in range(q)]
        r=Counter(g[x]^g[y]^g[x^y]for x in range(1,q)for y in range(x+1,q)if y<x^y)
        assert not r[0] and all(t<q for t in r)
        if m%2:assert all(r[t]==(q-2)//6 for t in range(1,q))
        else:assert all(r[t]>=(1<<(m//2-1))-1 for t in range(1,q))
        sub.update(r)
    assert all(cnt[t]==sub[t] for t in range(1,q))
    print(m,c,sorted(Counter(sub.values()).items()),min(cnt.values()),flush=True)
