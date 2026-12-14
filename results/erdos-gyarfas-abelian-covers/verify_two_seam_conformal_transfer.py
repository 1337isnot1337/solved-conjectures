from functools import lru_cache
from itertools import product

def graph(rows):
    n = len(rows)
    adj = [set() for _ in range(2*n)]
    for i,j in product(range(n), repeat=2):
        if (rows[i] >> j) & 1:
            adj[i].add(n+j)
            adj[n+j].add(i)
    return adj, (0,1,n,n+1)

def exact(adj, t):
    full = (1 << len(adj))-1
    @lru_cache(None)
    def match(mask):
        if not mask:
            return True
        i = (mask & -mask).bit_length()-1
        return any(mask & (1 << j) and match(mask ^ (1 << i) ^ (1 << j))
                   for j in adj[i])
    def paths(s, end, allowed):
        def visit(v, mask, length):
            if v == end:
                yield mask, length
                return
            for w in adj[v]:
                bit = 1 << w
                if bit & allowed and not bit & mask:
                    yield from visit(w, mask | bit, length+1)
        return tuple(visit(s,1 << s,0))
    L, X = [], []
    for k in (1,2,3):
        i,j = [i for i in (1,2,3) if i!=k]
        a = paths(t[0],t[k],full ^ (1 << t[i]) ^ (1 << t[j]))
        b = paths(t[i],t[j],full ^ (1 << t[0]) ^ (1 << t[k]))
        L.append({d+e for m,d in a for n,e in b
                    if not m & n and match(full ^ m ^ n)})
    for w in t[2:]:
        allowed = full ^ (1 << w)
        X.append({d for m,d in paths(*t[:2],allowed) if match(allowed ^ m)})
    return L,X

def glued(A,B,swap):
    a,s = A
    b,t = B
    n = len(a)
    adj = [v.copy() for v in a]+[{u+n for u in v} for v in b]
    for k in range(2):
        v,w = s[2+k],t[2+(k^swap)]+n
        adj[v].add(w)
        adj[w].add(v)
    return adj, (s[0],s[1],t[0]+n,t[1]+n)

def predicted(A,B,swap):
    a,x=A
    b,y=B
    def sums(P,Q,offset=0):
        return {p+q+offset for p in P for q in Q}
    c=[set(),set(),set()]
    for i,j in product(range(2),repeat=2):
        c[1+(i^j^swap)] |= sums(a[1+i],b[1+j],2)
    for i in range(2):
        c[0] |= sums(a[0],b[1+i],2) | sums(a[1+i],b[0],2)
    no_x=c[0].copy()
    for i in range(2):
        c[0] |= sums(x[i],y[i^swap])
    return c,no_x

examples=[(3,3),(5,6,7),(3,12,13,14),(24,36,13,22,42,49)]
count,essential=0,0
for u,v,i in product(examples,examples,range(2)):
    a,b=graph(u),graph(v)
    assert all(len(e)==(2 if j in a[1] else 3) for j,e in enumerate(a[0]))
    assert all(len(e)==(2 if j in b[1] else 3) for j,e in enumerate(b[0]))
    want,reduced=predicted(exact(*a),exact(*b),i)
    got,_=exact(*glued(a,b,i))
    assert want==got, (u,v,i,want,got)
    count+=1
    if want[0]!=reduced:
        essential+=1
        if essential==1:
            print("Example where boundary-deletion states are needed:",u,v,i,sorted(want[0]-reduced))
print(count,"exact comparisons;",essential,"use boundary-deletion states essentially.")
for u,v,swap in product(examples,examples,range(2)):
    a,b=graph(u),graph(v)
    ca,ta=a
    cb,tb=b
    g,t=glued(a,b,swap)
    for left in (True,False):
        if left:
            active,other,endpoint_order=a,(cb,tb[2:]+tb[:2]),t
        else:
            active,other,endpoint_order=b,(ca,ta[2:]+ta[:2]),t[2:]+t[:2]
        L,X=exact(*active)
        _,Y=exact(*other)
        _,actual=exact(g,endpoint_order)
        expected=[set(X[0])|set(X[1])|{2+i+j for i in L[1]|L[2] for j in y} for y in Y]
        assert expected==actual,(u,v,swap,left,expected,actual)
print("64 oriented boundary-deletion comparisons passed.")


# A power-of-two cycle survives deletion of the distinguished endpoints.
cycle = (1,8,5,12,2,10,3,11)
assert len(set(cycle)) == 8 and not {0,7}.intersection(cycle)
for i,u in enumerate(cycle):
    v=cycle[(i+1)%8]
    l,r=min(u,v),max(u,v)-7
    assert 0 <= l < 7 and 0 <= r < 7 and (r-l)%7 in (0,1,3)
print("Explicit 8-cycle avoids both cap vertices:",cycle)
