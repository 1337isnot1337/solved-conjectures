from itertools import combinations_with_replacement,permutations,product
from random import Random
r=Random(390)
def exact(c,opts):
    m=len(c); target=[2*x for x in c]
    for E in product(*opts):
        deg=[0]*m;D=[set() for _ in c]
        for a,b in E:deg[a]+=1;deg[b]+=1;D[a].add(b);D[b].add(a)
        if deg!=target:continue
        seen={0};todo=[0]
        while todo:
            v=todo.pop();z=D[v]-seen;seen|=z;todo+=list(z)
        if len(seen)==m:return True
    return False

def brute(c,opts):
    S=tuple(a for a,n in enumerate(c) for _ in range(n))
    def test(L):
        J=[tuple(sorted((a,b))) for a,b in zip(L,L[1:]+L[:1])]
        M={}
        def aug(i,seen):
            for j,v in enumerate(J):
                if j in seen or v not in opts[i]:continue
                seen.add(j)
                if j not in M or aug(M[j],seen):M[j]=i;return True
            return False
        return all(aug(i,set()) for i in range(len(opts)))
    return any(test((S[0],)+L) for L in set(permutations(S[1:])))

for j in range(430):
    n=r.randrange(3,7);m=r.randrange(1,min(4,n+1));c=[1]*m
    for _ in range(n-m):c[r.randrange(m)]+=1
    pairs=list(combinations_with_replacement(range(m),2))
    opt=[set(r.sample(pairs,r.randrange(1,min(4,len(pairs)+1)))) for _ in range(n)]
    assert exact(c,opt)==brute(c,opt)
assert not exact([2,3],[{(0,1)}]*3+[{(1,1)},{(0,0),(1,1)}])
print('430 exact signature-ILP versus cyclic-order decisions and one fractional obstruction')


def run_matchings(left,right,allow,k):
    if max(left)>max(right):
        return run_matchings(right,left,{(b,a) for a,b in allow},k)
    q=max(left)+1; h=max(right)+1
    n=len(left)
    lists=[{j for j,b in enumerate(right) if (a,b) in allow} for a in left]
    def matching(forced=None):
        owner={} if forced is None else {forced[1]:forced[0]}
        def aug(i,seen):
            for s in sorted(lists[i]):
                if s in seen:continue
                seen.add(s)
                if s not in owner or aug(owner[s],seen):
                    owner[s]=i;return True
            return False
        for i in range(n):
            if forced is not None and i==forced[0]:continue
            assert aug(i,set() if forced is None else {forced[1]})
        return {i:s for s,i in owner.items()}
    def comp(Ms):
        D=[set() for _ in range(q+h)]
        for M in Ms:
            for i,s in M.items():
                a=left[i];b=q+right[s];D[a].add(b);D[b].add(a)
        seen={}
        for a in range(q+h):
            if a in seen:continue
            seen[a]=a;todo=[a]
            while todo:
                for b in D[todo.pop()]-set(seen):seen[b]=a;todo.append(b)
        return seen
    M={i:i for i in range(n)} if all(i in lists[i] for i in range(n)) else matching()
    Ms=[M];kind='greedy'
    if q>=3 and len(set(comp(Ms).values()))==q:
        inv={s:i for i,s in M.items()}
        witness={}
        for i,R in enumerate(lists):
            for s in R:
                a,b=left[i],left[inv[s]]
                if a!=b:witness[a,b]=s
        D=[sorted(b for a,b in witness if a==i) for i in range(q)]
        def cycle():
            for a,b in witness:
                todo=[(b,)];seen={b}
                while todo:
                    P=todo.pop(0)
                    for y in D[P[-1]]:
                        if P==(b,) and y==a:continue
                        if y==a:return (a,*P)
                        if y not in seen:seen.add(y);todo.append((*P,y))
        def rotate(L):
            F=M.copy()
            S=[witness[a,b] for a,b in zip(L[-1:]+L[:-1],L)]
            for a,b in zip(S,S[1:]+S[:1]):
                i=inv[a];assert b in lists[i];F[i]=b
            assert len(set(F.values()))==n
            return F
        C=cycle()
        if C is not None:Ms=[M,rotate(C)];kind='cycle'
        else:
            b=next(i for i in range(q) if len(D[i])>=2)
            a,c=D[b][:2];Ms=[rotate((a,b)),rotate((b,c))];kind='tree'
        assert len(set(comp(Ms).values()))<=q-2
    while len(set((C:=comp(Ms)).values()))>1:
        i,s=next((i,s) for i,R in enumerate(lists) for s in R if C[left[i]]!=C[q+right[s]])
        Ms.append(matching((i,s)))
    assert len(Ms)<=max(2,q-1) and len(Ms)<=2*k
    Ms += [Ms[0]]*(2*k-len(Ms))
    D=[[] for _ in range(q+h)];E=[]
    for M in Ms:
        for i,s in M.items():
            a,b=left[i],q+right[s];j=len(E);E.append((a,b));D[a].append((j,b));D[b].append((j,a))
    used=set();stack=[0];route=[]
    while stack:
        u=stack[-1]
        while D[u] and D[u][-1][0] in used:D[u].pop()
        if D[u]:
            j,v=D[u].pop();used.add(j);stack.append(v)
        else:route.append(stack.pop())
    route=route[::-1]
    assert route[0]==route[-1] and len(used)==len(E)
    route.pop()
    for i in range(q):assert route.count(i)==k*left.count(i)
    for j in range(h):assert route.count(q+j)==k*right.count(j)
    assert all((a,b-q) in allow if a<q else (b,a-q) in allow
               for a,b in zip(route,route[1:]+route[:1]))
    return kind

counts={'tree':0,'cycle':0,'greedy':0}
for f in range(3,10):
    X=list(range(f));ID={(i,i) for i in X}
    star=ID|{(i,0) for i in X}|{(0,i) for i in X}
    cyc=ID|{(i,(i+1)%f) for i in X}
    counts[run_matchings(X,X,star,f//2)]+=1
    counts[run_matchings(X,X,cyc,f//2)]+=1
for j in range(680):
    n=r.randint(3,9);a=r.randrange(1,min(n,6));b=r.randrange(1,min(n,6))
    L=list(range(a))+[r.randrange(a) for _ in range(n-a)]
    R=list(range(b))+[r.randrange(b) for _ in range(n-b)]
    A={(x,y) for x in range(a) for y in range(b) if r.random()<.81}
    ok=all(sum(any((x,y) in A for x in range(a) if m>>x&1) for y in R)>
           sum(m>>x&1 for x in L) for m in range(1,(1<<a)-1))
    if not ok or any(not any((x,y) in A for x in L) for y in R) or any(not any((x,y) in A for y in R) for x in L):continue
    counts[run_matchings(L,R,A,max(1,min(a,b)//2))]+=1
assert min(counts.values())>0
print('Connected matching-bundle Euler reconstructions:',counts)


from heapq import heapify, heappop, heappush
from collections import deque

def match_caps(L,allow):
    owner={}
    near=[sorted(A) for A in allow]
    def aug(i,seen):
        for j in near[i]:
            if j in seen:continue
            seen.add(j)
            if j not in owner or aug(owner[j],seen):
                owner[j]=i;return True
        return False
    return owner if all(aug(i,set()) for i in L) else None

def lift_tree(p,B,T):
    q=len(p); R={s for _,_,s in T};d=[0]*q
    E=[]
    for i,j,s in T:
        assert i in B[s] and j in B[s] and i!=j
        d[i]+=1;d[j]+=1;E.extend([(i,s),(j,s)])
    req=[]; allow=[]
    for i in range(q):
        for _ in range(2*p[i]-d[i]):
            req.append(i);allow.append({(s,j) for s,A in enumerate(B) if s not in R and i in A for j in range(2)})
    M=match_caps(range(len(req)),allow)
    assert M is not None and len(M)==len(req)
    E.extend((req[k],s) for (s,_),k in M.items())
    N=len(B);D=[[] for _ in range(q+N)]
    for k,(a,s) in enumerate(E):
        D[a].append((k,q+s));D[q+s].append((k,a))
    assert [len(D[i]) for i in range(q)]==[2*x for x in p]
    assert all(len(A)==2 for A in D[q:])
    seen=set();todo=[0];rev=[]
    while todo:
        i=todo[-1]
        while D[i] and D[i][-1][0] in seen:D[i].pop()
        if D[i]:
            e,j=D[i].pop();seen.add(e);todo.append(j)
        else:rev.append(todo.pop())
    assert len(seen)==len(E) and rev[0]==rev[-1]
    tour=rev[-2::-1]
    assert sorted(i-q for i in tour if i>=q)==list(range(N))
    assert all(tour.count(i)==p[i] for i in range(q))
    assert all((a in B[b-q] if a<q else b in B[a-q]) for a,b in zip(tour,tour[1:]+tour[:1]))

def repair(p,B,T,t):
    q=len(p);A={s for _,_,s in T};R=[i for i in range(q) if sum(i in Z for Z in B)==p[i]+t and all(i in B[s] for s in A)]
    if q!=t+2 or not R:return T,False
    assert len(R)==1
    i=R[0]
    if sum(i in (a,b) for a,b,s in T)!=1:return T,False
    k,(x,y,s)=next((k,E) for k,E in enumerate(T) if i not in E[:2])
    parts={i};todo=[i]
    for v in todo:
        for j,(a,b,_) in enumerate(T):
            if j!=k and v in (a,b):
                w=b if a==v else a
                if w not in parts:parts.add(w);todo.append(w)
    z=y if x in parts else x
    return T[:k]+[(i,z,s)]+T[k+1:],True

def generic_tree(q,B):
    def grow(group,used,T):
        if len(group)==q:return T
        for j,A in enumerate(B):
            if j in used:continue
            for a in sorted(A&group):
                for b in sorted(A-group):
                    ans=grow(group|{b},used|{j},T+[(a,b,j)])
                    if ans is not None:return ans
    return grow({0},set(),[])

def universal_tree(p,B):
    q=len(p);m=q-1
    R=set(i for i,A in enumerate(B) if len(A)==q)
    R=set(sorted(R)[:m]); assert len(R)==m
    low=[max(0,2*x-m) for x in p]; high=[2*x-1 for x in p]
    token=[i for i in range(q) for _ in range(high[i])]
    slots=[s for s in range(len(B)) if s not in R for _ in range(2)]
    M=match_caps(range(len(slots)),[{j for j,i in enumerate(token) if i in B[s]} for s in slots])
    assert M is not None
    F={h:token[k] for k,h in M.items()}; assert len(F)==len(slots)
    while True:
        W=[sum(x==j for x in F.values()) for j in range(q)]
        i=next((j for j in range(q) if W[j]<low[j]),None)
        if i is None:break
        wait=deque([i]);prev={i:None};out=None
        while wait and out is None:
            x=wait.popleft()
            for h,s in enumerate(slots):
                if x not in B[s] or F[h] in prev:continue
                y=F[h];prev[y]=(x,h)
                if W[y]>low[y]:out=y;break
                wait.append(y)
        assert out is not None
        while out!=i:
            x,h=prev[out];F[h]=x;out=x
    d=[2*p[i]-W[i] for i in range(q)]
    assert min(d)>=1 and sum(d)==2*m
    leaves=[i for i,x in enumerate(d) if x==1];heapify(leaves)
    T=[]
    for i,k in enumerate(d[:]):
        for _ in range(k-1):
            v=heappop(leaves);T.append((i,v));d[i]-=1
            if d[i]==1:heappush(leaves,i)
    assert len(leaves)==2;T.append(tuple(leaves))
    return [(a,b,s) for (a,b),s in zip(T,sorted(R))]

n_tree=n_swap=n_univ=0
for t in range(2,8):
    q=t+2; p=[t]*q;B=[set(range(q)) for _ in range(2*t)]+[set(range(1,q)) for _ in range(q*t-2*t)]
    T=[(i,i+1,i) for i in range(q-1)]
    T,sw=repair(p,B,T,t);assert sw
    lift_tree(p,B,T);n_swap+=1
    for j in range(72):
        q=r.randrange(2,2*t+2);p=[r.randrange(t,t+3) for _ in range(q)]
        B=[set(range(q)) if s<q-1 else {i for i in range(q) if r.random()<.82} for s in range(sum(p))]
        if any(not X for X in B):continue
        U=(1<<q)-1
        hist=[0]*(U+1)
        for A in B:hist[sum(1<<i for i in A)]+=1
        for bit in range(q):
            b=1<<bit
            for block in range(b,U+1,2*b):
                for m in range(block,block+b):
                    hist[m]+=hist[m-b]
        dem=[0]*(U+1)
        for m in range(1,U+1):
            b=m&-m;dem[m]=dem[m^b]+p[b.bit_length()-1]
        if not all(len(B)-hist[U^m]>=dem[m]+t for m in range(1,U)):continue
        lift_tree(p,B,universal_tree(p,B));n_univ+=1
        if q<=t+2:
            T=generic_tree(q,B);assert T is not None
            T,sw=repair(p,B,T,t);lift_tree(p,B,T);n_tree+=1
assert n_tree and n_univ
print(f'{n_tree} arbitrary rainbow reserves, {n_swap} forced leaf exchanges, {n_univ} universal-port degree realizations')

for t in range(2,8):
    q=2*t+1;p=[t]*q
    B=[{i,(i+1)%q} for i in range(q) for _ in range(t)]
    assert all(sum(any(mask>>i&1 for i in A) for A in B)>=sum(p[i] for i in range(q) if mask>>i&1)+t
               for mask in range(1,(1<<q)-1))
    T=[(i,i+1,i*t) for i in range(q-1)]
    lift_tree(p,B,T)
print('6 tight pair-signature trees at q=2t+1')


def interval_load(B,R,low,high):
    q=len(low);types=[i for i in range(q) for _ in range(high[i])]
    slots=[s for s in range(len(B)) if s not in R for _ in range(2)]
    M=match_caps(range(len(slots)),[{j for j,i in enumerate(types) if i in B[s]} for s in slots])
    assert M is not None
    F={h:types[k] for k,h in M.items()}
    while True:
        W=[sum(x==j for x in F.values()) for j in range(q)]
        i=next((j for j in range(q) if W[j]<low[j]),None)
        if i is None:return W
        wait=deque([i]);prev={i:None};out=None
        while wait and out is None:
            x=wait.popleft()
            for h,s in enumerate(slots):
                if x not in B[s] or F[h] in prev:continue
                y=F[h];prev[y]=(x,h)
                if W[y]>low[y]:out=y;break
                wait.append(y)
        assert out is not None
        while out!=i:
            x,h=prev[out];F[h]=x;out=x

def nearly_tree(p,B,R,t):
    q=len(p);m=q-1
    omit=[i for i in range(q) if all(i not in B[s] for s in R)]
    assert len(omit)<=1
    if omit:
        (x,)=omit;R=set(R)
        R.remove(min(R))
        s=next(s for s,A in enumerate(B) if x in A and len(A)>1)
        R.add(s)
        critical=[i for i in range(q) if i!=x and m==2*t and
                  all(i in B[v] for v in R) and sum(i in A for A in B)==p[i]+t]
        assert len(critical)<=1
        y=critical[0] if critical else min(B[s]-{x})
        lo=[max(0,2*p[i]-(1 if i==x else m if i==y else m-1)) for i in range(q)]
        hi=[2*p[i]-(2 if i==y else 1) for i in range(q)]
        b=interval_load(B,R,lo,hi)
        d=[2*p[i]-b[i]-int(i in (x,y)) for i in range(q)]
        assert d[x]==0 and all(d[i]>0 for i in range(q) if i!=x)
        leaves=[i for i,v in enumerate(d) if v==1];heapify(leaves)
        T=[]
        for i,v in enumerate(d[:]):
            for _ in range(v-1):
                a=heappop(leaves);T.append((i,a));d[i]-=1
                if d[i]==1:heappush(leaves,i)
        assert len(leaves)==2;T.append(tuple(leaves))
        return [(x,y,s)]+[(a,b,z) for (a,b),z in zip(T,sorted(R-{s}))],bool(critical)
    f=[sum(i not in B[s] for s in R) for i in range(q)]
    lo=[max(0,2*p[i]-m+f[i]) for i in range(q)]
    hi=[2*p[i]-1 for i in range(q)]
    b=interval_load(B,R,lo,hi)
    d=[2*p[i]-b[i] for i in range(q)]
    owner={s:set() for s in R}
    def aug(i,seen):
        for s in sorted(R):
            if s in seen or i not in B[s] or i in owner[s]:continue
            seen.add(s)
            if len(owner[s])<2:owner[s].add(i);return True
            for j in sorted(owner[s]):
                if aug(j,seen):
                    owner[s].remove(j);owner[s].add(i);return True
        return False
    for i,k in enumerate(d):
        for _ in range(k):assert aug(i,set())
    def components(skip=None):
        D=[[] for _ in p];C={}
        for s,X in owner.items():
            if s==skip:continue
            a,b=sorted(X);D[a].append(b);D[b].append(a)
        for i in range(q):
            if i in C:continue
            todo=[i];C[i]=i
            for x in todo:
                for j in D[x]:
                    if j not in C:C[j]=i;todo.append(j)
        return C
    while len(set((C:=components()).values()))>1:
        a=next(s for s in owner if len(set(components(s).values()))==len(set(C.values())))
        b=next(s for s in owner if C[min(owner[s])]!=C[min(owner[a])])
        x=min(owner[a]&B[b]);y=min(owner[b]&B[a])
        owner[a].remove(x);owner[b].remove(y);owner[a].add(y);owner[b].add(x)
        assert len(set(components().values()))<len(set(C.values()))
    return [(a,b,s) for s in sorted(R) for a,b in [sorted(owner[s])]],False

near=forced=0
for t in range(2,7):
    q=2*t+1;m=q-1
    p=[t]*q;p[1]+=1
    N=sum(p)
    # All initially reserved ports miss x. Label y is tight with reserve
    # t and sees every slot in the corrected reserve, forcing its choice.
    B=[set(range(1,q)) for _ in range(m)]
    B += [set(range(q))]
    B += [set(range(q))-{1} for _ in range(2*t-1)]
    B += [set(range(2,q)) for _ in range(N-len(B))]
    T,hit=nearly_tree(p,B,set(range(m)),t);assert hit
    lift_tree(p,B,T);forced+=1
    for _ in range(35):
        q=r.randrange(3,2*t+2);m=q-1;p=[r.randrange(t,t+3) for i in range(q)]
        B=[set(range(q))-{r.randrange(q)} for _ in range(m)]
        B += [set(range(q)) for _ in range(sum(p)-m)]
        T,_=nearly_tree(p,B,set(range(m)),t)
        lift_tree(p,B,T);near+=1
print(f'{near} near-universal degree/swap lifts and {forced} mandatory pendant-anchor choices')


def partial_hub(p,B,groups,assigned):
    # groups are lists of equal-profile physical slots; slots outside them
    # have singleton groups. assigned pairs are (label, group-index).
    q=len(p);states=[set(B[X[0]]) for X in groups]
    assert all(all(B[s]==B[X[0]] for s in X) for X in groups)
    assert sorted(sum(groups,[]))==list(range(len(B)))
    use=[0]*len(groups);d=[0]*q;E=[]
    for i,j in assigned:
        assert i in states[j];use[j]+=1;d[i]+=1;E.append((i,j))
    assert all(x<=2*len(groups[j]) for j,x in enumerate(use))
    assert all(x<=2*p[i] for i,x in enumerate(d))
    req=[];opts=[]
    for i in range(q):
        for _ in range(2*p[i]-d[i]):
            req.append(i);opts.append({(j,z) for j,A in enumerate(states) if i in A
                                      for z in range(2*len(groups[j])-use[j])})
    M=match_caps(range(len(req)),opts)
    if M is None:return False
    E.extend((req[k],j) for (j,z),k in M.items())
    D=[[] for _ in range(q+len(groups))]
    for h,(i,j) in enumerate(E):D[i].append((h,q+j));D[q+j].append((h,i))
    seen=set();todo=[0];out=[]
    while todo:
        i=todo[-1]
        while D[i] and D[i][-1][0] in seen:D[i].pop()
        if D[i]:
            h,j=D[i].pop();seen.add(h);todo.append(j)
        else:out.append(todo.pop())
    assert len(seen)==len(E)
    A=out[-2::-1];copy=[list(X) for X in groups]
    tour=[i if i<q else ('port',copy[i-q].pop()) for i in A]
    assert sorted(x[1] for x in tour if isinstance(x,tuple))==list(range(len(B)))
    assert all(tour.count(i)==p[i] for i in range(q))
    assert all((x in B[y[1]] if isinstance(y,tuple) else y in B[x[1]])
               for x,y in zip(tour,tour[1:]+tour[:1]))
    return True

hub=twos=0
for t in range(2,8):
    q=2*t+1;p=[t]*q
    # Two groups, one potential critical singleton y sees both and only t
    # non-reserved neighbors in addition to the full base demand adjustment.
    x,y=0,1
    B=[set(range(1,q)) for _ in range(t)]+[{x,y}]
    B += [set(range(q)) for _ in range(t-1)]
    B += [set(range(q))-{y} for _ in range(sum(p)-len(B))]
    G=[list(range(t)),[t]]+[[s] for s in range(t+1,len(B))]
    R=[(i,0) for i in range(1,q)]+[(x,1),(y,1)]
    assert partial_hub(p,B,G,R);twos+=1
    for trial in range(22):
        q=r.randrange(4,2*t+2) if t>=2 else 4
        z=r.randrange(2,q)
        C=[[] for _ in range(z)]
        for i in range(q):C[i if i<z else r.randrange(z)].append(i)
        F=[(x,y) for P in C for x,y in zip(P,P[1:])]
        A={i for P in C for i in r.sample(P,r.randrange(1,len(P)+1))}
        cap=(z+1)//2
        B=[{x,y} for x,y in F]+[A.copy() for _ in range(cap)]
        B += [set(range(q)) for _ in range(q*t-len(B))]
        G=[[s] for s in range(len(F))]+[list(range(len(F),len(F)+cap))]
        G += [[s] for s in range(len(F)+cap,len(B))]
        R=[(i,j) for j,(x,y) in enumerate(F) for i in (x,y)]
        R += [(min(A&set(P)),len(F)) for P in C]
        assert partial_hub([t]*q,B,G,R)
        hub+=1
print(f'{twos} two-signature critical-connector lifts and {hub} broad-hub forest lifts')

# Two-layer obstruction and representative compression witness.
for t in range(2, 13):
    q = 2*t + 1
    ports = [set(range(q))] * t
    home = [0] * t
    for i in range(1, q):
        ports.extend([{0, i}] * (3*q))
        home.extend([i] * (3*q))
    X, Y = home.copy(), home.copy()
    for h in range(t):
        a, b = 2*h+1, 2*h+2
        sa, sb = t+(a-1)*3*q, t+(b-1)*3*q
        X[h], Y[h] = a, b
        X[sa], Y[sa] = 0, a
        X[sb], Y[sb] = b, 0
    assert sum(a != h for a, h in zip(X, home)) == 2*t
    assert sum(b != h for b, h in zip(Y, home)) == 2*t
    for H in range(q):
        A = [s for s, h in enumerate(home) if h == H]
        req = [s for s in A if (X[s], Y[s]) != (H, H)]
        kept = {A[0]}
        K = 2*(q-1)
        for i in range(q):
            for j in range(q):
                if (i, j) != (H, H):
                    kept.update([s for s in A if {i, j} <= ports[s]][:K])
        used = set()
        order = sorted(req, key=lambda s: sum({X[s], Y[s]} <= ports[k] for k in A) >= K)
        x = dict.fromkeys(kept, H)
        y = x.copy()
        for s in order:
            candidates = [k for k in A if {X[s], Y[s]} <= ports[k]]
            k = s if len(candidates) < K else min((set(candidates) & kept)-used)
            assert k in kept and k not in used
            used.add(k)
            x[k], y[k] = X[s], Y[s]
        assert sorted(x.values()) == sorted([X[s] for s in req] + [H]*(len(kept)-len(req)))
        assert sorted(y.values()) == sorted([Y[s] for s in req] + [H]*(len(kept)-len(req)))
        assert sorted((x[k], y[k]) for k in used) == sorted((X[s], Y[s]) for s in req)
        if H:
            assert len(A) > len(kept)
    assert sorted(X) == sorted(Y) == sorted(home)
    assert all({i, j} <= P for i, j, P in zip(X, Y, ports))
print('11 two-layer obstruction and compression witness replays')
# Three pair-component transversals: replay exact cuts and physical Euler lifts.
def three_transversal_replay():
    import random
    rng = random.Random(2342)
    lifts = {"same": 0, "opposite-center": 0, "tight-center": 0}
    for t in range(2, 7):
        q = 2*t+1
        all_q = set(range(q))
        demand = [t]*q
        for trial in range(50):
            cuts = sorted(rng.sample(range(1, q), 2))
            C = [list(range(a, b)) for a, b in zip([0]+cuts, cuts+[q])]
            F = [(i, j) for P in C for i, j in zip(P, P[1:])]
            A = [{x,y} for x,y in F]
            parts = [[P[::2], P[1::2]] for P in C]
            color = [rng.randrange(2) if parts[i][1] else 0 for i in range(3)]
            S = [set(parts[i][color[i]]) for i in range(3)]
            u = [rng.choice(sorted(s)) for s in S]
            v = [rng.choice(sorted(s)) for s in S]
            opposite = None
            if trial%3==0:
                opposite = next(i for i in range(3) if len(C[i])>=2)
                v[opposite] = rng.choice(parts[opposite][1-color[opposite]])
            A += [set(u),set(v)]
            if trial%3==1:
                want = rng.randrange(3)
                I = set().union(*[S[i] if i==want else set(C[i])-S[i] for i in range(3)])
                h = t*(len(I)+1)-sum(bool(a&I) for a in A)
                if not (0<=h<=q*t-len(A)):
                    continue
                A += [all_q]*h+[all_q-I]*(q*t-len(A)-h)
            else:
                A += [all_q]*(q*t-len(A))
            fam = [{i for i in range(q) if m>>i&1} for m in range(1,(1<<q)-1)]
            slack = {frozenset(I):sum(bool(a&I) for a in A)-t*len(I) for I in fam}
            if min(slack.values())<t:
                continue
            if opposite is None:
                risks = [set().union(*[S[i] if i==j else set(C[i])-S[i] for i in range(3)]) for j in range(3)]
                tight = [i for i,P in enumerate(risks) if slack[frozenset(P)]==t]
                assert len(tight)<=1
                center = tight[0] if tight else 0
                lifts["tight-center" if tight else "same"]+=1
            else:
                center = opposite
                lifts["opposite-center"]+=1
            j,k = [i for i in range(3) if i!=center]
            E = F+[(u[center],u[j]),(v[center],v[k])]
            for I in fam:
                a = sum((x in I)!=(y in I) for x,y in E)
                b = sum(x not in I and y not in I and bool(A[s]&I) for s,(x,y) in enumerate(E))
                assert a+2*b<=2*slack[frozenset(I)]
            groups = [[i] for i in range(len(A))]
            reserve = [(i,s) for s,e in enumerate(E) for i in e]
            assert partial_hub(demand,A,groups,reserve)
    assert all(lifts.values()), lifts
    print("Three-pair-component transversal lifts:", lifts)

three_transversal_replay()

# Even-path witness supports, including one shared witness-path overlap.
def monochromatic_bridge_replay():
    counter = [0, 0]
    for overlap in (0,1):
        for c in range(3,7):
            q = 3*c
            if (q%2) == overlap:
                q += 1
            t = q//2
            assert q-1+overlap==2*t
            C = [list(range(3*i,3*i+3)) for i in range(c)]
            if q>3*c:
                C[-1].append(q-1)
            F = [(i,j) for P in C for i,j in zip(P,P[1:])]
            E = F+[(C[0][0],P[0]) for P in C[1:]]
            A = [set(e) for e in F]
            support = []
            for i,P in enumerate(C[1:]):
                s = {C[0][0],P[0]}
                path = set()
                Q = C[0] if overlap and i<2 else P
                s.add(Q[2])
                path.update(zip(Q[:2],Q[1:3]))
                A.append(s)
                support.append(path)
            collisions = [(i,j) for i,P in enumerate(support) for j,Q in enumerate(support[:i]) if P&Q]
            assert len(collisions)==overlap
            A += [set(range(q))]*(t*q-len(A))
            assert len(A)==q*t
            B=A[:len(E)]
            for mask in range(1,(1<<q)-1):
                has = lambda i: bool(mask>>i&1)
                cross = sum(has(x)!=has(y) for x,y in E)
                foreign = [s for s,(x,y) in enumerate(E) if not has(x) and not has(y) and any(map(has,B[s]))]
                assert all(s>=len(F) for s in foreign)
                assert cross+2*len(foreign)<=q-1+overlap
            assert partial_hub([t]*q,A,[[i] for i in range(len(A))],[(i,s) for s,e in enumerate(E) for i in e])
            counter[overlap]+=1
    print("Disjoint and overlapping monochromatic bridge witness lifts:",counter)

monochromatic_bridge_replay()

# The two remaining parity distances for actual physical transversals.
def unrestricted_transversal_replay():
    import random
    rng = random.Random(2347)
    counts = {"distance2":0,"distance3":0,"complement-tight":0}
    for t in range(3,6):
        q=2*t+1
        allq=set(range(q))
        for trial in range(60):
            size=[2,2,2]
            for i in range(q-6):
                size[rng.randrange(3)]+=1
            bounds=[0,size[0],size[0]+size[1],q]
            C=[list(range(bounds[i],bounds[i+1])) for i in range(3)]
            F=[(i,j) for arr in C for i,j in zip(arr,arr[1:])]
            u=[rng.choice(arr[::2]) for arr in C]
            dist=2+trial%2
            same=rng.randrange(3) if dist==2 else -1
            v=[rng.choice(arr[::2] if i==same else arr[1::2]) for i,arr in enumerate(C)]
            P=[set(e) for e in F]+[set(u),set(v)]
            cut=None
            if dist==3 and trial%3==1:
                i=rng.randrange(3)
                cut=set().union(*(set(arr[1::2] if j==i else arr[::2]) for j,arr in enumerate(C)))
                assert 0<len(cut)<q
                P += [cut]*(t*(len(cut)-1))+[allq-cut]*(t*(q-len(cut)-1))
            else:
                P += [allq]*(q*t-len(P))
            assert len(P)==q*t
            fam=[{i for i in range(q) if m>>i&1} for m in range(1,(1<<q)-1)]
            slack={frozenset(I):sum(bool(a&I) for a in P)-t*len(I) for I in fam}
            if min(slack.values())<t:
                continue
            safe=None
            for center in range(3):
                j,k=[i for i in range(3) if i!=center]
                for a,b in ((u,v),(v,u)):
                    E=F+[(a[center],a[j]),(b[center],b[k])]
                    S=P[:len(F)]+[set(a),set(b)]+P[len(F)+2:]
                    def good(I):
                        cross=sum((x in I)!=(y in I) for x,y in E)
                        foreign=sum(x not in I and y not in I and bool(s&I) for (x,y),s in zip(E,S))
                        return cross+2*foreign<=2*slack[frozenset(I)]
                    if all(map(good,fam)):
                        safe=E,S
                        break
                if safe:
                    break
            assert safe is not None
            E,S=safe
            assert partial_hub([t]*q,S,[[i] for i in range(len(S))],[(i,s) for s,e in enumerate(E) for i in e])
            counts["distance"+str(dist)]+=1
            if cut is not None:
                assert slack[frozenset(cut)]==slack[frozenset(allq-cut)]==t
                counts["complement-tight"]+=1
    assert all(counts.values()),counts
    print("Unrestricted two-port parity lifts:",counts)
unrestricted_transversal_replay()

# Opposite-parity quotient chain, and the tight-set endpoint switch.
def opposite_quotient_chain_replay():
    import random
    rng=random.Random(1514)
    count={"fixed":0,"twins":0,"forced-switch":0,"below-max":0}
    for t in range(3,6):
        for trial in range(48):
            below = trial%4 == 3
            q=2*t+1-below
            allq=set(range(q))
            c=rng.randrange(3,min((q+1)//2,5)+1)
            twins=trial%4 == 2
            if not twins and 2*c > q:
                c-=1
            size=[2]*c
            if twins:
                size[-1]=1
            for h in range(q-sum(size)):
                size[rng.randrange(c-int(twins))]+=1
            assert sum(size)==q
            C=[]
            h=0
            for n in size:
                C.append(list(range(h,h+n)))
                h+=n
            F=[(i,j) for arr in C for i,j in zip(arr,arr[1:])]
            Q=[(C[i][0] if i==0 else C[i][1],C[i+1][0]) for i in range(c-1)]
            base=F+Q
            pattern = [1]+[rng.randrange(2) for _ in range(c-2)]+[1]
            I=set().union(*(set(arr[p::2]) for arr,p in zip(C,pattern)))
            signatures=[set(e) for e in F]
            broad=[]
            for s,e in enumerate(Q):
                H=set(e)
                if s==0:
                    H.add(C[0][1])
                if not H&I and I:
                    H.add(rng.choice(sorted(I)))
                while len(H)<3:
                    H.add(rng.choice(sorted(allq-H)))
                broad.append(H)
            signatures += broad
            if twins:
                signatures += [h.copy() for h in broad]
            if trial%4 == 1:
                m=t*(len(I)+1)-sum(bool(H&I) for H in signatures)
                if not 0<=m<=q*t-len(signatures):
                    continue
                signatures += [allq]*m+[allq-I]*(q*t-len(signatures)-m)
            else:
                signatures += [allq]*(q*t-len(signatures))
            fam=[{i for i in range(q) if m>>i&1} for m in range(1,(1<<q)-1)]
            slack={frozenset(J):sum(bool(a&J) for a in signatures)-t*len(J) for J in fam}
            if min(slack.values())<t:
                continue
            safe=None
            for switch in (False,True):
                E=base.copy()
                if switch:
                    E[len(F)]=(C[0][1],E[len(F)][1])
                need=True
                for J in fam:
                    a=sum((x in J)!=(y in J) for x,y in E)
                    b=sum(x not in J and y not in J and bool(S&J) for (x,y),S in zip(E,signatures))
                    assert a+2*b<=q
                    if a+2*b>2*slack[frozenset(J)]:
                        need=False
                if need and safe is None:
                    safe=E
                    if switch:
                        count["forced-switch"]+=1
            assert safe is not None
            assert partial_hub([t]*q,signatures,[[i] for i in range(len(signatures))],[(i,s) for s,e in enumerate(safe) for i in e])
            count["below-max" if below else ("twins" if twins else "fixed")]+=1
    assert all(count.values()),count
    print("Opposite-color quotient-chain lifts:",count)
opposite_quotient_chain_replay()

# Opposite-color cycle and the rank-three component triangle.
def quotient_cycles_and_rank_three():
    import itertools, random
    rng=random.Random(1514)
    counts={"cycle":0,"cycle-tight":0,"rank3":0,"rank3-tight":0}
    for mode in ("cycle","rank3"):
        for trial in range(192):
            t = 4+trial%2
            q=2*t+1
            whole=set(range(q))
            c=3 if mode=="rank3" else 3+int(q>=9 and trial%3==0)
            sizes=[3 if mode=="rank3" else 2]*c
            for h in range(q-sum(sizes)):
                sizes[rng.randrange(c)]+=1
            C=[]
            h=0
            for z in sizes:
                C.append(list(range(h,h+z)))
                h+=z
            F=[(x,y) for P in C for x,y in zip(P,P[1:])]
            B=[set(e) for e in F]
            I=set().union(*(set(P[(trial>>i&1)::2]) for i,P in enumerate(C)))
            if mode=="cycle":
                edges=[(C[i][1],C[(i+1)%c][0]) for i in range(c)]
                Q=[]
                for e in edges:
                    H=set(e)
                    if not H&I:
                        H.add(rng.choice(sorted(I)))
                    while len(H)<3:
                        H.add(rng.choice(sorted(whole-H)))
                    Q.append(H)
                option=[[(i,e)] for i,e in enumerate(edges)]
            else:
                Q=[]
                option=[]
                pairs=[(0,1),(1,2),(2,0)]
                code=trial%64
                for i,(x,y) in enumerate(pairs):
                    if code>>i&1:
                        x,y=y,x
                    doubled=[C[x][0],C[x][1+(not(code>>(i+3)&1))]]
                    z=rng.choice(C[y])
                    Q.append(set(doubled+[z]))
                    option.append([(i,(a,z)) for a in doubled])
            B+=Q
            if trial%3==0:
                more=t*(len(I)+1)-sum(bool(x&I) for x in B)
                if not 0<=more<=q*t-len(B):
                    continue
                B+=[whole]*more+[whole-I]*(q*t-len(B)-more)
            else:
                B+=[whole]*(q*t-len(B))
            fam=[{i for i in range(q) if m>>i&1} for m in range(1,(1<<q)-1)]
            slack={frozenset(J):sum(bool(H&J) for H in B)-t*len(J) for J in fam}
            if min(slack.values())<t:
                continue
            tight=[J for J in fam if slack[frozenset(J)]==t]
            fs={frozenset(J):sum((a in J)!=(b in J) for a,b in F) for J in tight}
            def deb(e,H,J):
                a,b=e
                return int((a in J)!=(b in J))+2*int(a not in J and b not in J and bool(H&J))
            if mode=="cycle":
                danger=[J for J in tight if fs[frozenset(J)]+sum(deb(e,Q[i],J) for i,e in enumerate(edges))==q]
                assert all(fs[frozenset(J)]+sum(deb(e,Q[i],J) for i,e in enumerate(edges))<=q for J in tight)
                zero={i for J in danger for i,e in enumerate(edges) if deb(e,Q[i],J)==0}
                assert all((i+1)%c not in zero for i in zero)
                cut=next(i for i in range(c) if i not in zero)
                kept=[(i,e) for i,e in enumerate(edges) if i!=cut]
                if danger:
                    counts["cycle-tight"]+=1
            else:
                kept=None
                for a,b in itertools.combinations(option,2):
                    for a1,b1 in itertools.product(a,b):
                        pairs=[a1,b1]
                        if all(fs[frozenset(J)]+sum(deb(e,Q[i],J) for i,e in pairs)<=2*t for J in tight):
                            kept=pairs
                            break
                    if kept is not None:
                        break
                assert kept is not None
                if tight:
                    counts["rank3-tight"]+=1
            reserve=[(i,s) for s,e in enumerate(F) for i in e]+[(i,len(F)+s) for s,e in kept for i in e]
            assert partial_hub([t]*q,B,[[i] for i in range(len(B))],reserve)
            counts[mode]+=1
    assert all(counts.values()),counts
    print("Opposite-color cycles and rank-three connector triangle lifts:",counts)
quotient_cycles_and_rank_three()
# Tight complementary packing and reserve-minimal trimming replays.
def verify_packed_routing_and_minimality():
    import random
    rng=random.Random(1550)
    count={"packed":0,"max-deviation":0,"trim":0,"minimal":0}
    def every(q,p,B):
        return [sum(bool(S&J) for S in B)-sum(p[i] for i in J)
                for J in ({i for i in range(q) if m>>i&1} for m in range(1,(1<<q)-1))]
    for a in range(2,8):
        for t in range(1,5):
            for trial in range(4):
                trees=[];ports=[]
                for i in range(t):
                    T=rng.sample(list(range(a)),a)
                    trees.append(list(zip(T,T[1:])))
                    ports.extend([T[0],T[-1]])
                H=[e for T in trees for e in T]
                E0=H+[(v,a) for v in ports]
                B=[set(e) for e in E0]
                assert min(every(a+1,[t]*(a+1),B))>=t
                h=t-1 if trial%2 else rng.randrange(t)
                order=rng.sample(range(2*t),2*t)
                take=set(order[:h]);give=set(order[h:2*h])
                delta=[0]*a
                for s,v in enumerate(ports):delta[v]+=int(s in take)-int(s in give)
                N=a+2;S,T=a,a+1
                C=[[0]*N for _ in range(N)]
                for u,v in H[a-1:]:C[u][v]+=1;C[v][u]+=1
                for i,z in enumerate(delta):C[S][i]=max(0,z);C[i][T]=max(0,-z)
                base=[r.copy() for r in C]
                flow=0
                while True:
                    pred=[-1]*N;pred[S]=S;Q=[S]
                    for i in Q:
                        for j in range(N):
                            if C[i][j]>0 and pred[j]<0:pred[j]=i;Q.append(j)
                    if pred[T]<0:break
                    i=T
                    while i!=S:
                        j=pred[i];C[j][i]-=1;C[i][j]+=1;i=j
                    flow+=1
                assert flow==sum(max(0,z) for z in delta)
                E=H[:a-1]
                for u,v in H[a-1:]:
                    if base[u][v]>C[u][v]:
                        E.append((v,v));C[u][v]+=1;C[v][u]-=1
                    elif base[v][u]>C[v][u]:
                        E.append((u,u));C[v][u]+=1;C[u][v]-=1
                    else:E.append((u,v))
                E += [(v,v) if s in take else (a,a) if s in give else (v,a) for s,v in enumerate(ports)]
                ds=[0]*(a+1)
                for (u,v),P in zip(E,B):assert {u,v}<=P;ds[u]+=1;ds[v]+=1
                assert ds==[2*t]*(a+1)
                assert len(give)==len(take) and 2*t-2*len(give)>=2
                assert E[:a-1]==trees[0]
                count["packed"]+=1
                count["max-deviation"]+=int(h==t-1 and h>0)
            x=a
            p=[t]*(a+1)
            broad=[P|{x} if x not in P else P.copy() for P in B]
            for i in range(a):
                for _ in range(i%3):broad.append({i,x});p[i]+=1
            tr=[P-{x} if len(P-{x})>=2 else P.copy() for P in broad]
            assert min(every(a+1,p,broad))>=t and min(every(a+1,p,tr))>=t
            assert all(len(P)==2 for P in tr)
            for i in range(a):
                while p[i]>t:tr.remove({i,x});p[i]-=1
            assert min(every(a+1,p,tr))>=t
            count["trim"]+=1
    for t in range(1,4):
        q=6;P=[t+1]*q;B=[set(range(q)) for _ in range(sum(P))]
        masks=[{i for i in range(q) if m>>i&1} for m in range(1,(1<<q)-1)]
        while True:
            Z=[I for I,v in zip(masks,every(q,P,B)) if v==t]
            eligible=[(i,s) for s,A in enumerate(B) for i in A if P[i]>t and not any(i not in I and A&I for I in Z)]
            if not eligible:break
            i,s=rng.choice(eligible);B.pop(s);P[i]-=1
        assert P==[t]*q
        while True:
            Z=[I for I,v in zip(masks,every(q,P,B)) if v==t]
            eligible=[(i,s) for s,A in enumerate(B) if len(A)>2 for i in A
                      if not any(A&I=={i} for I in Z)]
            if not eligible:break
            i,s=rng.choice(eligible);B[s].remove(i)
        assert min(every(q,P,B))>=t
        Z=[I for I,v in zip(masks,every(q,P,B)) if v==t]
        for U in B:
            if len(U)>2:
                W=[next(I for I in Z if U&I=={i}) for i in U]
                assert all(not I&J for i,I in enumerate(W) for J in W[:i])
        count["minimal"]+=1
    assert all(count.values()),count
    print("Packed refinements and reserve-preserving reductions:",count)
verify_packed_routing_and_minimality()

# Pair-drift quota family and exact series-parallel fixed-lift DP.
def verify_pair_drift_and_series():
    import itertools,random
    rng=random.Random(1602)
    thresholds=blocked=0
    for t in range(2,9):
        for m in range(2,2*t-1):
            leaves=list(range(2,m+2)); r=m+2
            p=[t,m*t]+[t]*(m+1)
            for X,Z,k in itertools.product((0,1),(0,1),range(m+2)):
                if not(0<X+Z+k<m+3):continue
                visible=(2*k if X+Z==0 else m+1+k if X+Z==1 else 2*(m+1))*t
                assert visible-(X+m*Z+k)*t>=t
            for cx in range(1,2*t):
                splx=1 if cx%2 else 2
                splz=2-splx
                dx,dz=(cx-splx)//2,(2*t-cx-splz)//2
                assert min(dx,dz)>=0 and max(dx+splx,dz+splz)<=t
                supply=(m-2)*t+cx
                allowed=supply<=m*(t-1)
                assert allowed==(cx<=2*t-m)
                if not allowed:
                    blocked+=1
                    continue
                E=[]
                rem=supply
                for v in leaves:
                    g=min(rem,t-1);rem-=g
                    E += [(v,v)]*g+[(0,v)]*(t-g)+[(1,1)]*g+[(v,1)]*(t-g)
                assert rem==0
                E += [(0,0)]*dx+[(0,r)]*splx+[(r,r)]*(t-dx-splx)
                E += [(1,1)]*dz+[(1,r)]*splz+[(r,r)]*(t-dz-splz)
                degrees=[0]*(m+3)
                for x,y in E:degrees[x]+=1;degrees[y]+=1
                assert degrees==[2*v for v in p]
                assert all((0,v) in E and (v,1) in E for v in leaves)
                assert any(r in (x,y) and x!=y for x,y in E)
                thresholds+=1

    def develop(k,x,y):
        if k==1:return ('E',x,y)
        n=rng.randrange(1,k)
        if rng.randrange(2):
            z=next(fresh)
            return ('S',develop(n,x,z),develop(k-n,z,y),z)
        return ('P',develop(n,x,y),develop(k-n,x,y))

    def edges(T):
        if T[0]=='E':return [T[1:]]
        return edges(T[1])+edges(T[2])

    def table(T,b):
        if T[0]=='E':return {(0,True),(1,False),(-1,False)},0
        A,B1=table(T[1],b);B,B2=table(T[2],b)
        R=set()
        if T[0]=='P':
            for f,x in A:
                for g,y in B:R.add((f+g,x or y))
            return R,B1+B2
        v=T[3]
        for f,x in A:
            g=f+B1+b[v]
            for y in (False,True):
                if (x or y) and (g,y) in B:R.add((f,x and y))
        return R,B1+B2+b[v]

    instances=states=0
    for trial in range(65):
        fresh=itertools.count(2)
        T=develop(rng.randrange(2,9),0,1)
        E=edges(T);n=1+max(i for e in E for i in e)
        given=[rng.randrange(-1,2) for e in E]
        b=[0]*n
        for (u,v),f in zip(E,given):b[u]+=f;b[v]-=f
        expected=set()
        for F in itertools.product((-1,0,1),repeat=len(E)):
            d=[0]*n
            G=[set() for _ in d]
            for (u,v),f in zip(E,F):
                d[u]+=f;d[v]-=f
                if not f:G[u].add(v);G[v].add(u)
            if d[2:]!=b[2:]:continue
            def reach(i):
                seen={i};todo=[i]
                for u in todo:
                    for v in G[u]-seen:seen.add(v);todo.append(v)
                return seen
            left=reach(0);right=reach(1)
            if len(left|right)==n:expected.add((d[0],1 in left))
        actual,s=table(T,b)
        assert actual==expected and s==sum(b[2:])
        feasible={f for f,_ in actual}; joined={f for f,j in actual if j}
        assert not feasible or len(feasible)==max(feasible)-min(feasible)+1
        assert not joined or (len(joined)==max(joined)-min(joined)+1 and min(joined)<=min(feasible)+1 and max(joined)>=max(feasible)-1)
        states+=len(actual);instances+=1
    assert thresholds and blocked and states
    print("Drift-quota lifts/failures and series-parallel exact comparisons:",thresholds,blocked,instances,states)
verify_pair_drift_and_series()
# Heterogeneous exchange layers and physical-slot-conflict hypertrees.
def verify_exchange_constructions():
    import random,itertools
    from collections import defaultdict,Counter
    rng=random.Random(1614)
    counts={"layers":0,"two-swap-merge":0,"directed-cycle-merge":0,"trees":0,"hypertrees":0,"conflicts":0}
    def identity(n):
        R=list(range(n))
        def root(i):
            while R[i]!=i:
                R[i]=R[R[i]]
                i=R[i]
            return i
        def link(i,j):
            R[root(i)]=root(j)
        return root,link
    def replay(home,B,rot,which,link):
        assign=[home.copy(),home.copy()]
        for I,k in which:
            for s,j in rot[I]:
                assert assign[k][s]==home[s]
                assert j in B[s] and j!=home[s]
                assign[k][s]=j
        assert all(Counter(A)==Counter(home) for A in assign)
        for x,y in zip(*assign):link(x,y)
    for q in range(2,14):
        for trial in range(9):
            g=q//2
            root,link=identity(q)
            p_hist=[]
            for h in range(g):
                home=[]; B=[]; rot=[]
                def build(C):
                    D=[]
                    for x,y in zip(C,C[1:]+C[:1]):
                        D.append((len(home),y));home.append(x);B.append({x,y})
                    rot.append(D)
                cycle_mode=q>2 and (h+trial)%4==0
                if cycle_mode:
                    # Merge only three new components in this particular mode is not needed:
                    # take one full cycle through all labels, and validate the earlier group joins.
                    C=rng.sample(list(range(q)),q);build(C)
                else:
                    for j in range(1,q):build([j,rng.randrange(j)])
                for _ in range(h+trial):
                    x=rng.randrange(q);home.append(x);B.append({x})
                p_hist.append(Counter(home))
                before=len({root(i) for i in range(q)})
                candidates=[(k,{root(home[s]) for s,_ in T}) for k,T in enumerate(rot)]
                candidates=[(k,I) for k,I in candidates if len(I)>=2]
                if before==1:chosen=[]
                elif cycle_mode:
                    chosen=[(0,1)]; counts["directed-cycle-merge"]+=1
                elif before==2:
                    chosen=[(candidates[0][0],1)]
                else:
                    U,V=next((u,v) for u,v in itertools.combinations(candidates,2) if u[1]&v[1] and len(u[1]|v[1])==3)
                    chosen=[(U[0],0),(V[0],1)]
                    counts["two-swap-merge"]+=1
                replay(home,B,rot,chosen,link)
                assert len({root(i) for i in range(q)})<=max(1,before-2)
            assert len({root(i) for i in range(q)})==1
            counts["layers"]+=1
    for trial in range(150):
        q=1
        cycles=[]
        tree=trial%2==0
        for j in range(2+trial%14):
            x=rng.randrange(q)
            add=1 if tree else rng.randrange(1,5)
            cycles.append([x]+list(range(q,q+add)));q+=add
        owners=defaultdict(list)
        for j,C in enumerate(cycles):
            for u,v in zip(C,C[1:]+C[:1]):owners[u].append((j,v))
        B=[]; home=[]; rot=[[] for _ in cycles];conf=[set() for _ in cycles]
        for u,A in owners.items():
            rng.shuffle(A)
            for k in range(0,len(A),2):
                block=A[k:k+2]
                s=len(B);home.append(u);B.append({u}|{v for _,v in block})
                for j,v in block:rot[j].append((s,v))
                if len(block)==2:
                    p,q1=sorted(j for j,_ in block)
                    conf[p].add(q1);conf[q1].add(p);counts["conflicts"]+=1
        color={}
        for j in range(len(cycles)):
            if j in color:continue
            color[j]=0;Q=[(j,-1)]
            for u,prev in Q:
                for v in conf[u]-{prev}:
                    assert v not in color
                    color[v]=1-color[u];Q.append((v,u))
        root,link=identity(q)
        replay(home,B,rot,sorted(color.items()),link)
        assert len({root(i) for i in range(q)})==1
        counts["trees" if tree else "hypertrees"]+=1
    assert all(counts.values()),counts
    print("Exchange rotations on heterogeneous layers, swap trees and cycle hypertrees:",counts)
verify_exchange_constructions()

# Non-disconnecting departure tests in even cactus and packed supports.
def verify_component_departures():
    import random,itertools
    rng=random.Random(1626)
    count={"cactus":0,"two-trees":0,"triples":0,"merge":0,"entries":0}
    def connected(E,n,gone=()):
        seen={0};Q=[0]
        for i in Q:
            for s,(x,y) in enumerate(E):
                if s in gone:continue
                j=y if x==i else x if y==i else -1
                if j>=0 and j not in seen:seen.add(j);Q.append(j)
        return len(seen)==n
    def usable(E,n,s,entry):
        target=set(E[s])
        def dfs(i,path,gone):
            if i in target and connected(E,n,gone):return True
            for h,(x,y) in enumerate(E):
                if h in gone:continue
                j=y if x==i else x if y==i else -1
                if j>=0 and j not in path and dfs(j,path|{j},gone|{h}):return True
            return False
        count["entries"]+=1
        return dfs(entry,{entry},{s})
    for trial in range(40):
        n=1;E=[];kinds=[]
        for k in range(1+trial%4):
            length=rng.randrange(2,4 if trial%2 else 6)
            V=[rng.randrange(n)]+list(range(n,n+length-1))
            n+=length-1
            E+=list(zip(V,V[1:]+V[:1]))
            kinds += [length]*length
        for _ in range(2):
            v=rng.randrange(n);E.append((v,v));kinds.append(0)
        for s,k in enumerate(kinds):
            actual=all([usable(E,n,s,i) for i in range(n)])
            assert actual==(max(kinds)<4 and k<3), (kinds,s)
        count["cactus"]+=1
    for n in range(2,9):
        for trial in range(6):
            E=[]
            for k in range(2):
                P=rng.sample(list(range(n)),n)
                E+=list(zip(P,P[1:]+P[:1]))
            assert all(usable(E,n,s,i) for s in range(len(E)) for i in range(n))
            count["two-trees"]+=1
    for a,b,c in itertools.product(range(5),repeat=3):
        if (a+b)%2 or (a+c)%2 or (b+c)%2:continue
        E=[(0,1)]*a+[(0,2)]*b+[(1,2)]*c+[(0,0),(1,1),(2,2)]
        if not connected(E,3):continue
        for s,(x,y) in enumerate(E):
            assert all([usable(E,3,s,i) for i in range(3)]) != ((a==b==c==1) and x!=y)
        count["triples"]+=1
    for k in range(2,11):
        # Every old component has a triangle plus a loop at its departure;
        # focal targets enter the opposite label of the next component.
        oldA=[];oldB=[];S=[];rot={}
        for j in range(k):
            a,b,c=3*j,3*j+1,3*j+2
            for x,y in ((b,a),(a,c),(c,b),(a,a)):
                oldA.append(x);oldB.append(y);S.append({x,y})
            v=3*((j+1)%k)+1
            rot[4*j]=a;rot[4*j+3]=v;S[4*j+3].add(v)
        newA=[rot.get(s,x) for s,x in enumerate(oldA)]
        assert sorted(newA)==sorted(oldA)==sorted(oldB)
        assert all({x,y}<=P for x,y,P in zip(newA,oldB,S))
        assert connected(list(zip(newA,oldB)),3*k)
        count["merge"]+=1
    print("Adaptive Euler departures and completed quotient cycles:",count)
verify_component_departures()
# Two rank-three ports, no third connector needed.
def verify_rank_three_paths():
    import itertools,random
    rng=random.Random(1526)
    counts={"even-even":0,"mixed":0,"odd-odd":0,"tight":0}
    t=4
    q=2*t+1
    whole=set(range(q))
    C=[list(range(i,i+3)) for i in (0,3,6)]
    F=[(a,b) for P in C for a,b in zip(P,P[1:])]
    types=("even-even","mixed","odd-odd")
    for oa,ob,pa,pb,trial in itertools.product(range(2),range(2),range(2),range(2),range(12)):
        Q=[]
        path=[]
        for (x,y),ori,par in zip(((0,1),(1,2)),(oa,ob),(pa,pb)):
            if ori:x,y=y,x
            a=C[x][0]
            z=C[x][1 if par else 2]
            b=rng.choice(C[y])
            Q.append({a,z,b})
            path.append([(a,b),(z,b)])
        B=[set(e) for e in F]+Q
        I=set().union(*(set(P[rng.randrange(2)::2]) for P in C))
        if trial%2:
            k=t*(len(I)+1)-sum(bool(S&I) for S in B)
            if not 0<=k<=q*t-len(B):continue
            B += [whole]*k+[whole-I]*(q*t-len(B)-k)
        else:
            B += [whole]*(q*t-len(B))
        if any(len(S)==2 for S in B[len(F)+2:]):
            continue
        fam=[{i for i in range(q) if m>>i&1} for m in range(1,(1<<q)-1)]
        slack=[sum(bool(S&J) for S in B)-t*len(J) for J in fam]
        if min(slack)<t:continue
        E=None
        for x,y in itertools.product(*path):
            e=F+[x,y]
            if all(sum(int((a in J)!=(b in J))+2*int(a not in J and b not in J and bool(S&J)) for (a,b),S in zip(e,B))<=2*s for J,s in zip(fam,slack)):
                E=e;break
        assert E is not None,(oa,ob,pa,pb)
        assert partial_hub([t]*q,B,[[i] for i in range(len(B))],[(i,s) for s,e in enumerate(E) for i in e])
        counts[types[pa+pb]]+=1
        counts["tight"]+=int(t in slack)
    assert all(counts.values()),counts
    print("Rank-three paths without a third connector:",counts)
verify_rank_three_paths()

# Tight contraction with exterior endpoint identities preserved.
def verify_tight_contraction():
    import itertools,random
    rng=random.Random(2351)
    counts={"lift":0,"multiple-roots":0,"rewire":0}
    def replay(p,B,fixed,forced=None):
        a=len(p);A=set(range(a))
        roots={i for i in fixed if i is not None}
        n=a+len(roots)
        assert roots==set(range(a,n))
        cap=[2 if r is None else 1 for r in fixed]
        opts=[list(itertools.combinations(S,2)) if root is None else [(x,root) for x in S] for S,root in zip(B,fixed)]
        w=lambda I:sum(c for c,S in zip(cap,B) if I&S)
        g=max(1,a-2)
        assert sum(cap)==2*sum(p)
        assert all(w({i for i in A if mask>>i&1})>=2*sum(p[i]+0 for i in A if mask>>i&1)+2*g for mask in range(1,(1<<a)-1))
        def grow(V,used,T):
            if len(V)==n:return T
            for s,O in enumerate(opts):
                if s in used:continue
                for x,y in O:
                    if (x in V)!=(y in V):
                        ans=grow(V|{x,y},used|{s},T+[(x,y,s)])
                        if ans is not None:return ans
            return None
        T=forced if forced is not None else grow({0},set(),[])
        assert T is not None
        R={r for r in roots if sum(r in e[:2] for e in T)==1}
        T=[e for e in T if not (set(e[:2])&R)]
        total=sum(cap[s] for _,_,s in T)
        assert total<=2*(a-1)
        risk=[i for i in A if w({i})==2*p[i]+2*g and all(i in B[s] for _,_,s in T) and sum(i in e[:2] for e in T)==1 and total>2*g+1]
        assert len(risk)<=1
        if risk:
            i=risk[0]
            for j,(x,y,s) in enumerate(T):
                if i in (x,y):continue
                V={i};todo=[i]
                for z in todo:
                    for h,(v,u,_) in enumerate(T):
                        if h==j:continue
                        if v==z and u not in V:V.add(u);todo.append(u)
                        if u==z and v not in V:V.add(v);todo.append(v)
                v,u=(x,y) if x in V else (y,x)
                if v not in A:continue
                assert i in B[s] and u not in V
                T[j]=(i,u,s)
                counts["rewire"]+=1
                break
            else:raise AssertionError("no fixed-root repair")
        used=set()
        d=[0]*a
        E=[[] for _ in B]
        for x,y,s in T:
            for i in (x,y):
                if i in A:
                    z=len(E[s]);E[s].append(i);used.add((s,z));d[i]+=1
        req=[i for i in A for _ in range(2*p[i]-d[i])]
        assert all(x>=0 for x in [2*p[i]-d[i] for i in A])
        near=[{(s,z) for s,S in enumerate(B) if i in S for z in range(cap[s]) if (s,z) not in used} for i in req]
        M=match_caps(range(len(req)),near)
        assert M is not None and len(M)==len(req)
        for (s,_),k in M.items():E[s].append(req[k])
        G=[set() for _ in range(n)]
        for s,J in enumerate(E):
            assert len(J)==cap[s] and set(J)<=B[s]
            if fixed[s] is not None:J.append(fixed[s])
            x,y=J;G[x].add(y);G[y].add(x)
        seen={0};todo=[0]
        for i in todo:
            for j in G[i]-seen:seen.add(j);todo.append(j)
        assert len(seen)==n
        counts["lift"]+=1
        counts["multiple-roots"]+=int(len(roots)>1)
    for a in range(2,6):
        for trial in range(12):
            t=max(a,3)
            N=a*t+t
            roots=1+trial%3
            fixed=[None]*(N-2*t)+[a+j for j in range(roots) for _ in range(2*(t-roots+1 if j==0 else 1))]
            B=[set(range(a)) for _ in range(N)]
            for s in range(N):
                if trial%2 and rng.random()<.45:B[s].remove(rng.randrange(a))
            g=max(1,a-2)
            if any(sum((2 if r is None else 1) for S,r in zip(B,fixed) if S&I)<2*t*len(I)+2*g for I in map(set,itertools.chain.from_iterable(itertools.combinations(range(a),k) for k in range(1,a)))):
                continue
            replay([t]*a,B,fixed)
    replay([2,2,2],[{0,1,2}]+[{1,2}]*3+[{0,1,2}]*4,[None]*4+[3,3,4,4],[(1,2,0),(0,3,4),(1,3,5),(2,4,6)])
    assert counts["rewire"] and counts["multiple-roots"]
    print("Tight contraction lifts:",counts)
verify_tight_contraction()

# Linear lower bound, paired root cuts, and tight-pair marks.
def verify_fixed_quotient_refinements():
    import random,itertools
    rng=random.Random(1538)
    def connected(E,q,d):
        G=[set() for _ in range(q)]
        deg=[0]*q
        for x,y in E:
            G[x].add(y);G[y].add(x)
            deg[x]+=1;deg[y]+=1
        reach={0};todo=[0]
        for i in todo:
            for j in G[i]-reach:reach.add(j);todo.append(j)
        return len(reach)==q and deg==d
    bad=paired=odd_loss=marks=repaired=0
    for g in range(1,6):
        a=2*g+2;r=a;q=a+1
        allq=set(range(q))
        for t in (g+1,g+2):
            rights=[];E=[]
            for i in range(1,a):
                for j in range(g):
                    rights.append({0,i,r})
                    E.append((0,i) if j==0 and i<a-1 else (i,r) if j==0 else (i,i))
            for i in range(a):
                for j in range(t-g):
                    rights.append({i,r});E.append((i,r) if i==0 and j==0 else (i,i))
            U=[(i,i+1) for i in range(1,a-1,2)]+[(a-1,r),(0,r)]+[(r,r)]*(t-2)
            rights += [allq]*len(U);E+=U
            assert len(rights)==q*t
            assert all({x,y}<=S for (x,y),S in zip(E,rights))
            assert connected(E,q,[2*t]*q)
            assert 2*(a-1)>4*g
            for mask in range(1,(1<<a)-1):
                I={i for i in range(a) if mask>>i&1}
                assert sum(bool(I&S) for S in rights)>=t*len(I)+t+g
            bad+=1
    for trial in range(80):
        a=4
        allq=set(range(a))
        P=[];Q=[]
        output=[]
        for i in range(a):
            j=(i+1)%a
            S={i,j}|{k for k in allq if rng.randrange(2)}
            T=S.copy() if trial%2 else {i,j}|{k for k in allq if rng.randrange(2)}
            P.append(S);Q.append(T)
            root=a+(i//2)
            output += [(i,root),(j,root)]
        for mask in range(1,(1<<a)-1):
            I={i for i in range(a) if mask>>i&1}
            available=sum(int(bool(S&I))+int(bool(T&I)) for S,T in zip(P,Q))
            virt=sum(bool(S&T&I) for S,T in zip(P,Q))
            loss=sum(int(bool(S&I))+int(bool(T&I))-2*int(bool(S&T&I)) for S,T in zip(P,Q))
            assert available==2*virt+loss
            if trial%2:assert loss==0
            odd_loss+=int(loss>0)
        assert connected(output,a+2,[2]*a+[4,4])
        paired+=1
    for t in range(1,4):
        for trial in range(46):
            B=[{0,1,2} for _ in range(3*t)]
            indexes=list(range(3*t));rng.shuffle(indexes)
            a0,a1=rng.randrange(t+1),rng.randrange(t+1)
            for s in indexes[:a0]:B[s].remove(0)
            for s in indexes[a0:a0+a1]:B[s].remove(1)
            crossing=set(rng.sample(indexes,2*rng.randrange(1,t+1)))
            # Build quotient with exactly t r visits: use chosen crossing slots plus arbitrary r loops.
            rloops=set(rng.sample(sorted(set(indexes)-crossing),t-len(crossing)//2))
            avail=[(s,B[s]-{2}) for s in range(3*t) for _ in range(1 if s in crossing else 0 if s in rloops else 2)]
            assert len(avail)==4*t
            gaps=[sum(i in S for _,S in avail)-2*t for i in (0,1)]
            def feasible(av, exterior=None):
                choices=[tuple(S) for _,S in av]
                outs=exterior if exterior is not None else [(s,2) for s in crossing]+[(s,2) for s in rloops for _ in range(2)]
                for L in itertools.product(*choices):
                    if L.count(0)!=2*t:continue
                    slots=[[] for _ in B]
                    for (s,_),j in zip(av,L):slots[s].append(j)
                    for s,j in outs:slots[s].append(j)
                    if all(len(e)==2 for e in slots) and connected([tuple(e) for e in slots],3,[2*t]*3):return True
                return False
            assert feasible(avail)==all(g>0 for g in gaps)
            if not all(g>0 for g in gaps):
                sources={s:(1 if s in crossing else 2 if s in rloops else 0) for s in range(3*t)}
                needed=[i for i in (0,1) if sum(i in S for S in B)==2*t]
                for i in needed:
                    Y=[s for s,S in enumerate(B) if i not in S]
                    if any(sources[s] for s in Y):continue
                    protected={s for j in needed if j!=i for s,S in enumerate(B) if j not in S and sources[s]==1 and sum(sources[k] for k,T in enumerate(B) if j not in T)==1}
                    src=next(s for s,v in sources.items() if v and s not in protected)
                    sources[src]-=1;sources[Y[0]]+=1
                assert all(any(sources[s] for s,S in enumerate(B) if i not in S) for i in needed)
                new_av=[(s,S-{2}) for s,S in enumerate(B) for _ in range(2-sources[s])]
                new_out=[(s,2) for s in sources for _ in range(sources[s])]
                assert feasible(new_av,new_out)
                repaired+=1
            marks+=1
    assert repaired and odd_loss
    print("Linear lift obstructions, rooted pairings, tight-pair mark lifts/repairs:",bad,paired,odd_loss,marks,repaired)
verify_fixed_quotient_refinements()

# Polynomial anchored-cut finder and overlap consequence.
def verify_contraction_finder():
    import random
    rng=random.Random(1626)
    cuts=recovered=overlap=0
    def cut(q,slots,p,i,j,k=None):
        n=q+len(slots)+2;S,T=n-2,n-1
        C=[[0]*n for _ in range(n)]
        X=sum(p)+len(slots)+1
        for x,d in enumerate(p):C[S][x]=d
        for s,A in enumerate(slots):
            C[q+s][T]=1
            for x in A:C[x][q+s]=X
        C[S][i]+=X;C[j][T]+=X
        if k is not None:C[k][T]+=X
        while 1:
            pred=[-1]*n;pred[S]=S;Q=[S]
            for x in Q:
                for y,cap in enumerate(C[x]):
                    if cap and pred[y]<0:pred[y]=x;Q.append(y)
            if pred[T]<0:return {x for x in Q if x<q}
            z=T;cap=X
            while z!=S:cap=min(cap,C[pred[z]][z]);z=pred[z]
            z=T
            while z!=S:
                x=pred[z];C[x][z]-=cap;C[z][x]+=cap;z=x
    for t in range(1,4):
        for k in range(2,5):
            q=2*k
            L=set(range(q));p=[t]*q
            for trial in range(6):
                A=[{2*i,2*i+1} for i in range(k)]
                B=[S for i in range(k) for S in (A[i],A[i]|A[(i+1)%k]) for _ in range(t)]
                if trial==5:B=[L]*len(B)
                elif trial:
                    B=[S|({rng.randrange(q)} if rng.random()<.35 else set()) for S in B]
                fam=[{i for i in L if m>>i&1} for m in range(1,(1<<q)-1)]
                s=lambda I:sum(bool(P&I) for P in B)-sum(p[i] for i in I)
                slack={frozenset(I):s(I) for I in fam}
                def good(I):
                    return len(I)>=2 and slack[frozenset(I)]==t and all(v>=t+max(1,len(I)-2) for J,v in slack.items() if J<I)
                found=set()
                for i in L:
                    for j in L-{i}:
                        I=cut(q,B,p,i,j)
                        valid=[J for J in slack if i in J and j not in J]
                        m=min(slack[J] for J in valid)
                        expected=set.intersection(*(set(J) for J in valid if slack[J]==m))
                        assert I==expected
                        if good(I):found.add(frozenset(I))
                        cuts+=1
                assert found=={I for I in slack if good(I)}
                for I in found:
                    for J in found-{I}:
                        if I&J:
                            assert I|J==L and q-len(I)+1<=t+2
                            overlap+=1
                recovered+=len(found)
    for a in range(2,7):
        t=max(3,a-1);q=a+2;L=set(range(q));p=[t]*q;A=set(range(a))
        for u in range(1,t):
            B=[L]*((a+1)*t+u)+[L-A]*(t-u)
            s=lambda I:sum(bool(P&I) for P in B)-sum(p[i] for i in I)
            m=s(cut(q,B,p,0,a));assert s(A)<m+t
            out={0}|{j for j in L-{0,a} if s(cut(q,B,p,0,a,j))>s(A)}
            assert out==A
            recovered+=1
    assert recovered and overlap
    print("Anchored mincuts, recovered contractions, and overlapping certificates:",cuts,recovered,overlap)
verify_contraction_finder()
