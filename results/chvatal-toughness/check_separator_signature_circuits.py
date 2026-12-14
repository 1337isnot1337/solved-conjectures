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
