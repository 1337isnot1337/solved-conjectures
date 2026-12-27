# Finite test of Proposition 3.2 and Corollary 3.3: truncated index set, all pairs of elements of T.
import itertools, collections, sys
n=int(sys.argv[1])
phi={}
for mu in range(n+1):
    phi[mu]={}; prev=-1
    for k,xi in enumerate(range(mu)):            # separation by 2 enforced everywhere, so no exceptions
        low=[prev+1]+[phi[l][xi]+2 for l in range(mu) if xi<l]
        phi[mu][xi]=max(low); prev=phi[mu][xi]
top=2*max(v for m in phi.values() for v in m.values())+4
def red(w):
    o=[]
    for g,e in w:
        if o and o[-1]==(g,-e): o.pop()
        else: o.append((g,e))
    return tuple(o)
inv=lambda w: tuple((g,-e) for g,e in reversed(w))
def pi(xi,i):
    w=[(('p',xi),1)]
    for j in range(i): w.insert(0,((('a',xi) if j%2==0 else ('h',j//2)),1))
    return tuple(w)
T={}                                             # element -> name ; element=(eta or None, free word)
for xi in range(n):
    for i in range(top): T[(None,pi(xi,i))]=('pi',xi,i)
for eta in range(n+1):
    for xi in range(eta):
        k=phi[eta][xi]
        T[(eta,pi(xi,2*k))]=('y',xi,eta); T[(eta,pi(xi,2*k+2))]=('z',xi,eta)
def key(x,y):                                    # normal form of y x^{-1}
    (e,u),(m,v)=x,y; w=red(v+inv(u))
    if e is not None and e==m:                   # is w in A_eta?  apply a_xi -> h^{-1} a_xi, then only a_xi, xi<eta
        W=[]
        for (g,s) in w:
            if g[0]=='a' and g[1] in phi[e]:
                t=[(('h',phi[e][g[1]]),-1),(g,1)]; W+= t if s==1 else list(inv(t))
            else: W.append((g,s))
        W=red(W)
        if all(g[0]=='a' and g[1] in phi[e] for g,_ in W):
            return ('F',red(tuple((('s',phi[e][g[1]]),s) for g,s in W)))
    if e is None and m is None: return ('F',w)
    return ('B',m,w,e)
E=collections.defaultdict(set); els=list(T)
for x in els:
    for y in els:
        if x!=y: E[key(x,y)].add(x)
def structural(k):
    if k[0]=='F': return len(k[1])==1 and k[1][0][0][0] in 'ahs'
    return k[2]==() and (k[1] is None or k[3] is None)
S=[k for k in E if structural(k)]; N=[k for k in E if not structural(k)]
big=collections.Counter(len(E[k]) for k in N)
multi=[k for k in N if len(E[k])>2]
print('n',n,'|T|',len(els),'elements t',len(E),'structural',len(S),'sizes of other E_t',dict(big))
print('others with more than 2 points:',[(k[1],k[3],len(E[k])) if k[0]=='B' else k for k in multi][:10])
worst=max((len(E[a]&E[b]),a[:2],b[:2]) for a,b in itertools.combinations(S,2)); print('largest intersection of two structural E_t:',worst[0])
deg=collections.Counter()
for k in S:
    for x in E[k]: deg[x]+=1
print('structural partners per point:',dict(collections.Counter(deg.values())))
