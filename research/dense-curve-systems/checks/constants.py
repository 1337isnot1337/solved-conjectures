# Light arithmetic checks used while writing the proof (constants of the tubes, tube entropy bound, connected base curve).
import math, random
gd=lambda r: 2*math.atan(math.tanh(r/2))
for l in (0.1,0.05,0.01,1e-3):
    w=math.asinh(1/math.sinh(l/2)); h2=2*gd(w-2)/l; h1=2*gd(w-1)/l
    print(f"l={l} w={w:.3f} h''={h2:.2f} h'/h''={h1/h2:.3f} outer circle {l*math.cosh(w):.3f}")
# upper bound used for H(n,t): geometric entropies with t=0 when n=0, against 2 log(1+sqrt(a)+om)
def G(m): return 0 if m<=0 else (1+m)*math.log(1+m)-m*math.log(m)
worst=0
rng=random.Random(1)
for _ in range(200000):
    a=10**rng.uniform(-4,8); h=10**rng.uniform(0,10); om=rng.choice([0,10**rng.uniform(-3,5)])
    u=2*math.sqrt(a/h); T=6*math.sqrt(a*h)+om+8*u
    p=min(1,u)
    val=G(u)+p*(G(T/p)+math.log(2))
    worst=max(worst,val-2*math.log(1+math.sqrt(a)+om))
print("largest excess over 2log(1+sqrt a+om):",worst)
# connected base curve: random cubic graph, every pants boundary crossed twice, choose half twists greedily
def comps(E,t):
    # half-edge h has two points (h,0),(h,1); in a pants with half-edges a,b,c arcs join (a,1)-(b,0),(b,1)-(c,0),(c,1)-(a,0)
    V={}
    for i,(x,y) in enumerate(E): V.setdefault(x,[]).append((i,0)); V.setdefault(y,[]).append((i,1))
    par={}
    def f(z):
        while par.setdefault(z,z)!=z: z=par[z]
        return z
    for hs in V.values():
        for j in range(3): par[f((hs[j],1))]=f((hs[(j+1)%3],0))
    for i in range(len(E)):
        for b in (0,1): par[f(((i,0),b))]=f(((i,1),(1-b+t[i])%2))
    return f,len({f(((i,s),b)) for i in range(len(E)) for s in (0,1) for b in (0,1)})
bad=0;tot=0
for g in range(2,14):
    for _ in range(60):
        while True:
            hs=[v for v in range(2*g-2) for _ in range(3)]; rng.shuffle(hs)
            E=[(hs[2*i],hs[2*i+1]) for i in range(3*g-3)]
            seen={0};st=[0]
            while st:
                v=st.pop()
                for x,y in E:
                    for p_,q_ in ((x,y),(y,x)):
                        if p_==v and q_ not in seen: seen.add(q_);st.append(q_)
            if len(seen)==2*g-2: break
        t=[rng.randrange(2) for _ in E]
        while True:
            f,c=comps(E,t)
            if c==1: break
            i=next((i for i in range(len(E)) if f(((i,0),0))!=f(((i,0),1))),None)
            if i is None: bad+=1;break
            t[i]^=1
            assert comps(E,t)[1]==c-1
        tot+=1
print("connected base curve found in",tot-bad,"of",tot)
