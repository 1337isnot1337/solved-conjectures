from check_leaf import *
from collections import Counter
def supp():
    masks=sorted(range(1,16),key=lambda m:(-m.bit_count(),m))
    def ex(need,ch,start):
        if not any(need):
            yield ch;return
        for i in range(start,len(masks)):
            t=masks[i];r=[n-((t>>k)&1) for k,n in enumerate(need)]
            if min(r)>=0:yield from ex(r,ch+(t,),i)
    for S in ex([4]*4,(),0):
        V=[tuple(i+4 for i,t in enumerate(S) if t&(1<<col)) for col in COLORS]
        if all(set(p)&set(q) for p,q in combinations(V,2)):yield V

def al(H):
    D=degree(H)
    if max(D.values())>4 or any((e&f).bit_count()>=2 for e,f in combinations(H,2)):return False
    for p in D:
        for F in combinations([e^p for e in H if e&p],3):
            for U in product(*(bits(e) for e in F)):
                if sum(U) in H and sum(F)-sum(U) in H:return False
    return True

def f4():
  for sets in supp():
    for M in product(*(matchings(*s) for s in sets)):
        P={e for m in M for e in m}
        if len(P)!=8:continue
        D=Counter(x for e in P for x in e)
        opts=[]
        for tri in TRIPLES:
            opt=[]
            for x in tri:
                y,z=sorted(set(tri)-{x})
                p,q=M[x]
                if any(sorted(a+b)==sorted(p+q) for a in M[y] for b in M[z]):
                    opt=[0]; break
            if not opt:
                common=set.intersection(*(set(sets[j]) for j in tri))
                for h in common:
                    e=sum(1<<(sum(f)-h) for x in tri for f in M[x] if h in f)
                    opt.append(e)
            if not opt:break
            opts.append(opt)
        if len(opts)<4:continue
        E=tuple((1<<x)+(1<<a)+(1<<b) for x in COLORS for a,b in M[x])
        for C in product(*opts):
            H=E+tuple(set(C)-{0})
            if al(H):yield H
if __name__=='__main__':
 C=Counter();V={}
 for H in f4():
    t=(len(H),tuple(sorted(degree(H).values())))
    C[t]+=1; V[t]=H
 print(C)
 for t,H in V.items():
    print(t,['.'.join(str(x.bit_length()-1) for x in bits(e)) for e in H])

