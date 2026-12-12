from probe11 import *
def mincovers(E):
    for n in range(1,len(E)+1):
        T=[set(t) for t in combinations(de(E),n) if all(set(t)&e for e in E)]
        if T:return T
def inspect(E):
    T=mincovers(E); U=sorted(v for v,d in de(E).items() if d<=2)
    print(' '.join(''.join(map(str,sorted(e)))for e in sorted(map(sorted,E))),len(T))
    print('leaves',[x for x in U if de(E)[x]==1])
    def ic(v,w):
        return not any(v in t and w in t for t in T)
    for p,q in combinations(U,2):
        a=any({p,q}<=e for e in E)
        N=[y for y in U if y not in (p,q) and ic(p,y) and ic(q,y)]
        if N:print(p,q,"adj" if a else "ind","ic" if ic(p,q) else "comp",N)
if __name__=='__main__':
 for s in ['012 134 235 367 468 479 589','012 134 235 367 468 569 789','012 345 036 147 257']:
    H=[set(map(int,e)) for e in s.split()]
    inspect(H)
    if len(H)==7:
        for x in (1,2):inspect([e for e in H if x not in e])
