from check_thirty_three import *
def backs():
    for T in TENS:
        for v in [2,4]:
            H=tuple(e for e in T if not e&v)
            W=boundary(H)
            print('K',[tuple(x.bit_length()-1 for x in bits(e)) for e in H],covers(H)[0])
            print('incompat',[(p.bit_length()-1,q.bit_length()-1) for p,q in combinations(W,2) if incompatible(H,p,q)])
            print('d2',[(v.bit_length()-1,d) for v,d in degree(H).items() if d<3])
def d12():
    A=Counter()
    for T in TENS:
        P=list(pairs(T,boundary(T)))
        for x in boundary(T):
            for p,q in combinations(P,2):
                if x&(p|q) or p&q:continue
                h,z=1<<10,1<<11
                K=T+(x|h|z,p|h,q|h)
                if not allowed(K) or covers(K)[0]!=5:continue
                D=degree(K)
                if sum(v==1 for v in D.values())<2:continue
                B=boundary(K)
                y=[(a,b,c) for b,c in combinations(B,2) for a in B if a not in (b,c) and incompatible(K,a,b) and incompatible(K,a,c)]
                C=[(p,t) for p,t in combinations(y,2) if all((3-D[a])==p.count(a)+t.count(a) for a in B)]
                A[(len(y),len(C))]+=1
    print('12',A)
if __name__=='__main__':backs();d12()
