"""Exact integer checks of determinants on H_1 of finite-index subgroups of free groups.
A word is a tuple of nonzero ints, +-i = generator i or its inverse. An endomorphism is a list of words."""
def bareiss(M):
    M=[r[:] for r in M]; n=len(M); sg=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]: M[k],M[i]=M[i],M[k]; sg=-sg; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return sg*M[-1][-1]
def red(w):
    o=[]
    for a in w:
        if o and o[-1]==-a: o.pop()
        else: o.append(a)
    return tuple(o)
inv=lambda w: tuple(-a for a in reversed(w))
def pw(w,n): return red((w if n>=0 else inv(w))*abs(n))
def app(phi,w):
    o=[]
    for a in w: o+= phi[a-1] if a>0 else inv(phi[-a-1])
    return red(o)
class Sub:
    """kernel of F_d -> prod Z/n (given by images of generators), with a Schreier basis"""
    def __init__(s,d,imgs,n):
        s.d,s.im,s.n=d,imgs,n; z=tuple([0]*len(imgs[0])); s.rep={z:()}; q=[z]
        for g in q:
            for i in range(1,d+1):
                h=s.mv(g,i)
                if h not in s.rep: s.rep[h]=s.rep[g]+(i,); q.append(h)
        s.gen={}; s.basis=[]
        for g in s.rep:
            for i in range(1,d+1):
                w=red(s.rep[g]+(i,)+inv(s.rep[s.mv(g,i)]))
                if w: s.gen[(g,i)]=len(s.basis); s.basis.append(w)
    def mv(s,g,i):
        e=1 if i>0 else -1
        return tuple((a+e*b)%s.n for a,b in zip(g,s.im[abs(i)-1]))
    def vec(s,w):
        v=[0]*len(s.basis); g=tuple([0]*len(s.im[0]))
        for a in w:
            if a>0:
                k=s.gen.get((g,a));
                if k is not None: v[k]+=1
                g=s.mv(g,a)
            else:
                g=s.mv(g,a); k=s.gen.get((g,-a))
                if k is not None: v[k]-=1
        assert not any(g); return v
    def det(s,phi):
        rows=[s.vec(app(phi,w)) for w in s.basis]
        return bareiss(rows)
def frat(d,p): return Sub(d,[tuple(int(i==j) for j in range(d)) for i in range(d)],p)
def one(d,p,i=0): return Sub(d,[(int(i==j),) for j in range(d)],p)
if __name__=='__main__':
    print('Question 7: alpha(x1)=x1(x2 x1^-1 x2^-1 x1)^p, determinant on H_1(Phi(F))')
    for p,d in ((2,2),(2,3),(3,2),(2,4)):
        a=[red((1,)+pw((2,-1,-2,1),p))]+[(i,) for i in range(2,d+1)]
        S=frat(d,p); D=S.det(a); e=((1+p)**p-p**p)**(p**(d-1))
        print(' p',p,'d',d,'rank',len(S.basis),'det',D,'expected',e,D==e)
        if D!=e: raise SystemExit(f'FAILED: p={p} d={d} determinant {D}, expected {e}')
    print('transfer: x_i -> x_i^a on U of rank m, V=ker(x1) of index p; det_V mod p vs a and a*(a/p)^(m-1)')
    for p in (3,5,7):
        for m in (2,3,4):
            if p**1*(m-1)+1>22: continue
            S=one(m,p)
            for a in range(2,p):
                leg=1 if pow(a,(p-1)//2,p)==1 else -1
                f1=[pw((1,),a)]+[(i,) for i in range(2,m+1)]; f2=[(1,),pw((2,),a)]+[(i,) for i in range(3,m+1)]
                r1,r2=S.det(f1)%p,S.det(f2)%p
                if r1!=a*leg**(m-1)%p or r2!=a: raise SystemExit(f'FAILED: p={p} m={m} a={a} residues {r1}, {r2}')
    print(' all as predicted')
