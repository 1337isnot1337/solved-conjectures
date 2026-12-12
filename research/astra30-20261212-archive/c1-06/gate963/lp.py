import numpy as np
from scipy.optimize import linprog
# upper good pivot via discrete macros alpha(x) and beta weight w. For n cells length 1/n, choose piecewise constants at j/n, variables y greater 0 for worst max. Use tangent t-1+2^(-s)2^d.
# choose s fixed basic 1, shift costs alpha->Y=alpha+s-1, W=2^-s 2^-alpha. bound D<=Y+W*2^d, W>=max_k(k-Y)2^-k, k>=1. Y>=0.
# min gamma s.t sum_n weights Y_n(x)<=gamma+q*x; minimize gamma+2*(sum W at j/n except last bad term).
def solve(q,cap=20,H=10):
    idx={};L=[];R=[]
    def pos(t):
        if t not in idx:idx[t]=len(idx)
        return idx[t]
    def add(eq,b):
        L.append({pos(t):w for t,w in eq.items()});R.append(b)
    C={'c':1}
    grid={0.,1.}
    for n in range(2,cap+1):
        for j in range(n):
            grid.add(j/n)
            C[n,j,1]=(0 if j==n-1 else 2)/(n*(n-1))
            if j>0:add({(n,j-1,0):1,(n,j,0):-1},0)
            for k in range(1,H):add({(n,j,0):-1,(n,j,1):-2**k},-k)
        # require W(n)>? bound -W n choose minimal by adding W(n) only if min upper consistent; constrain <=W(n-1), lower if used
    for x in grid:
        add({'c':-1,**{(n,min(n-1,int(x*n+1e-8)),0):1/(n*(n-1)) for n in range(2,cap+1)}},q*x)
    from scipy.sparse import lil_matrix
    A=lil_matrix((len(L),len(idx)))
    for r,z in enumerate(L):
        for c,w in z.items():A[r,c]=w
    h=linprog([C.get(t,0) for t in idx],A_ub=A.tocsr(),b_ub=R,bounds=(0,None),options={'threads':1})
    print(q,h.fun, h.fun+(np.log2(cap)+3)/cap,h.x[idx['c']])
    for n in range(2,min(cap,14)+1):
        print(n,*[round(h.x[idx[n,j,0]],2) for j in range(n)])
for q in [1,2]:solve(q,32,16)
