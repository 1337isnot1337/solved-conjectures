import sys, itertools as it, numpy as np, scipy.sparse as sp
import clarabel as cb
from time import time
import pickle
tm=time()
def data():
    C=np.array([[int(j) for j in x.strip()] for x in open('cls4.txt')],dtype=np.int8)
    n=len(C)
    edges=[(i,i^a) for i in range(16) for a in (1,2,4,8) if i<a+i and not i&a]
    e=sum((C[:,i]!=C[:,j]).astype(int) for i,j in edges)
    perms=np.array([[x^sum(a for k,a in enumerate(p) if (j>>k)&1) for j in range(16)] for p in it.permutations([1,2,4,8]) for x in range(16)])
    cells={}
    top={}
    for sig in it.permutations(range(3)):
        V=np.array(sig,dtype=np.int8)[C[:,perms]]
        def sq(l):
            a,b,c,d=map(lambda i: V[:,:,i],l)
            return (a*3+b)*9+c*3+d
        def pair(l):
            a,b,d=map(lambda i:V[:,:,i],l)
            return np.minimum(a,b)*9+np.maximum(a,b)*3+d
        def save(root,sel,a,b):
            inn=(a*1).astype(int)*81+b
            z,j=np.nonzero(sel)
            co=sp.coo_matrix((np.ones(len(z),dtype=np.int32),(inn[z,j],z)),shape=(81**2,n)).tocsr()
            cells[root]=co+cells.get(root,0)
        save('-', V[:,:,0]==0,pair((1,2,3)),pair((4,8,12)))
        R=sq((0,1,2,3))
        a=sq((4,5,6,7))
        b=sq((8,9,10,11))
        for f in ('0000','0001','0011','0012'):
            save(f,R==int(f,3),a,b)
    M={}
    scales=[]
    for k,co in cells.items():
        keys=np.unique(co.nonzero()[0]//81)
        m=len(keys)
        mat=co[(keys[:,None]*81+keys[None,:]).reshape(-1)].toarray().astype(float).reshape(m,m,n)
        assert np.all(mat==mat.transpose(1,0,2))
        scales.append(int(max(mat.sum(axis=(0,1)))))
        M[k]=(mat/max(mat.sum(axis=(0,1))),keys)
        print(k,m,keys,flush=True)
    print(scales)
    pickle.dump((C,e,M),open("mat.p","wb"))
    return C,e,M
def solve(C,e,M):
    n=len(e)
    obj=16.-e.astype(float)
    A=[sp.csc_matrix(np.ones((1,n))),-sp.identity(n)]
    cones=[cb.ZeroConeT(1),cb.NonnegativeConeT(n)]
    for k,(mat,keys) in M.items():
        m=len(keys)
        j,i=np.tril_indices(m)
        a=mat[i,j,:]*np.where(i==j,1,np.sqrt(2))[:,None]
        A.append(-sp.csc_matrix(a))
        cones.append(cb.PSDTriangleConeT(m))
    A=sp.vstack(A,format='csc')
    b=np.zeros(A.shape[0]);b[0]=1.
    b[1:1+n]=-1e-9
    start=n+1
    for v,keys in M.values():
        for i in range(len(v)):
            start += i
            b[start] = -3e-8
            start += 1
    settings=cb.DefaultSettings()
    settings.verbose=True
    settings.max_threads=1
    settings.tol_feas=settings.tol_gap_abs=settings.tol_gap_rel=1e-10
    settings.max_iter=86
    solver=cb.DefaultSolver(sp.csc_matrix((n,n)),obj,A,b,cones,settings)
    result=solver.solve()
    print(result.status,result.obj_val,result.obj_val_dual,0.5-result.obj_val/32)
    x=np.array(result.x)
    for i in np.argsort(-x)[:18]:
        print(i,''.join(map(str,C[i])),e[i],round(x[i],7))
    np.savez("primal.npz",x=x,dual=np.array(result.z),slack=np.array(result.s))
    print("time",time()-tm)
if __name__=="__main__":
    if "load" in sys.argv: D=pickle.load(open("mat.p","rb"))
    else: D=data()
    if "prep" not in sys.argv: solve(*D)
