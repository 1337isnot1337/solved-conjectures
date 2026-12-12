from tri import *
import clarabel as cb
import scipy.sparse as sp
def run(rule):
 d=np.load(rule+'.npz')
 m,b=d['M'],d['b']
 t=(b!=0).sum()
 a=np.zeros((3,3),dtype=int)
 for x,y in rules[rule]:a[x,y]=1
 E=np.array([a[L[:,i],L[:,j]] for i,j in pairs]).T
 ok=np.max([E[:,f].sum(1) for f in links],axis=0)<=3
 U=L[ok]
 n=len(U)
 idx={}
 for j,q in enumerate(U):
    keys=[]
    for x,y in pairs:
        z=[k for k in [1,2,4] if k!= x^y]
        r=q[x]*3+q[y]
        h=sorted(q[y^k]*3+q[x^k] for k in z)
        keys.append((r,*h))
    idx[j]=tuple(sorted(keys))
 use=np.array(list({v:k for k,v in idx.items()}.values()))
 J=m[use,:].copy(); J[:,:60]=0; m=m[:len(U)]
 n=len(use)
 print(rule,n,flush=True)
 G=np.zeros((9,9,9,n))
 for j,x in enumerate(use):
    for r,v,w in idx[x]:
        G[r,v,w,j]+=1
        G[r,w,v,j]+=1
 A=[sp.csc_matrix(np.r_[J,m[len(U):,:]])]
 cones=[cb.NonnegativeConeT(n+len(m)-len(U))]
 # dual variable cost +, Jx -D <= b
 blocks=[]
 for h in G:
    ids=np.flatnonzero(h.sum((1,2)))
    i,j=np.tril_indices(len(ids))
    ary=(h[ids[i],ids[j]]*np.where(i==j,1,np.sqrt(2))[:,None]).T
    blocks.append(ary)
    cones.append(cb.PSDTriangleConeT(len(ids)))
 H=sp.csc_matrix(np.hstack(blocks))
 X=sp.bmat([[A[0],sp.vstack((H,sp.csc_matrix((len(m)-len(U),H.shape[1]))))],[None,-sp.eye(H.shape[1])]],format='csc')
 B=np.r_[b[use],np.zeros(X.shape[0]-n)]
 c=np.zeros(X.shape[1]);c[60]=1
 settings=cb.DefaultSettings();settings.max_threads=1;settings.verbose=False
 res=cb.DefaultSolver(sp.csc_matrix((len(c),len(c))),c,X,B,cones,settings).solve()
 print(rule,res.status,res.obj_val, res.obj_val/12, flush=True)
 np.savez('o-'+rule+'.npz',x=np.array(res.x),ids=[np.flatnonzero(h.sum((1,2))).sum() for h in G])
if __name__=='__main__':
 for r in list(rules)[:4]:run(r)
