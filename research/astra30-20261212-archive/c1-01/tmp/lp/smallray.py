from hsmall import *
def dual(params,show=False):
 eq,ub=params
 eqn=[(k,i) for k,z in eq.items() for i in range(np.atleast_2d(z).shape[0])]
 ubn=[(k,i) for k,z in ub.items() for i in range(np.atleast_2d(z).shape[0])]
 E=csr_matrix(np.vstack([np.atleast_2d(z)for z in eq.values()]));q,n=E.shape
 G=csr_matrix(np.vstack([np.atleast_2d(z)for z in ub.values()]))if ub else csr_matrix((0,n))
 r=linprog(np.ones(2*q+len(ubn)),A_ub=hstack([-E.T,E.T,-G.T]),b_ub=-np.ones(n),options={'threads':1,'maxiter':1500})
 print(n,q,G.shape[0],r.status,r.nit,r.fun,flush=True)
 if r.status:return
 vec=np.r_[r.x[:q]-r.x[q:2*q],r.x[2*q:]]
 if show:print({str(k):round(z/max(abs(vec)),5)for k,z in zip(eqn+ubn,vec) if abs(z)>1.e-8},flush=True)
 return vec
if __name__=='__main__':
 print('t', sorted(set(z[1] for z in template(1)[0])))
 for mode,idx in [(1,5),(1,7),(2,1),(2,3),(0,6),(0,8)]:
  print(mode,test[idx]);dual(fixed(*test[idx],ty=1,mode=mode),True)
