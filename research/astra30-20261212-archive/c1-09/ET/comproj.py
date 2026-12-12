from sdp5 import *
A=sp.load_npz('five_A.npz').tocsr(); M=sp.load_npz('flags.npz').tocsr()
W=np.load('TW.npy')
A=sp.vstack([A,sp.load_npz('C5.npz')],format='csr')
T=list(blocks(M@W))
P=[]
for G in T:
 u,v=la.eigh(G)
 P.append(v[:,u<1e-7]@v[:,u<1e-7].T)
D=1/(A.power(2).sum(1).A1)
need=np.load('five_need.npy').astype(float)
def loads(X):
 V=np.load(X+'.npy')
 y=D*(A@V)
 blocksQ=[]
 for i,(H,p) in enumerate(zip(blocks(M@V),P)):
  e,v=la.eigh(H); B=v[:,e<0];R=(B*e[e<0]*.07**2)@B.T
  F=p@R@p.T
  print(i,sum(e<-1.e-6),'%.6g %.4g %.4g'%(la.norm(R),la.norm(F-R),np.max(np.abs(R@T[i]))),flush=True)
  blocksQ.append(F)
 return y,blocksQ
def flat(Q):return np.concatenate([q.ravel()for q in Q])
if __name__=='__main__':
 y,Q=loads('last-p5')
 h=M.T@flat(Q)
 g=A.T@y+h
 print('g',min(g),g@W,g@need,'W',np.max(abs(g[W>0])),np.sum(g<-.001),flush=True)
 np.save('initQ',flat(Q));np.save('inity',y)
 print('LP',flush=True)
 # primal min h@x, x >=0
 r=linprog(h,A_eq=sp.vstack([A,np.ones((1,len(g)))]),b_eq=np.r_[np.zeros(len(y)),1],method='highs-ipm',options={'threads':1,'time_limit':950,'disp':True,'run_crossover':'off','ipm_optimality_tolerance':1e-9})
 print(r.success,r.fun,r.message,flush=True)
 if r.success:np.save('minQ',r.x);np.save('minQy',r.eqlin.marginals)
