from data import *
NP=read('../pat')
B=np.array([v[1] for v in NP])
def rows():
 J,P,K=setup();i=P[B[P]<=2]
 M=K[B[P]<=2]
 H=mat([[j,1]for j in diags])
 c0=np.asarray(read("actual.txt")[0],float)
 u=np.unique(idx)
 Ix=(np.arange(1+idx.max())[:,None]==idx).astype(float)[u]*c0
 Ix/=Ix.sum(axis=1)[:,None]
 E=np.vstack([J,H,Ix,M])
 S=np.r_[np.zeros(len(J)+len(H),dtype=int),u,i]
 scales=np.maximum(0.001,np.linalg.norm(E,axis=1))
 V=np.zeros((len(S),5))
 V[len(J):len(J)+len(H)]=cyclevals
 return E,S,V,scales
def test(name):
 z=np.load('../'+name+'.npz')
 v=z['p0'];cyc=z['cycles'];c=cyc
 E,S,V,w=rows()
 p=V@c
 p[len(E)-np.count_nonzero(S):]=v[S[S!=0]]
 X=sp.hstack((sp.csr_matrix(E),sp.eye(len(E)),-sp.eye(len(E))),format='csr')
 obj=np.r_[np.zeros(nn),1/w,1/w]
 z=so.linprog(obj,A_eq=X,b_eq=p,options={'threads':1})
 print(name,'dis',z.fun,z.status,time.process_time(),flush=True)
 d=E@z.x[:nn]-p
 loc=np.argsort(-abs(d)/w)
 for i in loc[:10]:
  print(i,S[i],d[i],p[i],NP[S[i]][:6],flush=True)
 print("rank",np.linalg.matrix_rank(E),E.shape)
if __name__=='__main__':
 for k in ['joined2','mind2']:test(k)
