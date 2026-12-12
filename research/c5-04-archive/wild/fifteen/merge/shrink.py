from fsmall import *
q=Setup()
ar=q.A
mask=np.ones(ar.shape[1],bool)
for s in q.nodes[6]:
 h,j,d,e=tag(s)
 if not d+e and h<=4:mask[q.col[6,s]]=0
B=ar[:,mask].T
u=np.ones(len(q.b))
u[q.b!=0]=.05
A=sp.vstack([B/1,sp.csr_matrix(-q.b.reshape(1,-1))])
rhs=np.r_[np.zeros(B.shape[0]),-1]
X=sp.hstack([A,-A],format='csr')
print('shrink',X.shape,time.process_time(),flush=True)
p=so.linprog(np.r_[u,u],A_ub=X,b_ub=rhs,method='highs-ds',options={'threads':1,'time_limit':1500})
print('status',p.status,p.fun,time.process_time(),flush=True)
if p.status==0:
 y=p.x[:len(q.b)]-p.x[len(q.b):]
 good=np.where(~mask)[0]
 print('nnz',sum(abs(y)>1e-9),'range',y.min(),y.max(),'price',max(ar.T@y), 'minpts',5005/max(ar.T@y))
 np.save('sparse.npy',y)
