from sixpair import *
def projections(k):
 n=comb(15,k)*(15-k)
 M=np.zeros((n,16),int);D=np.zeros_like(M)
 M[:,0]=1
 for a,V in enumerate(combinations(range(1,16),k)):
  b=a*(15-k)
  M[b:b+15-k,list(V)]=1
  D[np.arange(b,b+15-k),[x for x in range(1,16)if x not in V]]=1
 def pairs(parts):
  left=[];right=[]
  a=0
  for r in parts:
   left.extend((j,j+1)for j in range(a,a+r,2))
   right.extend((j+1,a+(j+2-a)%r)for j in range(a,a+r,2))
   a+=r
  def id(edges):
   return sum(M[:,i]*M[:,j]*(1 if i*j else 5)+(M[:,i]*D[:,j]+M[:,j]*D[:,i])*(10 if i*j else 20)for i,j in edges)
  f,g=id(left),id(right)
  return np.bincount(np.minimum(f,g)*30+np.maximum(f,g),minlength=900).reshape(30,30)
 return np.stack([pairs(c)for c in cycles])
def data(k,q):
 labels=[];H=[]
 for x in q.nodes[k]:
  for y,j,v in letters(k,x):
   e=q.col[k,x,y,j]
   a=[0]*10;a[j]=1
   h=[b-r-t for b,r,t in zip(x,a,v)]
   labels.append(e)
   H.append(h+list(v)+a)
 J=np.array(H,dtype=np.int16)
 i,j=np.triu_indices(30)
 M=(J[:,i]*(J[:,j]-(i==j)))//(1+(i==j).astype(int))
 assert (M.sum(axis=1)==105).all()
 A=projections(k)[:,i,j]
 N=comb(15,k)*(15-k)
 assert (A.sum(axis=1)==N).all()
 keep=np.flatnonzero(A.sum(axis=0)+M.sum(axis=0))
 a,b=np.nonzero(M[:,keep])
 L=sp.coo_matrix((M[a,keep[b]]*1.,(b,np.array(labels)[a])),shape=(len(keep),len(q.col)))
 return sp.hstack([L,sp.csr_matrix(-A[:,keep].T*105./N)],format='csr')
def result(q,X,b,price,name):
 c=np.zeros(X.shape[1])
 for x in q.nodes[6]:c[q.col[6,x]]=price(*tag(x))
 out=so.linprog(c,A_eq=X,b_eq=b,options={'threads':1,'run_crossover':'off'},method='highs-ipm')
 print('done',name,out.status,out.fun,time.process_time(),flush=True)
 if out.status==0:
  p=out.x
  print('res',np.max(abs(X@p-b)),p[-11:],flush=True)
  print('pos',[(tag(x)[:2],round(5005*float(p[q.col[6,x]]),3))for x in q.nodes[6]if p[q.col[6,x]]>1e-7 and sum(tag(x)[2:])==0],flush=True)
  if out.fun>1e-6:
   y=out.eqlin.marginals
   np.savez('pc'+name,y=y,c=c,b=b)
 return out
if __name__=='__main__':
 q=Setup()
 X=sp.vstack([sp.hstack([q.A,sp.csr_matrix((len(q.b),11))])]+[data(k,q)for k in [5,4,3,2]],format='csr')
 b=np.r_[q.b,np.zeros(X.shape[0]-len(q.b))]
 print('coupled',X.shape,X.nnz,time.process_time(),flush=True)
 result(q,X,b,lambda h,j,d,e:int(h<=3 and not d+e),'h3')
 result(q,X,b,lambda h,j,d,e:int(h<=4 and not d+e and h+j<=8),'h4a')
 result(q,X,b,lambda h,j,d,e:int(h<=4 and not d+e),'h4')
