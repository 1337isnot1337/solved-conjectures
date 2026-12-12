import os
from base import *
split=lambda a,axis=0:np.unique(a,axis=axis,return_inverse=True)
def relation(A,Y):
 # A produces counts indexed by fine orbit; Y normalized fractions from fine distribution
 # zero rows unused
 return (A-sp.diags(1/Y.sum(axis=0).A1)@Y.T if False else A)
def condition(g,t,only,s):
 ix,u,Q,R=mapblocks(s)
 size=1<<len(ix)
 h=np.arange(size)
 # orbit labels by corresponding t for each possible anchor graph h
 fine=np.zeros((size,n),int)+10000000
 coarse=fine.copy()
 for k in Q:
  y=bcode(h,[ix.index(qmap[k,a]) for a in ix])
  fine=np.minimum(fine,n*y[:,None]+pmap[k])
  coarse=np.minimum(coarse,n*y[:,None]+u[pmap[k]])
 fs,fi=np.unique(fine,return_inverse=True)
 fs=fs.reshape(-1)
 fi=fi.reshape(size,n)
 rows=[]
 for k in R:
  y=bcode(graphs,qmap[k,ix])
  rows.append(fi[y[g],pmap[k,t]])
 A=sp.coo_matrix((np.full(len(g)*len(R),1./len(R)),(np.hstack(rows),np.tile(np.arange(len(g)),len(R)))),shape=(len(fs),len(g))).tocsr()
 good=(hit>0) if only else np.ones(n,bool)
 m=np.bincount(fi[:,good].ravel(),weights=np.tile(mult[good],size),minlength=len(fs))
 assert np.all((A@np.ones(len(g))==0)|(m>0))
 ckey=coarse[fs//n,fs%n]
 idx=np.flatnonzero(m)
 possible=np.unique(ckey[A.indptr[1:]>A.indptr[:-1]])
 idx=idx[np.isin(ckey[idx],possible)]
 base,inv=split(ckey[idx])
 print('Regroup',s,len(idx),len(base),time.process_time(),flush=True)
 Y=sp.coo_matrix((m[idx]/np.bincount(inv,m[idx])[inv],(np.arange(len(idx)),inv)),shape=(len(idx),len(base))).tocsr()
 return A[idx],Y
def globalmat(g,t,only):
 labels=np.arange(n*15).reshape(n,15)
 canon=np.full_like(labels,10**8)
 h=(graphs[:,None]>>np.arange(15))&1
 for p,q in zip(pmap,qmap):canon=np.minimum(canon,labels[p][:,np.argsort(q)])
 cod,rev=split(canon.ravel())
 rev=rev.reshape(n,15)
 ids=np.where(h[g])
 A=sp.coo_matrix((np.ones(len(ids[0])),(rev[t[ids[0]],ids[1]],ids[0])),shape=(len(cod),len(g))).tocsr()
 # include zero rows outside graph, with hit restrictions
 X=aggregate()[cycles]
 D=np.stack([np.bincount(rev.ravel(),w.ravel()) for w in X],axis=1)
 assert np.allclose(D[rev]*1./np.bincount(rev.ravel())[rev,None],X.transpose((1,2,0)))
 idx=hit[cod//15]>0 if only else np.ones(len(cod),bool)
 return A[idx],sp.csr_matrix(D[idx])
def layout(g,t,only,move=True):
 # graph per-vertex requirements, normalized over g stabilizer
 rows=[];pg=[];lp=[];lg=[]
 poses=np.stack([np.argsort(a)for a in qmap])
 incidence=(graphs[:,None]>>np.arange(15))&1
 Q=np.array([[i,j,*[a+5 for a,e in enumerate(ed)if (i in e)!=(j in e)]]for i,j in ed])
 for i,z in enumerate(graphs):
  stab=np.flatnonzero(bcode(z,qmap)==z)
  it=np.flatnonzero(g==i)
  f=bad[t[it]]
  # group columns by vertex orbits
  p=poses[stab].min(axis=0)
  left=[];right=[]
  for a in set(p[np.flatnonzero(incidence[i])]):
   left.append(f[:,p==a].sum(axis=1))
   right.append((p==a).sum())
  if not only:
   st=np.column_stack((np.arange(120),qmap[:,:5]+1))
   tri=[(a,b)for a in range(6)for b in range(a,6)]
   idx=np.array([[tri.index(tuple(sorted((row[a],row[b])))) for a,b in tri]for row in np.column_stack((np.zeros(len(stab),int),qmap[stab,:5]+1))])
   ii=idx.min(axis=0)
   for a in set(ii):
    x,y=tri[a]
    left.append(Z[t[it]][:,ii==a].sum(axis=1));right.append((ii==a).sum()*(0 if a==0 else 3 if x==0 or x==y else 9))
   left.append(np.ones(len(it)));right.append(15)
   if move and z!=0:
    for j in range(10):
     if p[j+5]!=j+5 or incidence[i,Q[j]].sum()!=incidence[i].sum():continue
     slots=np.flatnonzero(p[5:]==j+5)
     lp.append((it,d[t[it]][:,slots].sum(axis=(1,2))))
     lg.append((i,10*len(slots)))
  if len(left):
   rows.append((it,np.array(left)))
   pg.append((i,right))
 def join(pts,src):
  u=[];v=[];w=[];q=[];m=[];offset=0
  for (it,V),(i,G)in zip(pts,src):
   V=np.atleast_2d(V);G=np.atleast_1d(G)
   a,b=np.nonzero(V);u.extend(a+offset);v.extend(it[b]);w.extend(V[a,b]);q.extend([i]*len(G));m.extend(G);offset+=len(G)
  A=sp.coo_matrix((np.array(w,float),(u,v)),shape=(offset,len(g))).tocsr()
  B=sp.coo_matrix((np.array(m,float),(np.arange(offset),q)),shape=(offset,len(graphs))).tocsr()
  return A,B
 return join(rows,pg),join(lp,lg)
def matrices(only=1,scheme=23):
 g,t,w=classes(only)
 keep=np.array([int(j).bit_count()<=int(os.environ.get("CUT","4"))for j in graphs])
 g,t,w=g[keep[g]],t[keep[g]],w[keep[g]]
 a,b=globalmat(g,t,only)
 (c,d),(j,k)=layout(g,t,only)
 pairs=[condition(g,t,only,s)for s in (2,3)if str(s) in str(scheme)]
 l=len(g);nc=len(cycles);ng=len(graphs)
 eq=[[a,-b,None]+[None]*len(pairs),[c,None,-d]+[None]*len(pairs)]
 for i,(A,B)in enumerate(pairs):
  rr=[A,None,None]+[None]*len(pairs)
  rr[3+i]=-B
  eq.append(rr)
 widths=[l,nc,ng]+[B.shape[1]for A,B in pairs]
 eq.extend([[sp.csr_matrix(np.ones((1,n)) if i==z else (1,n))for i,n in enumerate(widths)]for z in (1,2)])
 X=sp.bmat(eq,format='csr')
 X.eliminate_zeros()
 y=np.zeros(X.shape[0]);y[-2:]=1
 P=sp.hstack([j,sp.csr_matrix((j.shape[0],nc)),-k,sp.csr_matrix((j.shape[0],sum(widths[3:])))],format='csr')
 print('matrices',X.shape,X.nnz,P.shape,P.nnz,widths,time.process_time(),flush=True)
 return X,y,P,widths
def main(only=1,scheme=23,alg=1,limit=300):
 A,b,W,widths=matrices(only,scheme)
 n=A.shape[1]
 c=np.zeros(n);c[sum(widths[:2])]=100
 lb=np.r_[b,np.zeros(W.shape[0])]
 ub=np.r_[b,np.full(W.shape[0],hs.kHighsInf)]
 S=sp.vstack([A,W],format='csc')
 lp=hs.Highs()
 lp.setOptionValue('threads',1);lp.setOptionValue('time_limit',limit)
 lp.setOptionValue('solver','ipm' if alg else 'simplex')
 lp.setOptionValue('run_crossover','off')
 lp.addRows(len(ub),lb,ub,0,[],[],[])
 upper=np.full(n,hs.kHighsInf)
 upper[sum(widths[:2]):sum(widths[:3])]=[0 if int(q).bit_count()>int(os.environ.get("CUT","4")) else 1 for q in graphs]
 lp.addCols(n,c,np.zeros(n),upper,S.nnz,S.indptr,S.indices,S.data)
 lp.run()
 x=np.array(lp.getSolution().col_value)
 print('end',lp.getModelStatus(),lp.getObjectiveValue(),time.process_time(),flush=True)
 if len(x)==n:
  print('cycles',x[widths[0]:sum(widths[:2])], 'res',np.max(abs(A@x-b)),np.min(W@x,initial=0))
  np.save(f"tr{only}_{scheme}.npy",x)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
