from base import *
import highspy as hp
import argparse
parser=argparse.ArgumentParser()
parser.add_argument('--lo',type=float,default=.2486)
parser.add_argument('--hi',type=float,default=.3197)
parser.add_argument('--mm',type=float,default=.08)
parser.add_argument('--fixed',type=float,default=0)
parser.add_argument('--prefix',default='sep')
parser.add_argument('--maxit',type=int,default=24)
parser.add_argument('--warm',default='')
parser.add_argument('--verbose',action='store_true')
args=parser.parse_args()
lo,hi,mm=args.lo,args.hi,args.mm
g=hp.Highs()
g.setOptionValue('threads',1);g.setOptionValue('output_flag',args.verbose)
g.setOptionValue('presolve','off')
g.setOptionValue('solver','simplex')
g.setOptionValue('primal_feasibility_tolerance',1e-8)
g.addVars(D,np.zeros(D),np.ones(D))
g.changeColsCost(D,np.arange(D,dtype='i'),-p)
def add(a,rhs=0,eq=False):
 a=sp.csr_matrix(a)
 ok=np.nonzero(a.getnnz(axis=1)>0)[0]
 a=a[ok]
 if a.shape[0]==0:return
 z=np.abs(a).max(axis=1).toarray().ravel()
 scale=1/(z+1.e-50)
 a=(sp.diags(scale)@a).tocsr()
 b=rhs*scale
 g.addRows(len(b),b,b if eq else np.full(len(b),hp.kHighsInf),a.nnz,a.indptr,a.indices,a.data)
add(np.ones((1,D)),1,True)
add(sp.vstack(list(equals(mm))),eq=True)
add(sp.vstack(list(boundrows(lo,hi,mm))))
if args.fixed:
 add(sp.vstack(list(locally(4,True,[E(4,5)-args.fixed]))),eq=True)
pblocks=list(psd(lo,hi,mm))
cblocks=list(cuts())
note('ready',g.getNumRow())
rng=np.random.default_rng(451)
def sdp(t,n,u,a,x):
 h=(a@x).reshape(n,n)
 if h.sum()<1e-14:return
 scale=1/np.sqrt(h.diagonal().clip(min=h.sum()*.0005/n))
 w,b=np.linalg.eigh((h*scale[None,:])*scale[:,None])
 k=np.sum(w < -1e-6)
 if k:
  y=(b[:,:k].T*scale)
  f=(y[:,:,None]*y[:,None,:]).reshape(k,n*n)
  vals=f@a
  yield from zip(w[:k],vals)
def flips(t,n,u,a,x,initial=False):
 h=(a@x).reshape(n,n)
 h=h.copy()
 np.fill_diagonal(h,0)
 if initial:
  Y=np.eye(n)
  om=u%2;Z=(u//2>0)
  d=(np.arange(int(np.log2(max(u)))+1)[:,None])
  R=u[None,:]>>d&1
  Y=np.vstack([Y,R,(R+om)%2,((Z[None,:]+om)%2),((u//2)==0)[None,:]])
  for row in ((Y[:,:,None]*(1.-Y[:,None,:])).reshape(len(Y),-1)@a):yield 0,row
  return
 if np.sum(np.abs(h))<1e-14:return
 R=(u[None,:]>>np.arange(int(np.log2(max(u)))+1)[:,None])&1
 om=u%2
 Y=np.vstack([np.eye(n),R,(R+om)%2,((u//2)>0)[None,:],rng.integers(2,size=(32,n))])
 Y=1.-2*Y
 F=Y@h
 rows=np.arange(len(Y))
 for _ in range(n+3):
  z=F*Y
  ix=z.argmin(1)
  bad=np.nonzero(z[rows,ix]<-1e-14)[0]
  if len(bad)==0:break
  j=ix[bad]
  Y[bad,j]*=-1
  F[bad]+=2*Y[bad,j,None]*h[j]
 vals=(h.sum()-(F*Y).sum(1))/4
 kk=np.nonzero(vals<-1e-11)[0]
 if len(kk):
  Y=np.unique(Y[kk]*Y[kk,:1],axis=0)
  rows=((1-Y[:,:,None]*Y[:,None,:]).reshape(len(Y),-1)@a)/4
  yield from zip(rows@x,rows)
if not args.warm:
 for blk in cblocks:add(np.stack([a for _,a in flips(*blk,np.zeros(D),initial=True)]))
else:add(sp.load_npz(args.warm))
for i in range(args.maxit):
 g.run();stat=g.getModelStatus()
 x=np.array(g.getSolution().col_value)
 note(i,g.getNumRow(),g.getInfo().simplex_iteration_count,stat.name,x@p,x@m)
 if stat!=hp.HighsModelStatus.kOptimal:break
 np.save(f'{args.prefix}.{i}.npy',x)
 vv=[]
 for name,fn,blks in [('cut',flips,cblocks),('PSD',sdp,pblocks)]:
  rows=[(v,a) for blk in blks for v,a in fn(*blk,x)]
  if rows:
   v,a=zip(*rows);z=np.stack(a)
   note(name,len(rows),min(v),np.linalg.norm(np.array(v)),min((z@x)/np.linalg.norm(z,axis=1)))
   add(z)
   vv.append(sp.csr_matrix(z))
 if not vv:break
 sp.save_npz(f'{args.prefix}.{i}.npz',sp.vstack(vv),compressed=False)

