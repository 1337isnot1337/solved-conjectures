from pathlib import Path
s=Path('joint.py').read_text()
s=s.replace('import pairdata as pair','import plcache as pl')
s=s.replace("parser.add_argument('--limitpair',type=int,default=80)","""parser.add_argument('--limitpair',type=int,default=160)
parser.add_argument('--nodesc',action='store_true')
parser.add_argument('--nodegree',action='store_true')
parser.add_argument('--primary',action='store_true')""")
s=s.replace('pair.D','pl.D')
s=s[:s.index('B.append(pair.marginal')] + """(sn,pn),=pl.get('link')
B.append(sp.hstack((sn,-pn)))
(B6,E6),(B7,E7)=pl.get('local')
if args.fixed:B.append(right(E6-args.fixed*B6))
if args.regular:B.append(right(E7-args.fixed*B7))
B=sp.vstack(B).toarray()
B=B[np.linalg.norm(B,axis=1)>1.e-12]
q=pl.w.astype(float)*.38**(pl.p*28)
base=np.r_[base,q/q.sum()]
p=np.r_[p,np.zeros(pl.D)]
""" + s[s.index('b=np.eye(1,len(B))'):]
s=s.replace('ineq=[sp.eye(ND)]+[left(a) for a in boundrows(lo,hi,mm)]+[right(a) for a in pair.inequalities(mm)]',"""ineq=[sp.eye(ND)]+[left(a) for a in boundrows(lo,hi,mm)]
if not args.fixed:ineq.extend((right(E6-lo*B6),right(hi*B6-E6)))
if not args.regular:ineq.extend((right(E7-2*mm*B7),right(.5*B7-E7)))""")
s=s.replace(' for t,n,u,a in pair.psd(mm):\n  if n<=args.limitpair:yield t,n,u,right(a)',""" for t,n,u,a in pl.get('core'):
  if n<=args.limitpair:yield t,n,u,right(a)
 for kind in ('p','deg'):
  if (kind=='p' and args.fixed) or (kind=='deg' and (args.regular or args.nodegree)):continue
  for r,key,n,u,a,es in pl.get(kind):
   if n>args.limitpair:continue
   for e in es:
    j,h=(lo,hi) if kind=='p' else (2*mm,.5)
    yield (kind,r,key),n,u,right(e-j*a)
    yield (kind,r,key),n,u,right(h*a-e)""".rstrip())
assert 'pair.psd' not in s
s=s[:s.index('if not args.nopaircuts')]+s[s.index('rng=np.random'):]
start=s.index('def cutupdate(')
end=s.index('P=sp.vstack(')
s=s[:start]+"""unsigned=[(r,key,n,u,right(a),right(b)) for r,key,n,u,a,b in pl.get('cuts')] if not args.nopaircuts else []
def combined():
 for (_,n,u,a),(_,_,at),(_,_,ar) in zip(cb,rc[::2],rc[1::2]):yield n,u,at,ar,True
 for r,key,n,u,at,ar in unsigned:yield n,u,at,ar,False
seen=set()
def cutupdate(x):
 for n,u,at,ar,signed in combined():
  h=(at@x).reshape(n,n);j=(ar@x).reshape(n,n)
  if h.sum()<1.e-14:continue
  s0=1.-2.*(u%2)
  orig=s0@h@s0 if signed else j.sum()
  choices=rng.integers(-1,2,size=(96,n))
  V=(u[None,:]>>np.arange(0,int(np.log2(max(1,max(u))))+1)[:,None])&1
  y=np.vstack([(1.-2*V),s0,(1-2*V)*s0,rng.integers(2,size=(96,n))*2.-1.,choices])
  z=1.-np.abs(y)
  mid=len(y)-len(choices)
  for _ in range(12):
   change=False
   for i in rng.permutation(n):
    f=y@h[i]-h[i,i]*y[:,i]
    g=2*(z@j[i])+j[i,i]*(1-2*z[:,i])-h[i,i]
    yn=np.where(f>0,-1.,1.)
    use=np.abs(f)<1e-14
    yn[use&(y[:,i]!=0)]=y[use&(y[:,i]!=0),i]
    yn[mid:][g[mid:]<-2*np.abs(f[mid:])-1e-14]=0
    if np.any(yn!=y[:,i]):change=True
    y[:,i]=yn;z[:,i]=1.-np.abs(yn)
   if not change:break
  val=(y*(y@h)+z*(z@j)).sum(1)-orig
  k=np.nonzero(val<-1.e-12)[0]
  if not len(k):continue
  U=y[k]
  U=np.unique(U*U[np.arange(len(U)),np.argmax(np.abs(U),axis=1),None],axis=0)
  Z=1.-np.abs(U)
  R=(U[:,:,None]*U[:,None,:]-(s0[None,:,None]*s0[None,None,:] if signed else 0)).reshape(len(U),-1)@at
  R+=(Z[:,:,None]*Z[:,None,:]-(0 if signed else 1.)).reshape(len(U),-1)@ar
  for row in R:
   b0=row.round(13).tobytes()
   if b0 in seen:continue
   seen.add(b0)
   yield row
""" +s[end:]
s=s.replace('x=solver(x)','x=solver(x)')
s=s.replace('if warm is None:warm=base','if warm is None:warm=base')
Path('wide.py').write_text(s)
