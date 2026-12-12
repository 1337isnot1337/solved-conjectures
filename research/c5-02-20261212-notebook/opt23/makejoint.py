from pathlib import Path
s=Path('feas.py').read_text()
s=s.replace('from base import *','from base import *\nimport pairdata as pair')
s=s.replace('args=parser.parse_args()',"""parser.add_argument('--limitpair',type=int,default=80)
parser.add_argument('--nopaircuts',action='store_true')
args=parser.parse_args()""")
s=s.replace('B=sp.vstack([sp.csr_matrix(np.ones((1,D)))]+B).toarray()',"""ND=D+pair.D
def left(a):return sp.hstack((a,sp.csr_matrix((a.shape[0],pair.D))),format='csr')
def right(a):return sp.hstack((sp.csr_matrix((a.shape[0],D)),a),format='csr')
B=[left(x) for x in [sp.csr_matrix(np.ones((1,D))),*B]]
B.append(pair.marginal(5))
B.extend(right(x) for x in pair.eq(args.fixed,mm,args.regular))
B=sp.vstack(B).toarray()
B=B[np.linalg.norm(B,axis=1)>1.e-12]
q=pair.w.astype(float)
for V in [pair.F,pair.T]:
 q*=.31**(pair.matrix(np.zeros_like(pair.c),values=pair.mis(0,1,V)).toarray()[0]*10)
q*=.83**(pair.matrix(np.zeros_like(pair.c),values=pair.adj(0,1)).toarray()[0]*10)
base=np.r_[base,q/q.sum()]
p=np.r_[p,np.zeros(pair.D)]""")
s=s.replace('ineq=[sp.eye(D)]+list(boundrows(lo,hi,mm))',"""ineq=[sp.eye(ND)]+[left(a) for a in boundrows(lo,hi,mm)]+[right(a) for a in pair.inequalities(mm)]""")
s=s.replace('for t,n,u,a in psd(lo,hi,mm):\n if n>args.limit:continue'.replace('\\\n','\n'),"""def psds():
 for t,n,u,a in psd(lo,hi,mm):
  if n<=args.limit:yield t,n,u,left(a)
 for t,n,u,a in pair.psd(mm):
  if n<=args.limitpair:yield t,n,u,right(a)
for t,n,u,a in psds():""")
s=s.replace(' d=np.sqrt(np.abs(h).sum(1))',' d=np.sqrt(np.abs(h).sum(1)+1.e-13)')
s=s.replace('cb=list(cuts())','cb=[(t,n,u,left(a)) for t,n,u,a in cuts()]')
s=s.replace('rc=list(roots())',"""rc=[(n,u,left(a)) for n,u,a in roots()]
if not args.nopaircuts:
 for r,key,n,u,a,b in pair.cuts(mm):
  s0=1.-2.*(u%2)
  a,b=right(a),right(b)
  rc.extend([(n,u,a),(n,u,b)])
  cb.append(('pair',n,u,sp.diags(-(s0[:,None]*s0[None,:]).ravel())@a))""")
s=s.replace('for t,n,u,a in cb:ineq.append(sp.csr_matrix(cutseed(n,u,a)))','for t,n,u,a in cb:ineq.append(sp.csr_matrix(cutseed(n,u,a)))\nnote("conditions",len(ineq),len(cb),list((n,len(x)) for n,x in pdata.items()))')
s=s.replace('dual=d@x0+rem.min()-rem@x0','dual=d@x0+rem[:D].min()+rem[D:].min()-rem@x0')
s=s.replace('a=np.vstack(a)\n note'.replace('\\\n','\n'),'a=np.vstack(a)\n note'.replace('\\\n','\n'))
Path('joint.py').write_text(s)
