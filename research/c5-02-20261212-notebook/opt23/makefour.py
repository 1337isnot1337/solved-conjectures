from pathlib import Path
s=Path('wide.py').read_text().replace('from base import *\nimport plcache as pl','from four import *')
s=s[:s.index('base=w*')]+"""base=w*.46**(p*15)
base/=base.sum()
(Q5,D5,A5),(Q4,P4)=get('local')
B=[sp.csr_matrix(np.ones((1,D)))]
ineq=[sp.eye(D)]
if args.regular:B.append(D5-args.fixed*Q5)
else:ineq.extend((D5-2*mm*Q5,.5*Q5-D5))
if args.fixed:B.append(P4-args.fixed*Q4)
else:ineq.extend((P4-lo*Q4,hi*Q4-P4))
ineq.append(.5*Q5-A5)
B=sp.vstack(B).toarray()
B=B[np.linalg.norm(B,axis=1)>1.e-12]
"""+s[s.index('b=np.eye(1,len(B))'):]
s=s[:s.index('ineq=[sp.eye(ND)')]+"""pdata=defaultdict(list)
def psds():
 for r,key,n,u,a in get('core'):
  if n<=args.limitpair:yield ('core',r,key),n,u,a
 if not args.nodegree:
  for r,key,n,u,a,es in get('degree'):
   for j,e in enumerate(es):
    if j<r and args.regular:continue
    if j<r:yield ('min',r,key,j),n,u,e-2*mm*a
    yield ('max',r,key,j),n,u,.5*a-e
 if not args.nodesc:
  for r,key,n,u,a,es in get('p'):
   if not args.fixed:
    yield ('low',r,key),n,u,es[0]-lo*a
    yield ('high',r,key),n,u,hi*a-es[0]
   for j,v in enumerate(es[1:]):yield ('part',r,key,j),n,u,v-mm*a
"""+s[s.index('for t,n,u,a in psds():'):]
s=s[:s.index('cb=[')]+"""rng=np.random.default_rng(1973)
unsigned=[]
for r,key,n,u,a,b in get('cuts'):
 ar=2*mm*b-a
 unsigned.append((r,key,n,u,a,ar))
 if r<=2:
  Y=(np.arange(8)[:,None]>>(u%4)[None,:])&1
  T=1.-2.*Y
  A=(T[:,:,None]*T[:,None,:]).reshape(len(Y),-1)@a-np.asarray(ar.sum(axis=0))
  ineq.append(sp.csr_matrix(A))
def combined():
 for r,key,n,u,at,ar in unsigned:yield n,u,at,ar,False
"""+s[s.index('seen=set()'):]
s=s.replace('  y=np.vstack([(1.-2*V),s0,','  C=1.-2.*((np.arange(8)[:,None]>>(u%4)[None,:])&1)\n  y=np.vstack([C,(1.-2*V),s0,')
s=s.replace('rem[:D].min()+rem[D:].min()','rem.min()')
Path('foursolve.py').write_text(s)
