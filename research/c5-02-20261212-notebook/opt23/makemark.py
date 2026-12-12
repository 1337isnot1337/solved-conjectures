from pathlib import Path
s=Path('foursolve.py').read_text().replace('from four import *','from markedmom import *')
s=s.replace('args=parser.parse_args()',"""parser.add_argument('--amin',type=float,default=.429)
parser.add_argument('--amax',type=float,default=.50)
parser.add_argument('--afix',type=float,default=0)
parser.add_argument('--nostat',action='store_true')
args=parser.parse_args()""")
s=s[:s.index('base=w*')]+"""base=w*.50**(p*N*(N-1)/2)*2.4**(alpha*N)*.25**(mono*N*(N-1)/2)
base/=base.sum()
(Q5,D5,A5,F5,I5,Z5),(Q4,P4,T4,A4),(q4,f4,a4),(q5,d5,a5,f5,i5,z5)=get('local')
B=[sp.csr_matrix(np.ones((1,D))), f4+2*mm*a4-mm*q4]
ineq=[sp.eye(D)]
if args.regular:B.append(D5-args.fixed*Q5)
else:ineq.extend((D5-2*mm*Q5,A5-D5))
if args.fixed:B.append(P4-args.fixed*Q4)
else:ineq.extend((P4-lo*Q4,hi*Q4-P4))
if args.afix:B.append(A5-args.afix*Q5)
else:ineq.extend((A5-args.amin*Q5,args.amax*Q5-A5))
ineq.extend((D5-2*F5,T4-mm*Q4,mm*(q5-z5)-f5,f5+i5-mm*(q5-z5)))
ineq.extend(moments(mm))
B=sp.vstack(B).toarray()
B=B[np.linalg.norm(B,axis=1)>1.e-12]
"""+s[s.index('b=np.eye(1,len(B))'):]
s=s[:s.index(' if not args.nodegree')]+""" if not args.nodegree:
  for r,key,n,u,a,es in get('degree'):
   if n>args.limitpair:continue
   e=es[0]
   if not args.afix:
    yield ('al',r,key),n,u,e-args.amin*a
    yield ('ah',r,key),n,u,args.amax*a-e
   for j in range(r):
    t,f=es[1+2*j:3+2*j]
    if not args.regular:
     yield ('min',r,key,j),n,u,t-2*mm*a
     yield ('max',r,key,j),n,u,e-t
    yield ('mono',r,key,j),n,u,t-2*f
 if not args.nodesc:
  for r,key,n,u,a,es in get('p'):
   if not args.fixed:
    yield ('low',r,key),n,u,es[0]-lo*a
    yield ('high',r,key),n,u,hi*a-es[0]
   yield ('side',r,key),n,u,es[1]-mm*a
 if not args.nostat:
  for r,key,n,u,(a,f,h) in get('station'):
   yield ('sl',r,key),n,u,mm*a-f
   yield ('sh',r,key),n,u,f+h-mm*a
"""+s[s.index('for t,n,u,a in psds():'):]
s=s.replace(' A*=n/(sp.linalg.norm(A)*1.5)',' if not A.nnz:continue\n A*=n/(sp.linalg.norm(A)*1.5)')
s=s.replace(" for r,key,n,u,a,b in get('cuts'):"," for r,key,n,u,a,b in get('cuts'):")
s=s.replace("P=sp.vstack(sum(pdata.values(),[]),format='csr')","P=sp.vstack(sum(pdata.values(),[]),format='csr')\nnote('psd',P.shape,P.nnz,len(unsigned))")
s=s.replace('  for row in R:','  if len(R)>20:R=R[np.argsort(R@x)[:20]]\n  for row in R:')
s=s.replace('   np.save(args.prefix,x)',"   if final:note('weights',alpha@x,p@x,mono@x)\n   np.save(args.prefix,x)")
s=s.replace('if not a:note','if not a:note')
Path('marksolve.py').write_text(s)
