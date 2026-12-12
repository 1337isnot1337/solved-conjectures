from pathlib import Path
s=Path('marksolve.py').read_text()
s=s.replace('args=parser.parse_args()',"""parser.add_argument('--u',type=float,default=.06)
args=parser.parse_args()
u0=args.u
assert args.afix and not args.regular
v0=(args.mm-u0*args.afix)/(1-args.afix)
up=8./47""")
s=s.replace('f4+2*mm*a4-mm*q4','f4+(2*u0*args.afix-mm)*q4')
s=s.replace('D5-2*mm*Q5','D5-2*v0*Q5+2*(v0-u0)*Z5')
s=s.replace('mm*(q5-z5)','v0*(q5-z5)').replace('moments(mm)','moments(u0)')
s=s.replace('t-2*mm*a','t-2*(u0 if (key>>(2*j))%4==0 else v0)*a')
s=s.replace('n,u,mm*a-f','n,u,v0*a-f').replace('n,u,f+h-mm*a','n,u,f+h-v0*a')
s=s.replace('unsigned.append((r,key,n,u,a,ar))','unsigned.append((r,key,n,u,a,ar,up*b-a))')
s=s.replace('for r,key,n,u,at,ar in unsigned:yield n,u,at,ar,False','for r,key,n,u,at,ar,aj in unsigned:yield n,u,at,ar,aj,False')
s=s.replace('for n,u,at,ar,signed in combined():','for n,u,at,ar,aj,signed in combined():')
s=s.replace('j=(ar@x).reshape(n,n)','j=(aj@x).reshape(n,n)').replace('else j.sum()','else (ar@x).sum()')
s=s.replace('R+=(Z[:,:,None]*Z[:,None,:]-(0 if signed else 1.)).reshape(len(U),-1)@ar','R+=(Z[:,:,None]*Z[:,None,:]).reshape(len(U),-1)@aj-np.asarray(ar.sum(axis=0))')
s=s.replace("if warm is None:warm=base","if warm is None:warm=base")
s=s.replace('for j in range(args.reps):',"""if x is not None:
 a=list(cutupdate(x))
 if a:ineq.append(sp.csr_matrix(np.vstack(a)))
for j in range(args.reps):""")
s=s[:s.index(' grad(sol.x,True)')]+Path('newton.inc').read_text().replace('j>0','j>0 and args.strong')+'\n'+s[s.index('x=np.load(args.warm)'):]
Path('kkt.py').write_text(s)
