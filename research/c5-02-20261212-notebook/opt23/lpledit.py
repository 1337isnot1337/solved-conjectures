from pathlib import Path
v=Path("lmjoint.py").read_text()
v=v.replace('ND=U+DY','''import lpl
DU=lpl.UD
ND=U+DY+DU
lpd=lpl.data()
def fourth(a):return sp.hstack((sp.csr_matrix((a.shape[0],U)),a,sp.csr_matrix((a.shape[0],DY))),format='csr')
def fourth2(a):return right(a@lpl.proj)-fourth(a)''')
v=v.replace('def third(a):return sp.hstack((sp.csr_matrix((a.shape[0],U)),a)','def third(a):return sp.hstack((sp.csr_matrix((a.shape[0],U+DU)),a)')
v=v.replace('D)),a,sp.csr_matrix((a.shape[0],DY)))','D)),a,sp.csr_matrix((a.shape[0],DY+DU)))')
v=v.replace('B=sp.vstack(B).toarray()',"""for tag,*data in lpd:
 if tag=='eq':
  a,bb=data;B.append(fourth(a)-third(bb))
 if tag=='degree' and args.regular:
  a,bb=data;B.append(fourth(bb-args.fixed*a))
B=sp.vstack(B).toarray()""")
v=v.replace('base=np.r_[base,q/q.sum(),QGW*','base=np.r_[base,q/q.sum(),QGW*(lpl.proj@(q/q.sum())),QGW*')
v=v.replace('pdata=defaultdict(list)','ineq.append(fourth2(sp.eye(DU)))\npdata=defaultdict(list)')
v=v.replace('def psds():',"""def psds():
 for tag,*data in lpd:
  if tag=='basic':
   r,n,f=data
   yield ('pl1',r),n,None,fourth(f)
   yield ('pl2',r),n,None,fourth2(f)
  if tag=='op':
   r,n,f,A,J=data
   if r>int(os.getenv("LR","2")) or n>int(os.getenv("LS","160")):continue
   yield ('plsdp',r),n,None,fourth(f)+right(A/args.fixed)
   if LM<1:yield ('plpos',r),n,None,right(LM*(f@lpl.proj)+(1-LM)*J-A/args.fixed)
""")
v=v.replace('def solver(warm=None):','pre=None\ndef solver(warm=None):\n global pre')
v=v.replace(' K=(AT@A).toarray()\n U=la.cholesky(L.T@K@L+1.e-4*np.eye(L.shape[1]))',''' if pre is None:
  K=(AT@A).toarray()
  pre=(H.shape[0],L.T@K@L+1.e-4*np.eye(L.shape[1]))
 h0,K0=pre
 Z0=H[h0:]@L
 U=la.cholesky(K0+Z0.T@Z0)''')
v=v.replace('rem[D:ND-DY].min()+min(0,QGW*rem[ND-DY:].min())','rem[D:ND-DY-DU].min()+min(0,QGW*(rem[ND-DY-DU:ND-DY].min()+rem[ND-DY:].min()))')
v=v.replace('sep=lamsep.Lambda(args.fixed,mm)','''if len(x)==U+DY:x=np.r_[x[:U],x[-DY:].sum()*(lpl.proj@x[D:U]),x[-DY:]]
sep=lamsep.Lambda(args.fixed,mm)''')
v=v.replace('np.zeros(DY)]','np.zeros(DY+DU)]')
v=v.replace('if args.reps<1:x=solver(x);sys.exit()', 'x=solver(x)\nif args.reps<1:sys.exit()')
Path("lpljoint.py").write_text(v)

