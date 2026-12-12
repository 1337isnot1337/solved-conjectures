from pathlib import Path
v=Path("untest.py").read_text()
v=v.replace('parser.add_argument(\'--fixed\',type=float,default=.29)',"""parser.add_argument('--fixed',type=float,default=0)
parser.add_argument('--lo',type=float,default=.2486)
parser.add_argument('--hi',type=float,default=.3197)
parser.add_argument('--mm',type=float,default=.08)
parser.add_argument('--floor',action='store_true')""").replace('default=.1653','default=0.')
v=v.replace('  if n<=args.limit and r<=2:yield (\'spec\',r),n,cap*(f@lpl.proj)+A','''  if cap and n<=args.limit and r<=2:yield ('spec',r),n,(f@(E7-cap*B7))+A
 for r,key,n,u,a,es in pl.get('p'):
  if n>args.limit:continue
  for e in es:
   yield ('lo',r,key),n,e-args.lo*a
   yield ('hi',r,key),n,args.hi*a-e
 if args.floor:
  for r,key,n,u,a,es in pl.get('deg'):
   if n>args.limit:continue
   for i,e in enumerate(es):
    yield ('min',r,key,i),n,e-2*args.mm*a
    yield ('max',r,key,i),n,.5*a-e''')
v=v.replace('B=sp.vstack([sp.csr_matrix(np.ones((1,D))),E7-P*B7]).toarray()','B=sp.vstack([sp.csr_matrix(np.ones((1,D)))]+([E7-P*B7] if P else [])).toarray()')
v=v.replace('full_matrices=False','full_matrices=True')
v=v.replace('extra=[]',"""extra=[E6-args.lo*B6,args.hi*B6-E6]
if args.floor:extra.extend([E7-2*args.mm*B7,.5*B7-E7])
for i,t in enumerate(extra):extra[i]=sp.diags(1/np.linalg.norm(t.toarray(),axis=1))@t""")
v=v.replace('j=((8/47/.16)*(ar+at)-at)@x','ar=(args.mm/.08)*(ar+at)-at\n  j=ar@x')
v=v.replace('@((8/47/.16)*(ar+at)-at)','@ar')
v=v.replace(' x=call(warm);warm=x',' x=call(warm);warm=x; note("p",p@x)')
v=v.replace('warm=np.load(args.warm)[-D:] if args.warm else base',"""warm=np.load(args.warm)[-D:] if args.warm else base
def add(x):
 h=list(newcuts(x))
 if not h:return False
 h=np.stack(h)
 h=h/np.maximum(np.linalg.norm(h@F,axis=1),.0001)[:,None]
 note('cuts',len(h),np.min(h@x))
 extra.append(sp.csr_matrix(h))
 return True
for f in os.getenv('PRE','ut285c.npy,tw29.npy,ub26.npy,ut29.npy,sc305.npy').split(','):
 if f:add(np.load(f)[-D:])""")
v=v[:v.index(' rows=list(newcuts(x))')]+' if not add(x):note("no cuts");break\n'
Path("uany.py").write_text(v)

