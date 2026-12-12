from pathlib import Path
s=Path('marksolve.py').read_text()
s=s.replace('B=sp.vstack(B).toarray()',"""scalar=[('trivial',j) for j in range(D)]
def classes(r,dist,hide):
 h=hcode(r,hide)
 q=np.unique(h)
 return list(map(int,np.unique(rt(r,q,dist,hide))))
def coords(z):
 r=4 if z in ['min','max','al','ah','mono','sl','sh'] else 3 if z!='fourth' else 1
 h=z in ['sl','sh','stat','square','other','fourth']
 d=r==4 or z in ['square','other','fourth']
 return [(z,k) for k in classes(r,d,h)]
tags=['min','max','low','high','al','ah','mono','side','sl','sh','square','other']
for t,Z0 in zip(tags,ineq[1:]):
 L0=coords(t)
 assert len(L0)==Z0.shape[0]
 scalar.extend(L0)
for k0 in range(1,25):scalar.extend([(tag,i,k0) for tag,i in coords('fourth')])
assert len(scalar)==sum(a.shape[0] for a in ineq)
equal=coords('stat')
rawB=B[1].copy()
B=sp.vstack(B).toarray()""")
s=s.replace('pdata=defaultdict(list)','pdata=defaultdict(list)\nblocks=defaultdict(list)')
s=s.replace(' A*=n/(sp.linalg.norm(A)*1.5)',' f0=n/(sp.linalg.norm(A)*1.5)\n blocks[n].append((t,u,np.sqrt(f0)/d,a))\n A*=f0')
s=s.replace('  ineq.append(sp.csr_matrix(A))','  scalar.extend([("cut",r,key,u,y) for y in T])\n  ineq.append(sp.csr_matrix(A))')
s=s.replace(' for n,u,at,ar,signed in combined():',' for r,key,n,u,at,ar in unsigned:\n  signed=False')
s=s.replace('  if len(R)>20:R=R[np.argsort(R@x)[:20]]\n  for row in R:',"""  if len(R)>20:
   m0=np.argsort(R@x)[:20];R=R[m0];U=U[m0]
  for row,y0 in zip(R,U):""")
s=s.replace('   seen.add(b0)','   seen.add(b0)\n   scalar.append(("cut",r,key,u,y0))')
s=s.replace(' H=H[hz>1e-12]',""" keep=np.nonzero(hz>1e-12)[0]
 assert len(scalar)==H.shape[0]
 rawH=H[keep]
 H=H[hz>1e-12]""")
s=s.replace("    np.savez(args.prefix+'-cert',x=x,g=g,d=d,L=L,x0=x0,B=B,b=b)","""    import pickle
    with open(args.prefix+'-raw','wb') as txt:
     pickle.dump((args,rawH,rawB,[scalar[j] for j in keep],equal,[(n,blocks[n]) for n in blocks],z,g,hz,x),txt,protocol=5)""")
s=s.replace("    sp.save_npz(args.prefix+'-a',A)","")
s=s.replace("if dual>1.e-13:","if dual>1.e-14:")
s=s[:s.index(' grad(sol.x,True)')]+Path('newton.inc').read_text().replace('j>0','j>0 and args.strong')+'\n'+s[s.index('x=np.load(args.warm)'):]
s=s.replace('for j in range(args.reps):','''if x is not None:
 a=list(cutupdate(x))
 if a:ineq.append(sp.csr_matrix(np.vstack(a)))
for j in range(args.reps):''')
Path('markexport.py').write_text(s)
