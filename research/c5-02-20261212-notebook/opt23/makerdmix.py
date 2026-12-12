from pathlib import Path
s=Path("sgmix.py").read_text()
s=s.replace("P=sp.vstack(sum",'''# add every graph residual h bound with quadratic u
def residualrows(p):
 import field
 def hi(k,i):return (E(k,i)-2*M(k,i))/p
 def coeff(k,i):
  return [np.ones(len(G)),hi(k,i),hi(k,i)*hi(k,i+1)]
 h0=coeff(0,2);h1=coeff(1,4)
 H=np.stack([lin(v*hi(0,1))*p for v in h0])
 F=field.trial(16)
 D1=lin(E(0,1))
 for z in (1,0):
  Q=np.stack([lin((mm-E(0,1)+M(0,1))*v*t*(1 if z else 2*(Z(0)!=Z(1)))) for v in h0 for t in h1])
  if z:yield F@H+np.einsum('ki,kj->kij',F,F).reshape(len(F),-1)@Q
 # choose coefficients for distinct signs
 V=field.trial(4)
 f,g=V.repeat(len(V),axis=0),np.tile(V,(len(V),1))
 A=np.stack([lin(mm*(Z(0)==Z(1))*v*t) for v in h0 for t in h1])
 B=np.stack([lin((mm-E(0,1))*(Z(0)!=Z(1))*v*t) for v in h0 for t in h1])
 outer=lambda a,b:np.einsum('ki,kj->kij',a,b).reshape(len(a),-1)
 yield (f+g)@H*.5+(outer(f,f)+outer(g,g))@A*.5+outer(f,g)@B
def addrows(rows):
 t=left(sp.csr_matrix(rows)).toarray()
 r=(t@L)@L.T
 off=(t-r)@x0
 r[:,:D]+=off[:,None]
 r=r[np.linalg.norm(r,axis=1)>1.e-10]
 ineq.append(sp.csr_matrix(r))
for t in residualrows(args.fixed):addrows(t)
P=sp.vstack(sum''')
s=s.replace("if j==0:x=solver(x)","if j==0:x=solver(x)")
Path("rdmix.py").write_text(s)

