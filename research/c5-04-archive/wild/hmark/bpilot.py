from outerdef import *
for v in [0,.35,.65,-.25]:
 source='trial.b'if not v else str(v)+'/trial.b'
 file={p:(z,w)for p,z,w in priced(source)}
 A,B,E=list(file)[:3]
 print('beta',v)
 for rho in [0.,.08,.15,.24,.4]:
  val=table(file,[A,E],[1-rho,rho],rho*2/3,rho,beta=v)
  print(rho,round(val,8),flush=True)

