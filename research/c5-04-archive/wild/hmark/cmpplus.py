from plusouter import *
for rho in [.0,.05,.1,.15,.2,.25,.3,.4]:
 print('rho',rho,flush=True)
 for d in [rho*2/3,rho*.8,rho]if rho else [0.]:
  file={p:(z,w)for p,z,w in priced('trial.d',d)}
  A,B,E=list(file)[:3]
  try:
   a,b=[table(file,[A,E],[1-rho,rho],d,rho,profile=k)for k in [0,1]]
   print('delta',round(d,4),'unconstrained',round(a,7),'profile',round(b,7),'diff',round(a-b,8),flush=True)
  except ValueError:print('infeasible',d,flush=True)
