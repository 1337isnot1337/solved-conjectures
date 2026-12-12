from uscalar import *
u=np.loadtxt('last-gscan')
Hh=np.array([params(x[:6])['H']for x in u])
for w in [(Hh<3),(Hh>=3),(u[:,-1]>0),(u[:,-2]>0)]:
 if w.sum():
  print(len(u[w]),np.round(np.quantile(np.c_[u[w,:5],u[w,6:10],Hh[w]],[0,.25,.5,.75,1],axis=0),4),flush=True)
for x in u[:5]:
 acheck(x[:6],601,profile=True)
search(u[:,:6],4,'efaz',80)

