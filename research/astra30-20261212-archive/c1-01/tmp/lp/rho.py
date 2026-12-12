from mtest3 import *
def stats(ar):
 z=model(ar)
 for k in ('rho','eta','price','W0','J','G','al0','L','extra','d','v','e','k','B0','r','T','M','P','a','C','al1','b'):globals()[k]=z[k]
 prod=rho*(rho+eta-W0)
 # E>=prod - (2rho/J-2)*Drho
 crit=price-(prod-np.maximum(0,2*rho/J-2)*price)
 print('crit',sum(crit<0),len(ar),np.round(np.quantile(crit,[0,.1,.5,1]),5))
 if len(ar)<=8:
  for x in zip(rho,eta,price,W0,J,G,prod,crit,extra,z["k"],e):
   print(np.round(x,5))
stats(np.loadtxt('post2'))
a0=np.loadtxt('last-gscan')
stats(a0[model(a0)['base']>=0])
