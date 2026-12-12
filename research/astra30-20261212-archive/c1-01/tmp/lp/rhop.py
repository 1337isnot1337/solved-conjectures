from mtest3 import *
def pp(ar,n=101):
 z=model(ar)
 rho,eta,price,W0,J,G,al0,L,extra,d,v,e,k,B0,r,T,M,P,a,C,al1,b,h,dd,priceA,priceC,mu1=[z[t] for t in 'rho eta price W0 J G al0 L extra d v e k B0 r T M P a C al1 b h dd priceA priceC mu1'.split()]
 Delta=rho+eta-W0
 eps=mu1/v**2
 cmin=extra
 cmax=np.minimum.reduce([rho,price/np.maximum(J,1.e-12),Delta+eps])
 i=lambda y:y[:,None]
 c=i(cmin)+(i(cmax)-i(cmin))*np.linspace(0,1,n)
 aa=i(rho)-c
 rate=np.maximum(aa/i(W0),c/i(G))
 cost=i(price)-i(J)*c
 margin=i(price-rho*Delta)+2*c*aa+2*i(rho*eps)-2*i(J)*c+2*np.maximum(0,rate-1)*cost
 simple=price-rho*Delta+2*rho*eps+.5*np.maximum(rho-J,0)**2
 crit=np.minimum(margin.max(1),cmax-cmin)
 if len(ar)<=8:
  for x in zip(rho,eta,price,W0,J,G,rho*Delta,crit,simple,cmin,cmax,eps):
   print(np.round(x,5))
 return crit,simple
if __name__=='__main__':
 for f in ['post2','last-gscan','gscan']:
  ar=np.loadtxt(f);z=model(ar)
  ar=ar[z['base']>=-1e-8];cr,s=pp(ar)
  print(f,'survive',sum(cr>=0),len(cr),np.round(np.quantile(cr,[0,.1,.5,1]),5),flush=True)
  for a in ar[cr>=0][:5]:print(np.round(a,5))
  np.savetxt('p-'+f,ar[cr>=0])

