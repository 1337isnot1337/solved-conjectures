from models import *
random.seed(13)
for n in [7,9,10,11,13,15,17,19,23,27,33,49,67,85,110,150,260]:
 st=['reg',0,.02,.05,.1,.16,.2,.3,.4,.5,[7,15,n-22],[7,6,5,7,n-25]]
 out=[]
 for s in st:
  T=tour(n,s)
  b,nn=best(T) if n<=55 else min((mu(T,(j,n-j)),(j,n-j))for j in (3,6,7,9,12,15,18,21,24,27,30,36,42,48,54,n-1))
  out.append((b,s,nn,mu(T,(n,))))
 print(n,'ceil =',round(max(i[0] for i in out),3),'best',[round(i[0],2)for i in out], 'all',[round(i[-1],2)for i in out],flush=True)
