from base import *
import sys
sg=lambda x:1-2*Z(x)
for file in sys.argv[1:]:
 x=np.load(file); R=lambda t: np.round(x@lin(t),8)
 a=E(0,1); B=E(0,2); dd=R(a*B); T=sg(1)*sg(2)
 print(file,'p',R(a),'D2',dd,'m^2',R(M(0,1)*M(0,2)),'sign mass mean2',R(sg(0)*sg(1)),'mean4',R(sg(0)*sg(1)*sg(2)*sg(3)))
 print('star', [R(np.prod([E(0,i)*sg(0)*sg(i) for i in range(1,k+1)],axis=0)) for k in range(1,6)])
 for k in range(3,7):
  g=np.prod([E(i,i+1) for i in range(k-1)],axis=0)
  print('k',k,'Path',R(g),'signed',R(g*sg(0)*sg(k-1)), 'cycle',R(g*E(0,k-1)), [R(g*E(0,k-1)*sg(0)*sg(i)) for i in range(1,k//2+1)])
 for t in [a,1-a]:
  g=E(0,2)*E(1,2)
  print('neigh',[(R(t*e),R(t*g*e),R(t*g*e*E(0,3)*E(1,3))) for e in [sg(0)*sg(1),1]])
