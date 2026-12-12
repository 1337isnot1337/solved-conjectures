from palette import *
import sys
def assess(x):
 V=E(0,1);U=E(0,2);D2=V*U;K=V*U*E(3,1)*E(3,2);diff=2*(Z(0)==Z(1))-1
 R=lambda v:float(x@lin(v))
 d2=R(D2);p=R(V)
 t2=R(D2*(2*(Z(1)==Z(2))-1));c4=R(K)
 print('p,d2,var',p,d2,d2-p*p,'diff rms',np.sqrt(t2),'total',np.sqrt(d2))
 print('c4,c4/p,c4(alt),c4(one),c4(each)',c4,c4/p,R(K*(Z(0)==Z(3))*(Z(1)==Z(2))),R(K*(Z(0)==Z(3))*(Z(1)!=Z(2))),R(K*(Z(0)!=Z(3))*(Z(1)!=Z(2))))
 print('class sq, class tri, unb',R(Z(0)==Z(1)),R((Z(0)==Z(1))*(Z(1)==Z(2))),R(V*((Z(2)!=Z(0))&(Z(2)!=Z(1)))))
 print('p-p2',p-R(V*E(2,3))**.5,'p2',R(V*E(2,3)),'var',R(V*E(2,3))-p**2)
 print('C5',R(V*E(1,2)*E(2,3)*E(3,4)*E(4,0)),'C6',R(V*E(1,2)*E(2,3)*E(3,4)*E(4,5)*E(5,0)))
 for i in range(1,5):
  print('star',i,R(np.product([E(0,j) for j in range(1,i+1)],axis=0) if False else np.prod([E(0,j) for j in range(1,i+1)],axis=0)))
for name in sys.argv[1:]:print(name);assess(np.load(name))

