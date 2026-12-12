from palette import *
import sys
def stare(x):
 R=lambda v:float(x@lin(v))
 p=R(E(0,1));T=(Z(0)==Z(2))&(Z(1)==Z(3))
 f=2*(Z(1)==Z(2))-1;g=2*(Z(3)==Z(4))-1
 q=f*E(0,1)*E(0,2)
 print('h',p/2-.12,'sq',.5*R(T*E(0,1)*E(2,3))-.04*p+3*.04**2,'sum ab h',.5*R(T*E(0,1))-.02*R(Z(0)!=Z(1)))
 print('V',R(q),'cV',R((Z(3)==Z(0))*q),'dV',R(q*E(0,3)),'d²V',R(q*E(0,3)*E(0,4)),'V²',R(q*E(0,3)*E(0,4)*g))
 print('t variance',R(q*E(0,3)*E(0,4)*g)/R(q),'mean diff^2/d^2',R(q*E(0,3)*E(0,4)*g)/R(q*E(0,3)*E(0,4)))
 return 
for name in sys.argv[1:]:print(name);stare(np.load(name))
