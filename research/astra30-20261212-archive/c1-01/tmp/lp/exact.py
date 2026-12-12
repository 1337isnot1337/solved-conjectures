from model import *
from numpy.polynomial import Polynomial as Pol
Y=ystar
w=Pol([0.,1.])
W=2*(w-1)**2
rstar=4*(w-1)**2*((6-4*Y)*w-(Y-1)**2)-w**2+2*Y*w+4*(Y-2)
L=rstar.deriv().roots()[-1]
U=2+1/L;V=1+2/L;W=2*(L-1)**2;F=2+(Y-1)/L
D=4*U*W-V**2
a=(2*W*F-V)/D;c=(2*U-V*F)/D
x=c*L;s=x-c;t=a+c
da=Y-2*t;dp=a+x;dx=t-s
# derive masses w=az/x+2(u-z)
z=da+dp-1;v=(2-dp-Y)/2
w=dp*z/x+2*v
m=np.array([a,1-a-x-w,x,w])
W=np.array([[0,1,z/x,1],[1,0,1,0],[z/x,1,0,0],[1,0,0,c/w]])
p=np.linalg.solve(W,np.ones(4));r=1/sum(p);p*=r;deg=W@m;tau=(r-.5)/(r-u);nu=p+(m-p)/tau;q=W@nu;b=q@nu
la=(1-tau)/tau;T=nu[2]/p[2]
S=q[1]-q[3];H=(q[0]-q[3])/S
par=dict(H=H,s=S,b=b,r=r,la=la,T=T)
if __name__=='__main__':
 print(par,q,p,nu)
 prob=mk(**par,f=grid(H,pure=True))
 show(prob,lambda a,b,c:[(a[-1],1)],True)
 print('with anchor')
 an={3:(p[0],nu[0]),0:(p[2],nu[2])}
 prob=mk(**par,f=grid(H,pure=True),anchor=an)
 show(prob,0,True)
