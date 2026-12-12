from exact import *
def pc(al,zn,H=H,S=S,T=T,la=la,r=r,b=b):
 M=b+2*S*H/3;L=b-S*(1+H/3); P=M-S*(H-1);tau=1/(1+la);v=T/la
 z=zn*tau*(1+1/v); D=tau*(la*r+M);y=tau*(la*r+P);g=D+y-1; eps=z-g
 A=tau*(1+v)*al if (2*zn>al+1/3-M) else tau*(al*(1+1/v)+(v-1/v)*zn)
 print('M %.3f P %.3f A %.4f z %.4f E %.4f r1 %.5f r2 %.5f'% (M,P,A,z,eps,A-2*eps,A+v*z-(1-D+eps)))
for al in [.25,.27,.29,.30,1/3]:
 for zn in [.0651,.09,.12,.1494]:pc(al,zn)
