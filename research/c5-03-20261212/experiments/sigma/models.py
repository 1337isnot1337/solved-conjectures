from math import *
for t in [.695,.700,.702,.704,.705,.706,.707,.708]:
 a=-log(t); b=.26335-a/2
 z2=t+t*t; z4=z2+t**4
 p=t/z2; h=t/z4; j=t*t/z4; k=t**3/z4; r=t**4/z4
 I2=-log(1-p)-2*log(p)
 I4=-log(1-h)-2*log(1-j)-2*log(1-k)-4*log(1-r)
 dm2=log(z2)-2*b;dm4=log(z4)-4*b
 ex2=p+2*(1-p);ex4=h+2*j+2*k+4*r
 print('t',t,'needs',round(dm2*10,5),round(dm4*10,5),'I2,I4',round(I2,4),round(I4,4),'gains',round(-log(1-p*exp(-I2)),4),round(-log(1-(h-k)*(3-ex4)),4),'inputs',round(ex2,4),round(ex4,4))
