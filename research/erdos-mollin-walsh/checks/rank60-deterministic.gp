default(parisizemax,1500000000);
read("ellcommon.gp");read("qfsolve.gp");read("ell.gp");
default_ell(2,1,1,1,20,0);setrand(26);
B=bnfinit(y^4+6*y^2-3,1);a=Mod(y,B.pol);h=(a^2+3)/2;A=60;n=4;b=a^3*A;
P=[1+a*n,1+h*a*n];X=1-a*n;Y=1-h*a*n;Q=[(X^3+4*b)/(3*X^2),Y*(X^3-8*b)/(3*h*X^3)];
E=ellinit([0,0,0,0,-b],B);if(!ellisoncurve(E,P)||!ellisoncurve(E,Q),error("point"));
R=bnfellrank(B,[0,0,0,0,-b],[P,Q],1,0);print("RANK OUTPUT: ",R[1]," ",R[2]);
