default(parisizemax,500000000);
quintic(n)={my(f=factor(n^3-n),D=prod(i=1,matsize(f)[1],f[i,1]^(f[i,2]%2)),E=ellinit([-D^2,0]),yy=Mod(x,x^2-(y^3-D^2*y)),R=[y,yy],z=lift(elladd(E,ellmul(E,R,2),[-y,I*yy])[1]),rat=polcoeff(z,0,x),pol=numerator(subst(rat,y,rat)-D*n),v=Vec(pol),H=nfinit(y^2+1),j=Mod(y,H.pol),pf=Pol(vector(#v,k,real(v[k])+j*imag(v[k]))),lc=pollead(pf),mon=lc^4*subst(pf,x,x/lc),ff=polresultant(liftall(mon),y^2+1,y));print(n," over Q d=",poldegree(ff)," exponent ",valuation(nfdisc([ff,[5]]),5))};
quintic(4);quintic(24);
