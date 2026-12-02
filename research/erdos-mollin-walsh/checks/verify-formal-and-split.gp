test(p)={my(E=ellinit([-1,0]),q=if(p%4==1,p,p^2),t=ellformallog(E,q+3,x),ef=serreverse(t),s=subst(ef,x,p*t));if(polcoeff(s,1)!=p || valuation(polcoeff(s,q),p)!=0,error("height",p));for(i=1,q-1,if(valuation(polcoeff(s,i),p)<1,error("torsion",p,i)));print("formal height checked p=",p," q=",q)};
for(i=1,6,test([3,5,7,11,13,17][i]));
quintic(n)={my(f=factor(n^3-n),D=prod(i=1,matsize(f)[1],f[i,1]^(f[i,2]%2)),E=ellinit([-D^2,0]),yy=Mod(x,x^2-(y^3-D^2*y)),R=[y,yy],z=lift(elladd(E,ellmul(E,R,2),[-y,I*yy])[1]),pol=numerator(polcoeff(z,0,x)-D*n),v=Vec(pol),H=nfinit(y^2+1),j=Mod(y,H.pol),pf=Pol(vector(#v,k,real(v[k])+j*imag(v[k]))),lc=pollead(pf),mon=lc^4*subst(pf,x,x/lc),dd=rnfdisc(H,mon)[1],pr=idealprimedec(H,5));print("n=",n," deg=",poldegree(pf)," discr exponents at 5: ",vector(#pr,k,idealval(H,dd,pr[k])))};
quintic(4);quintic(24);
quintic(124);quintic(624);
