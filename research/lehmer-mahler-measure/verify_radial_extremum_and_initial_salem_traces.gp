\\ Exact arithmetic examples for the regular-star and initial-trace formulas.
check(ok, message) = if(!ok, error(message));
cheb(n, z) = {my(a=1, b=z, c); if(!n,return(a)); for(i=2,n,c=2*z*b-a;a=b;b=c);return(b);}

\\ If cosh(v)=(y+1/y)/2, the one-ray extension has length cosh(nv)^(2/n).
{
for(n=1,20,
  my(y=(n+4)/(n+2), vcos=(y+1/y)/2, lifted=(y^n+y^(-n))/2);
  check(cheb(n,vcos)==lifted,"Chebyshev inverse for one long ray");
);
}
\\ On two opposite rays the capacity is exactly (R+1)/4.
check((cheb(2,x)+1)/4==x^2/2,"two opposite rays give the interval capacity");

p=x^8-8*x^6+20*x^4-16*x^2+2-(32/81)*(x^2+x-1)^2;
S=x^8*subst(p,x,x+1/x);
check(denominator(Vec(S))==81 && pollead(S)==1,"only the prime three is missing");
check(valuation(polcoef(p,0),2)==1 && lift(Mod(p,2))==x^8,"Eisenstein at two");
check(polisirreducible(S) && polrecip(S)==S,"irreducible reciprocal lift");
check(polsturm(p)==8 && polsturm(p,[-2,2])==7,"one split pair");
check(polsturm(p,[-1,1])>0,"compact label bounding the chord");
check(polsturm(p,[2,3])==1,"positive split trace");
check(polcoef(S,12)!=0 && vector(3,j,polcoef(S,16-j))==[0,0,0],"three vanished coefficients");
{
my(a=1361/1000, R=24/7);
check(subst(S,x,a)<0 && a^4>R,"real ray exceeds 24/7");
check(R^2+R+1>16 && R^2>4,"chord and all higher powers certify capacity");
}

\\ The compact Toeplitz Gram for zero traces has the claimed rank-two defect.
{
my(k=4,r=3/2,n=24,u=vector(k+1,i,r^(i-1))~,v=vector(k+1,i,r^(1-i))~);
my(B=u*v~+v*u~, D=(r^(k+1)-r^(-k-1))/(r-1/r));
check(charpoly(B)==x^(k-1)*((x-(k+1))^2-D^2),"Gram correction eigenvalues");
check(n>k+1+D,"Gram positive on the sample");
}
\\ The finite test uses normalization by m at the denominator prime.
{
my(samples=[S,x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1,x^6+x^3/3+1]);
for(i=1,#samples,
  my(f=samples[i], d=poldegree(f)/2, u=Mod(x,f), v=vector(d,m,trace(u^m)));
  my(ok=1);
  for(m=1,d,
    my(g=v[m]-if(m%3==0,v[m/3],0));
    if(g && valuation(g,3)<valuation(m,3),ok=0);
  );
  check(ok==(denominator(Vec(f))==1),"finite reciprocal trace congruences");
);
}
\\ Reduce the reciprocal polynomial modulo its own equation to compute the power traces.
lifttrace(Q) = {my(n=poldegree(Q)); return(Pol(x^n*subst(Q,x,x+1/x)));}
vcheb(n) = {my(a=1,b=x,c); if(!n,return(a)); for(j=2,n,c=x*b-a;a=b;b=c);return(b);}

\\ The example with d=5 and r=4 has its first denominator in trace twelve.
{
my(d=5, q=2, ell=3, L=16, Q0=x*(x^4-4*x^2+3/2), A=0);
for(j=0,d-1,
  my(target=if(j==0,ell,0), aj=(target-polcoef(Q0,j))/q^L);
  A+=lift(Mod(aj,ell^2))*x^j;
);
my(Q=Q0+q^L*A-100*q^L*ell^2*vcheb(d-1), F=lifttrace(Q));
check(denominator(Vec(F))==2 && polisirreducible(F),"sharp reciprocal trace example");
check(polsturm(Q,[-2,2])==d-1 && polsturm(Q,[2,+oo])==1,"sharp example split signature");
my(u=Mod(x,F));
for(j=1,12,check((denominator(trace(u^j))==1)==(j<12),"first denominator at twelve"));
}

\\ Only the middle reciprocal coefficient changes in the near-one perturbations.
{
for(d=2,8,
  my(H=(x-2)*vcheb(d-1), F0=lifttrace(H), base=Mod(x,F0));
  check((x+1)*F0==(x-1)*(x^(2*d)-1),"cyclotomic template with a central perturbation");
  for(j=1,d-1,check(trace(base^j)==1-(-1)^j,"degree-independent parity trace"));
  if(d<=3,check(polisirreducible(lifttrace(H-1)) && polsturm(H-1,[-2,2])==d-1,"surviving one-pair degree"));
  if(d==4 || d==5,check(subst(H,x,1)==1,"only candidate has a linear trace factor"));
  if(d>=6,check(polsturm(H-1)<d,"integral central shift loses total reality"));
  forprime(q=2,5,
    my(a=2*d+1, Q=H-1/q^a, F=lifttrace(Q), u=Mod(x,F));
    check(polisirreducible(F) && denominator(Vec(F))==q^a,"irreducible perturbation");
    check(polsturm(Q,[-2,2])==d-1 && polsturm(Q,[2,+oo])==1,"near-one split signature");
    for(j=1,d-1,check(trace(u^j)==trace(base^j),"same cyclotomic power sum"));
    check(trace(u^d)-trace(base^d)==d/q^a,"first denominator at the middle coefficient");
  );
);
}
print("Verified the radial normalization, the Gram formula, and the reciprocal integrality cutoffs.");
