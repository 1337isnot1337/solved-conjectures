\\ Frobenius comparisons and reciprocal trace remainders in different signatures.
check(ok, msg) = if(!ok, error(msg));
adams(f,p) = polresultant(f,z-y^p,y);
frobenius(f,p) = subst(subst(f,y,z),x,x^p);

{
my(samples=[(x+1)*y^2+(x^2+1)*y+2-x,(2*x+1)*y^3+(x+1)*y^2-y+x^2+3]);
for(i=1,#samples,
  my(f=samples[i], s=poldegree(f,y));
  forprime(p=2,11,
    my(A=adams(f,p), B=frobenius(f,p), R=polresultant(A,B,z));
    check(lift(Mod(A-B,p))==0,"fiber characteristic polynomials modulo the prime");
    check(R!=0 && content(R)%p^s==0,"resultant contains one prime per fiber root");
  );
);
forprime(p=2,11,
  my(f=y^2-x);
  check(polresultant(adams(f,p),frobenius(f,p),z)==0,"invariant monomial equation");
  check((y^(2*p)-x^p)%(y^2-x)==0,"invariant polynomial divides its power substitution");
);
}

tracepower(n,u) = {my(a=2,b=u,c);if(n==0,return(a));for(j=2,n,c=u*b-a;a=b;b=c);return(b);}
{
my(traces=[x^5+x^4-5*x^3-5*x^2+4*x+3, x^2+1, x^2-11]);
for(i=1,#traces,
  my(Q=traces[i],d=poldegree(Q),P=Pol(x^d*subst(Q,x,x+1/x)),u=Mod(x,Q));
  check(polisirreducible(P),"irreducible reciprocal input");
  forprime(N=d^3+1,2*d^3,
    my(C=lift(tracepower(N,u)),B=subst(C,x,x+1/x),S=Pol(x^(2*N)-x^N*B+1));
    check(poldegree(C)>=1 && poldegree(C)<d,"nonconstant canonical middle block");
    check(polrecip(S)==S && S%P==0,"full reciprocal section contains prescribed factor");
    check(subst(B,x,1/x)==B,"symmetric Laurent middle block");
    for(j=1,d-1,check(C!=tracepower(j,x) && C!=-tracepower(j,x),"absolute irreducibility harmonic test"));
    check(poldegree(minpoly(Mod(x,P)^N))==2*d,"prime powering preserves the field");
  );
);
}
\\ Barycentric coefficients in three reciprocal bands and the monic Eisenstein repair.
{
for(b=4,6,
  my(N=2^b,n=N-1,w=b-2,m=2*w+2);
  my(E=concat([vector(w+1,j,j-1),[n],vector(w+1,j,2*n-w+j-1)]));
  my(c=vector(#E,j,1/prod(l=1,#E,if(l==j,1,E[j]-E[l]))));
  my(A=sum(j=1,w+1,c[j]*x^E[j]), F=A+c[w+2]*y+subst(A,x,1/x)*y^2);
  my(G=sum(j=1,#E,c[j]*x^E[j]),D=denominator(c));
  check(polrecip(G)==G && subst(F,y,x^n)==G,"three reciprocal barycentric bands");
  check(valuation(subst(G,x,x+1),x)==m,"maximal multiplicity at one");
  check(abs(c[w+2])>=n^(-m),"middle coefficient controls the sublevel normalization");
  my(section=x^(2*N)+1+4*D*x*G, curve=y^2+1+4*D*x*subst(F,y,y/x));
  check(section==subst(curve,y,x^N) && polrecip(section)==section,"shifted quadratic section");
  check(subst(section,x,1)==2 && lift(Mod(subst(section,x,x+1),2))==x^(2*N),"shift is Eisenstein");
  check(polisirreducible(section),"monic reciprocal example is irreducible");
);
}
\\ Exclusion of prescribed small factors on a single congruence class of exponents.
{
my(Q=x^2-2*x-1,P=Pol(x^2*subst(Q,x,x+1/x)),J=(x^2-1)*(x^2+1)*(x^4-9*x^2+1));
my(q=5,N=2+q^12-1,h=2*x-1,w=Mod(x,Mod(1,q)*J),v=Mod(x,Mod(1,q)*P));
check(polresultant(P,J)%q!=0 && poldisc(Q)%q!=0,"separating prime for the test factors");
check(v^N==v^2 && w^N==w^2,"finite-field progression at both sets of roots");
check(v^N+v^(-N)==subst(h,x,v+1/v),"canonical remainder on the separating progression");
check(w^(2*N)-w^N*subst(h,x,w+1/w)+1==subst(P,x,w),"section agrees with the seed on test factors");
my(T=14,D=4,modulus=2^T,step=2^(T-1)*prod(j=0,D-1,2^D-2^j));
my(v2=Mod(x,Mod(1,modulus)*P), exponent=2+step);
check(v2^exponent+v2^(-exponent)==subst(h,x,v2+1/v2),"trace remainders agree modulo a power of two");
my(candidates=[x-1,x+1,x^2+1,x^4-9*x^2+1]);
for(j=1,#candidates,
  my(w2=Mod(x,Mod(1,modulus)*candidates[j]));
  check(w2^step==1,"common matrix exponent covers the candidate degree");
  check(w2^(2*exponent)-w2^exponent*subst(h,x,w2+1/w2)+1==subst(P,x,w2),"section value modulo a power of two");
);
}
print("Verified Frobenius resultants, canonical sections, factor exclusion and the sharp three-block construction.");
