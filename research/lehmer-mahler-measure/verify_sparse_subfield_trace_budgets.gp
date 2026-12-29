\\ Algebraic degree, real-place counts, and literal trace descent.
require(test, message) = if(!test, error(message));
cheb(m, t) = 2*polchebyshev(m,1,t/2);
native(t) = t^2-t-3;
tracepoly(m) = native(cheb(m,x));
trace_lift(Q) = simplify(x^poldegree(Q)*subst(Q,x,x+1/x));

check_factor(m) = {
  my(Q=tracepoly(m), P=trace_lift(Q), normbase=native(x));
  require(polisirreducible(Q) && polisirreducible(P),"native trace and lift irreducible");
  require(poldegree(Q)==2*m && poldegree(P)==4*m,"native degrees");
  require(P==subst(trace_lift(normbase),x,x^m),"powered lift identity");
  require(polsturm(Q)==m+1,"nonreal deficit");
  require(polsturm(Q,[-2,2])==m,"compact trace count");
  require(minpoly(Mod(cheb(m,x),Q),y)==subst(normbase,x,y),"base trace recovery");
  Q
};

check_compositum(a,b) = {
  my(m=a*b, Q=check_factor(m), A=check_factor(a), B=check_factor(b));
  my(u=Mod(cheb(b,x),Q), v=Mod(cheb(a,x),Q));
  require(minpoly(u,y)==subst(A,x,y) && minpoly(v,y)==subst(B,x,y),"factor fields");
  require(cheb(a,u)==cheb(b,v),"intersection contains the indicated base");
  require(gcd(poldegree(A),poldegree(B))==2,"no larger intersection");
  require(poldegree(minpoly(u+2*v,y))==poldegree(Q),"actual compositum generator");
  print("m=",m,", relative degrees ",a," and ",b,", compositum degree ",poldegree(Q),", nonreal embeddings ",poldegree(Q)-polsturm(Q),", real-place surplus 1");
};

check_compositum(3,5);
check_compositum(3,7);

{
  my(Q=x^4-6*x^2+7, t=Mod(x,Q), z=t^2-2);
  require(polisirreducible(Q) && polsturm(Q)==4,"totally real quadratic tower");
  require(polsturm(Q,[-2,2])==2,"noncompact trace input");
  require(minpoly(z,y)==y^2-2*y-1,"squared trace descends to the intermediate field");
  require(polisirreducible(trace_lift(x^2-2*x-1)),"rank-two sine lifts");
  print("Totally real tower: degrees 4 to 2 after one square, two expanding trace signs become one.");
}

{
  my(Q=x^5+x^4-5*x^3-5*x^2+4*x+3, P=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1);
  require(trace_lift(Q)==P && polisirreducible(P),"Lehmer trace generator");
  require(polgalois(Q)[1]==120 && !issquare(poldisc(Q)),"full S5 and nontrivial sign field");
  require(polsturm(Q,[-2,2])==4 && subst(Q,x,2)<0,"Salem signature");
  print("Lehmer trace: S5, arbitrary step 5, normal steps 2 and 60.");
}
