\\ Run with gp -fq verify_degree_eighteen_trace_length.gp.
require_value(condition, message) = if(!condition, error(message));

verify_length() = {
  my(P=x^18+x^17+x^16-x^13-x^11-x^9-x^7-x^5+x^2+x+1);
  my(T=y^9+y^8-8*y^7-8*y^6+20*y^5+19*y^4-16*y^3-13*y^2+2*y+1);
  require_value(P==x^9*subst(T,y,x+x^-1),"reciprocal trace identity");
  require_value(polisirreducible(P) && polisirreducible(T),"irreducibility");
  require_value(polsturm(T)==7 && polsturm(T,[-2,2])==7,"seven real traces");
  require_value(subst(T,y,-2)*subst(T,y,2)!=0,"trace endpoints");
  require_value(polsturm(P)==0,"no real roots of the reciprocal polynomial");
  my(factors=factormod(T,29));
  require_value(Vec(factors[,2])==[1,1],"squarefree reduction at 29");
  require_value(vecsort(apply(poldegree,Vec(factors[,1])))==[1,8],"cycle degrees");

  \\ Remove the diagonal products and count each unordered pair once.
  my(F=subst(P,x,y),ordered=polresultant(F,y^18*subst(P,x,x/y),y));
  my(diagonal=polresultant(F,x-y^2,y),unordered);
  require_value(issquare(ordered/diagonal,&unordered),"unordered pair products");
  my(distinct=unordered/gcd(unordered,deriv(unordered)));
  require_value(poldegree(distinct)==145,"number of distinct products");
  my(lower=12013961862345/10^13,upper=12013961862355/10^13);
  require_value(subst(distinct,x,lower)*subst(distinct,x,upper)!=0,"interval endpoints");
  require_value(polsturm(distinct,[lower,upper])==1,"isolating interval");
  require_value(polsturm(distinct,[upper,+oo])==0,"largest positive product");
  print("Degree-eighteen trace signature, cycle type and Mahler interval verified.");
};

iferr(verify_length(),err,print(err);quit(1));
