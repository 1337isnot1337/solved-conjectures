\\ Run with gp -fq verify_mixed_sign_mahler_sections.gp. All tests are exact.
require_value(ok,message) = if(!ok,error(message));

verify_mixed_section() = {
  my(P=x^20+x^19+x^18+x^17-sum(i=6,14,x^i)+x^3+x^2+x+1);
  my(T=y^10+y^9-9*y^8-8*y^7+27*y^6+20*y^5-31*y^4-17*y^3+12*y^2+4*y-1);
  require_value(P==x^10*subst(T,y,x+1/x),"trace polynomial");
  require_value(polisirreducible(P) && polisirreducible(T),"root and trace field degrees");
  require_value(polsturm(T,[-2,2])==8,"eight circle pairs");
  require_value(polsturm(P)==4 && polsturm(P,[-1180/1000,-1179/1000])==1 && polsturm(P,[1062/1000,1063/1000])==1,"isolated real exterior roots");
  require_value((1180/1000)*(1063/1000)<126/100 && 108*26/100<29,"cutoff for possible prime divisors");
  my(witnesses=[[3,97,21],[5,41,22],[7,29,8],[11,89,13],[13,53,6],[17,239,96],[19,191,27],[23,277,176]]);
  require_value(vector(#witnesses,i,witnesses[i][1])==select(n->n%2,primes([2,28])),"all candidate odd primes covered");
  for(i=1,#witnesses,
    my(w=witnesses[i],p=w[1],q=w[2],a=Mod(w[3],q));
    require_value(isprime(q) && (q-1)%p==0,"residue field");
    require_value(subst(P,x,a)==0 && subst(deriv(P,x),x,a)!=0,"Hensel root");
    require_value(a^((q-1)/p)!=1,"nonpower in the residue field");
  );
  my(factors=factormod(T,17));
  require_value(poldisc(T)%17!=0 && matsize(factors)==[2,2],"unramified factorization");
  require_value(Set(vector(2,i,poldegree(factors[i,1])))==[1,9],"nine-cycle fixing one trace");
  my(root_poly=subst(P,x,y));
  my(ordered=polresultant(root_poly,y^20*subst(P,x,-x/y),y));
  my(diagonal=polresultant(root_poly,x+y^2,y),target);
  require_value(issquare(ordered/((x+1)^20*diagonal),&target),"unordered products after inverse and diagonal pairs");
  require_value(poldegree(target)==180 && polisirreducible(target),"minimal polynomial of the measure");
  require_value(polsturm(target)==4 && polsturm(target,[-oo,0])==0,"four positive real target conjugates");
  require_value(polsturm(target,[1253635565708/10^12,1253635565710/10^12])==1,"exact isolation of the measure");
  print("Degree-20 seed, eight circle pairs, and nine-cycle certified. The measure has degree 180 and four positive real conjugates. All eight odd-prime power obstructions verified.");
};
iferr(verify_mixed_section(),err,print(err);quit(1));
