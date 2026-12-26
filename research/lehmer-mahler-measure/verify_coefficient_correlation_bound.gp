\\ Run with gp -fq verify_coefficient_correlation_bound.gp.
default(realprecision, 80);
check(ok, message) = if(!ok, error(message));

total_height(pol) = {
  my(roots = polroots(pol));
  return(sum(i = 1, #roots, log(max(1,abs(roots[i])))));
};

test_power(pol, k) = {
  my(d = poldegree(pol), beta_pol = minpoly(Mod(x,pol)^k,y));
  my(b = poldegree(beta_pol), beta = Mod(y,beta_pol));
  my(fibre = gcd(pol,x^k-beta));
  fibre /= pollead(fibre);
  check(poldegree(fibre) == d/b,"degree of the fibre");
  my(eta = (-1)^(d/b)*polcoef(fibre,0));
  check(eta^k == beta^(d/b),"relative-norm identity");
  my(h = total_height(pol), eta_pol = minpoly(eta,z));
  check(total_height(eta_pol) <= h+1e-55,"norm measure");
  my(roots = polroots(pol), powered = polroots(beta_pol));
  my(a = sum(i=1,d,(roots[i]/abs(roots[i]))^k)/d);
  my(c = sum(i=1,b,powered[i]/abs(powered[i]))/b);
  check(abs(a-c)<1e-55,"distinct powers with equal fibres");
  my(v = k*h/d);
  check(abs(c)<=sqrt(exp(1/b)*(2*v+(log(2*b)+1/2)/b))+2*v,"one angular coefficient");
  return(b<d);
};

test_relations(pol) = {
  my(q = pol*(1+2*x-x^3), roots = polroots(pol));
  my(n = #roots, e = poldegree(q), h = total_height(pol));
  my(l1 = sum(a=0,e,abs(polcoef(q,a))));
  for(j=0,e,
    my(error_sum = sum(i=1,n, (roots[i]/abs(roots[i]))^(-j)*subst(q,x,roots[i]/abs(roots[i]))));
    check(abs(error_sum)/n <= 2*e*h*l1/n+1e-55,"radial row comparison");
  );
  my(r = pol*(1-x^3), degree_cap = max(e,poldegree(r)));
  my(aut = sum(k=-degree_cap,degree_cap,
    x^(k+degree_cap)*sum(a=max(0,-k),min(degree_cap,degree_cap-k),
      polcoef(q,a+k)*polcoef(q,a)+polcoef(r,a+k)*polcoef(r,a))));
  check(aut == x^degree_cap*(q*subst(q,x,1/x)+r*subst(r,x,1/x)),"pooled autocorrelation");
  check(aut%pol==0 && polcoef(aut,degree_cap)>0,"common factor and positive central coefficient");
  return(e+1);
};

test_complementary_pair(pol, stages) = {
  my(left=1,right=1);
  for(j=0,stages-1,
    my(shifted=x^(2^j)*right);
    [left,right]=[left+shifted,left-shifted];
  );
  my(q=pol*left,r=pol*right);
  check(q*subst(q,x,1/x)+r*subst(r,x,1/x) == 2^(stages+1)*pol*subst(pol,x,1/x),
        "complementary multipliers preserve normalized correlations");
};

run() = {
  my(lehmer = x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1);
  my(inputs = [lehmer, x^4-x^2-1, x^3-x-1, x^6-x^3-1]);
  my(tests = 0, drops = 0, rows = 0);
  for(i=1,#inputs,
    my(p = inputs[i]);
    check(polisirreducible(p),"test polynomial must be irreducible");
    for(k=1,9, drops+=test_power(p,k); tests++);
    rows+=test_relations(p);
    test_complementary_pair(p,5);
  );
  check(drops>0,"degree-drop coverage");
  print(tests," relative norms and angular moments (",drops," degree drops)");
  print(rows," coefficient comparisons and ",#inputs," pooled complementary pairs");
};
iferr(run(), failure, {print(failure);quit(1)});
quit(0);
