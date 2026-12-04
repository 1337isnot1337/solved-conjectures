\\ Check short cyclic relations, confluent determinants, ramified norms and torsion packets.
check(ok,msg) = if(!ok,error(msg));

short_relation(n,j) = {
  my(k=sqrtint(n)+1);
  for(a=1,k,for(b=1,k,
    if((a-b*j)%n==0 || (a+b*j)%n==0,return([a,b]))
  ));
  error("no short relation")
};

power_polynomial(f,a) = polresultant(subst(f,x,y),x-y^a,y);

{
  my(tested=0, composite_equal=0);
  for(n=3,150,for(j=1,n-1,if(gcd(j,n)==1,
    my(ab=short_relation(n,j));
    check(ab[1]^2 <= (sqrtint(n)+1)^2 && ab[2]<=sqrtint(n)+1,"coefficient limit");
    if(ab[1]==ab[2] && j!=1 && j!=n-1,
      check(!isprime(n),"equal exponents at distinct prime-order traces");
      composite_equal++
    );
    tested++
  )));
  check(composite_equal>0,"equality at composite orders must be covered");
  print(tested," short relations passed, including ",composite_equal," equal-exponent composite cases.")
}

{
  my(nodes=[1,1,2,2,3,4,5,6], r=[0,1,0,1,0,0,0,0], n=#nodes);
  my(matrix_rows=matrix(n,n,i,j,if(j-1<r[i],0,binomial(j-1,r[i])*nodes[i]^(j-1-r[i]))));
  my(within=(2-1)^4*prod(i=5,8,prod(j=i+1,8,nodes[j]-nodes[i])));
  my(cross=prod(i=1,4,prod(j=5,8,nodes[j]-nodes[i])));
  check(abs(matdet(matrix_rows))==abs(within*cross),"confluent cross factors");
  my(f=x^4-4*x^2+1, power, rad, multiplicity, cumulative=0);
  check(polisirreducible(f),"input used in the power multiplicity check");
  for(a=1,15,
    power=power_polynomial(f,a);
    rad=power/gcd(power,deriv(power));
    multiplicity=poldegree(power)/poldegree(rad);
    check(multiplicity==gcd(a,2),"power fiber size");
    cumulative+=multiplicity;
    for(b=1,a-1,check(polresultant(power,power_polynomial(f,b))!=0,"different-height powers"))
  );
  check(cumulative <= 2*15*sqrtint(poldegree(f)),"power multiplicity sum");
  my(g=x^2-7*x+1);
  for(k=1,2,check(valuation(polresultant(g,polcyclo(5*11^k)),11)==2,"ramified cost per input root"));
  print("Confluent determinant, repeated powers, and ramified norms passed.")
}

{
  my(l=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1, h, c, g, comparisons=0);
  check(polisirreducible(l) && subst(l,x,17)%23==0 && subst(deriv(l),x,17)%23==3 &&
        kronecker(17,23)==-1,"Lehmer nonsquare certificate");
  h=subst(l,x,x^2);
  check(polisirreducible(h),"irreducible square substitution");
  check(abs(polresultant(h,polcyclo(28)))==13^4,"period-28 norm");
  check(13%28!=1 && 13%28!=27,"period-28 scalar modulus is one");
  for(s=2,8,
    h=subst(l,x,x^s);
    for(n=2*s+1,56,
      g=gcd(n,s); c=eulerphi(n)/eulerphi(n/g);
      check(abs(polresultant(h,polcyclo(n)))==abs(polresultant(l,polcyclo(n/g)))^c,"primitive fiber norm");
      comparisons++
    )
  );
  print(comparisons," exact primitive fiber norms passed. Period 28 has full norm 13^4 and no scalar prime.")
}
