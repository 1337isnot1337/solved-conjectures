\\ Exact checks of simultaneous local norms at distinct squarefree semiprimes.
check(test, label) = if(!test, error(label));

trace_polynomial(rec) = {
  my(e=poldegree(rec)/2, u=2, v=x, w, out=polcoef(rec,e));
  for(j=1,e, out+=polcoef(rec,e+j)*v; w=x*v-u; u=v; v=w);
  out
};

lift_trace(pol) = {
  my(e=poldegree(pol));
  sum(j=0,e, polcoef(pol,j)*x^(e-j)*(1+x^2)^j)
};

binary_irreducible_trace(e) = {
  for(mask=0,2^e-1,
    my(t=x^e+sum(j=0,e-1,bittest(mask,j)*x^j));
    if(polisirreducible(Mod(1,2)*lift_trace(t)),return(t))
  );
  error("no binary irreducible reciprocal lift")
};

\\ Force q into both norms while choosing an irreducible reciprocal lift mod 2.
joint_test(q, shared, ell1, ell2) = {
  my(orders=[shared*ell1,shared*ell2], part=Mod(1,q), f1, f2);
  f1=factor(Mod(1,q)*trace_polynomial(polcyclo(orders[1])))[1,1];
  f2=factor(Mod(1,q)*trace_polynomial(polcyclo(orders[2])))[1,1];
  check(f1!=f2,"distinct trace blocks");
  part=lift(f1*f2);
  my(e=poldegree(part), mod2=binary_irreducible_trace(e), t=x^e, h, hp, budget, used=0);
  for(j=0,e-1,
    t+=x^j*lift(chinese(Mod(polcoef(part,j),q),Mod(polcoef(mod2,j),2)))
  );
  h=lift_trace(t);
  check(polisirreducible(h) && polrecip(h)==h,"irreducible reciprocal input");
  hp=polresultant(subst(h,x,y),x-y^shared,y);
  budget=shared^poldegree(h)*abs(poldisc(hp)/poldisc(h));
  check(budget>0 && denominator(budget)==1,"nonzero integral rotation budget");
  for(j=1,2,
    my(full=abs(polresultant(h,polcyclo(orders[j]))), depth=valuation(full,q));
    check(depth>0,"each length consumes a positive budget");
    used+=depth
  );
  check(used<=valuation(budget,q),"shared q-adic norm budget");
  [poldegree(h),q,used,valuation(budget,q)]
};

{
  my(primes=[3,7,11,19,23,31,43], orders=List(), checked=0);
  for(i=1,#primes-1,for(j=i+1,#primes,
    if(gcd(primes[i]-1,primes[j]-1)==2,listput(orders,primes[i]*primes[j]))
  ));
  forprime(q=2,47,
    for(i=1,#orders-1,for(j=i+1,#orders,
      check(poldegree(gcd(Mod(1,q)*polcyclo(orders[i]),Mod(1,q)*polcyclo(orders[j])))==0,"local comaximality");
      checked++
    ))
  );
  my(a=joint_test(617,3,7,11), b=joint_test(3,3,7,11));
  print(checked," CRT comparisons passed on ",#orders," semiprimes.");
  print("Unramified and ramified shared budgets [degree, prime, cumulative valuation, bound]: ",a,", ",b);
}

{
  my(q=43, t=(x-33)^2-2*43^2, h=lift_trace(t), a=Mod(0,q), z=znprimroot(q)^2);
  a=z+1/z;
  check(polisirreducible(h) && znorder(z)==21 && a==33,"primitive scalar index example");
  check(kronecker(2,q)==-1 && subst(t,x,a)==0,"inert trace field with nonmaximal order");
  my(cost=valuation(polresultant(h,polcyclo(21)),q), bound=2*valuation(poldisc(t),q));
  check(cost==4 && cost==bound,"exact discriminant charge");
  print("Inert trace field index example attains discriminant budget ",cost,".");
}
