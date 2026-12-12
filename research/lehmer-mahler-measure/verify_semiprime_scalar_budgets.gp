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

\\ Construct actual depth-one q-adic roots, with a prescribed irreducible lift at 2.
depth_one_trace(q, orders, exponents) = {
  my(modulus=q^2, trace=Mod(1,modulus));
  for(i=1,#orders,
    my(z=znprimroot(q^2)^(q*(q-1)/orders[i]));
    check(znorder(z)==orders[i],"primitive q-adic reduction");
    for(j=1,#exponents[i],
      my(w=z^exponents[i][j], t=w+1/w);
      check(znorder(w)==orders[i],"primitive tested exponent");
      trace*=x-t-q
    )
  );
  my(e=poldegree(trace), m2=binary_irreducible_trace(e), out=x^e);
  for(j=0,e-1,
    out+=x^j*lift(chinese(polcoef(trace,j),Mod(polcoef(m2,j),2)))
  );
  my(h=lift_trace(out));
  check(polisirreducible(h),"global reciprocal lift");
  h
};

rotation_v(h,k,q) = {
  my(hp=polresultant(subst(h,x,y),x-y^k,y));
  valuation(k^poldegree(h)*poldisc(hp)/poldisc(h),q)
};

{
  my(p=7,ell=11,q=463,n=p*ell, h=depth_one_trace(q,[n],[[1,2,3]]));
  my(full=valuation(polresultant(h,polcyclo(n)),q));
  check(full==p-1,"matching-size local norm");
  check(rotation_v(h,p,q)==0 && rotation_v(h,ell,q)==0,"both rotation budgets are units");
  my(psi=trace_polynomial(polcyclo(n)), trace=trace_polynomial(h), z=znprimroot(q^2)^(q*(q-1)/n));
  my(kmax=0);
  for(j=1,n\2,if(gcd(j,n)==1,
    my(w=z^j, v=valuation(lift(subst(trace,x,w+1/w)),q));
    kmax=max(kmax,v)
  ));
  check(kmax==1,"one-digit maximum over all primitive traces");
  my(pooled=depth_one_trace(q,[21,33],[[1,8],[1,23]]));
  my(r=rotation_v(pooled,3,q), spent=0);
  for(i=1,2,
    my(mask=[21,33][i], e=valuation(polresultant(pooled,polcyclo(mask)),q));
    check(e==4,"full log at both colliding orders");
    spent+=e-2
  );
  check(spent==4 && spent<=r,"aggregate compression charge");
  print("Projection matching attained ",full," against scalar precision ",kmax,
        "; cross-period compression spent ",spent," of shared rotation valuation ",r,".");
}
