\\ Exact tests for primitive scalar detection at composite cycle lengths.
check(good, label) = if(!good, error(label));

power_polynomial(p, k) = polresultant(subst(p,x,y), x-y^k, y);

reciprocal_trace(p) = {
  my(deg=poldegree(p)/2, prev=2, curr=x, next, total=polcoef(p,deg));
  for(j=1,deg,
    total+=polcoef(p,deg+j)*curr;
    next=x*curr-prev;
    prev=curr;
    curr=next
  );
  total
};

\\ Return the top simultaneous p-adic precision and an integer realizing it.
scalar_precision(q, psi, p, total) = {
  my(common=gcd(Mod(1,p)*q,Mod(1,p)*psi), roots=polrootsmod(lift(common),p));
  my(best=0, residue=0, t, prec);
  for(i=1,#roots,
    t=lift(roots[i]);
    for(j=1,total,
      t+=p^j*lift(Mod(-subst(psi,x,t)/p^j,p)/Mod(subst(deriv(psi),x,t),p))
    );
    prec=min(total,valuation(subst(q,x,t),p));
    if(prec>best, best=prec; residue=t)
  );
  check(best>0,"split prime has no scalar trace");
  [best,residue]
};

{
  \\ The last input has a primitive period-56 trace of degree three modulo 47.
  my(polys=[x^2-3*x+1,x^4-x^3-x^2-x+1,x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1,x^6-3*x^3+1,
            x^6+9*x^5+32*x^4+42*x^3+32*x^2+9*x+1]);
  my(orders=[3,5,7,11], dyadics=[4,8,16], checks=0, splits=0, bads=0, collisions=0, odd_cases=0);
  for(k=1,#polys,
    my(h=polys[k], d=poldegree(h), q=reciprocal_trace(h));
    check(polisirreducible(h) && subst(h,x,-x)!=h,"invalid polynomial input");
    checks++;
    for(j=1,#orders,
      my(ell=orders[j], l=2*ell);
      if(k==5 && ell!=7,next);
      my(hl=power_polynomial(h,l));
      my(g=divrem(subst(hl,x,x^l),h), r=abs(polresultant(h,g[1])));
      check(g[2]==0 && r==l^d*abs(poldisc(hl)/poldisc(h)),"rotation resultant");
      checks++;
      if(!r, collisions++; next);
      for(aidx=1,#dyadics,
        my(u=dyadics[aidx], n=2*u*ell);
        if(k==5 && u!=4,next);
        my(phi=polcyclo(n), psi=reciprocal_trace(phi));
        my(s=abs(polresultant(h,phi)), fac=factor(s), bad=1, good=1, b=1, mark=Mod(0,1));
        my(r2u=abs((2*u)^d*poldisc(power_polynomial(h,2*u))/poldisc(h)));
        my(rell=abs(ell^d*poldisc(power_polynomial(h,ell))/poldisc(h)), even=1, weightedodd=1);
        check(phi==subst(polcyclo(ell),x,-x^u),"prime-times-dyadic mask");
        check(s==polresultant(q,psi)^2,"full and real norms");
        checks+=2;
        for(row=1,matsize(fac)[1],
          my(p=fac[row,1], v=fac[row,2], pv=p^v);
          if(n%p==0 || (p%n!=1 && p%n!=n-1),
            bad*=pv; bads++;
            if(n%p==0,even*=pv,
              my(ord=znorder(Mod(p,n)),f=ord);
              if(ord%2==0 && lift(Mod(p,n)^(ord/2))==n-1,f=ord/2);
              if(f%2==0,even*=pv,weightedodd*=p^(v*(f-1));odd_cases++)
            ),
            my(hit=scalar_precision(q,psi,p,v));
            check(v<=d*hit[1],"scalar multiplicity budget");
            good*=pv; b*=p^hit[1]; mark=chinese(mark,Mod(hit[2],p^hit[1]));
            checks++; splits++
          )
        );
        check(r%bad==0 && s==bad*good,"bad norm divisibility");
        check(r2u%even==0 && rell%weightedodd==0,"weighted rough-prime pair budget");
        checks++;
        check(b^d%good==0 && gcd(b,n)==1,"good norm divisibility");
        check(subst(q,x,lift(mark))%b==0 && subst(psi,x,lift(mark))%b==0,"common scalar modulus");
        checks+=3;
        if(b>1,
          my(t=lift(mark), v0=0, v1=1, v2, period=0, sumv=0);
          for(kstep=1,n,
            sumv=(sumv+v0)%b; v2=(t*v1-v0)%b; v0=v1; v1=v2;
            if(v0==0 && v1==1 && !period,period=kstep)
          );
          check(period==n && sumv==0,"word primitive and zero-sum"); checks++
        )
      )
    )
  );
  check(splits>8 && bads>4 && collisions>0 && odd_cases>0,"coverage of all cases");
  print(checks," exact identities passed, with ",splits," scalar primes, ",bads,
        " bad primes (",odd_cases," of odd real degree) and ",collisions," discarded torsion-collision case.")
}
