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

\\ Return maximal precision, a realizing residue, and the sum over all lifts.
scalar_precision(q, psi, p, total) = {
  my(common=gcd(Mod(1,p)*q,Mod(1,p)*psi), roots=polrootsmod(lift(common),p));
  my(best=0, residue=0, total_depth=0, t, prec);
  for(i=1,#roots,
    t=lift(roots[i]);
    for(j=1,total,
      t+=p^j*lift(Mod(-subst(psi,x,t)/p^j,p)/Mod(subst(deriv(psi),x,t),p))
    );
    prec=min(total,valuation(subst(q,x,t),p));
    total_depth+=prec;
    if(prec>best, best=prec; residue=t)
  );
  check(best>0,"split prime has no scalar trace");
  [best,residue,total_depth]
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

rotation_budget(h, k) = k^poldegree(h)*abs(poldisc(power_polynomial(h,k))/poldisc(h));

check_mixed_trace_degrees(h, periods) = {
  my(fixed=rotation_budget(h,2)*rotation_budget(h,3), all_high=1, counts=vector(5));
  if(!fixed,error("rotation collision"));
  for(i=1,#periods,
    my(n=periods[i], two=2^valuation(n,2), three=3^valuation(n,3));
    my(l=if(two>=three,2*three,3*two), phi=polcyclo(n), q=reciprocal_trace(h));
    my(psi=reciprocal_trace(phi), full=abs(polresultant(h,phi)), ff=factor(full));
    my(bad=1, ram=1, high=1, modulus=1, a=Mod(0,1));
    for(r=1,matsize(ff)[1],
      my(p=ff[r,1], v=ff[r,2], pv=p^v, f);
      if(n%p==0,
        ram*=pv; bad*=pv; counts[2]++; next
      );
      f=znorder(Mod(p,n));
      if(f%2==0 && lift(Mod(p,n)^(f/2))==n-1,f/=2);
      if(f>1,
        bad*=pv;
        if(f>2,high*=pv;counts[4]++,counts[3]++),
        my(hit=scalar_precision(q,psi,p,v));
        check(2*hit[3]==v,"integer traces recover the full split contribution");
        modulus*=p^hit[1];
        a=chinese(a,Mod(hit[2],p^hit[1])); counts[5]++
      )
    );
    all_high*=high;
    check(fixed%(ram*high)==0 && fixed%all_high==0,"bounded degree above two across mixed periods");
    check(rotation_budget(h,l)%bad==0 && modulus^poldegree(h)%(full/bad)==0,"single trace mixed-period budget");
    check(subst(q,x,lift(a))%modulus==0 && subst(psi,x,lift(a))%modulus==0,"mixed scalar lift");
    counts[1]++
  );
  counts
};

{
  my(lehmer=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1);
  my(inputs=[x^2-3*x+1,x^4-x^3-x^2-x+1,lehmer], total=vector(5));
  for(i=1,#inputs,total+=check_mixed_trace_degrees(inputs[i],[72,144,216,288]));
  my(planted=x^6+23*x^4+3*x^3+23*x^2+1);
  total+=check_mixed_trace_degrees(planted,[72]);
  total+=check_mixed_trace_degrees(x^4+x^3+9*x^2+x+1,[72]);
  total+=check_mixed_trace_degrees(x^6+2*x^5+5*x^3+2*x+1,[72,144]);
  total+=check_mixed_trace_degrees(x^4+3*x^3+3*x+1,[72,216]);
  check(valuation(polresultant(planted,polcyclo(72)),23)==6,"planted degree-three component");
  check(vecmin(total)>0,"mixed degree coverage");
  print("Mixed periods: ",total[1]," full norm comparisons, ",total[2]," ramified, ",total[3]," degree-two, ",
        total[4]," higher-degree and ",total[5]," scalar prime parts.");
}

{
  my(f=x^3-x-1, quartic=x^4-x^3-x^2-x+1, checks=0);
  foreach([8,12,18],limit,
    my(dyadic=2^logint(limit,2), triadic=3^logint(limit,3), period=dyadic*triadic);
    my(h=polcyclo(5)+x^2*f*(x^period-1)/(x-1), phi=polcyclo(2*period));
    check(polisirreducible(h) && poldegree(h)==period+4,"irreducible mixed Coxeter mask");
    fordiv(period,n,
      if(n>1,check(polresultant((x^n-1)/(x-1),h)==1,"mixed vanishing"); checks++)
    );
    check(((x-1)*h+(x+1)*quartic)%phi==0 && subst(phi,x,1)==1,"quartic at the doubled mixed period")
  );
  print("Mixed Coxeter masks checked on ",checks," divisors, including the marked periods and all shorter smooth periods in the prescribed windows.");
}

\\ Arbitrary auxiliary prime. The last input has a cubic trace over F_23
\\ at period 77, charged to the 7-rotation resultant.
{
  my(hard=x^12-4*x^6+1, orbit=x^6+x^5+5*x^4+7*x^3+5*x^2+x+1);
  my(cases=[[hard,5,1,23],[hard,5,5,7],[orbit,7,1,11]]);
  my(checks=0, special=0, hits=0);
  for(i=1,#cases,
    my(h=cases[i][1],p=cases[i][2],u=cases[i][3],ell=cases[i][4]);
    my(d=poldegree(h),n=p*u*ell,phin=polcyclo(n),q=reciprocal_trace(h),psi=reciprocal_trace(phin));
    my(actual=polresultant(polcyclo(p,y),subst(polcyclo(ell),x,y*x^u),y));
    my(rot=abs((p*u)^d*poldisc(power_polynomial(h,p*u))/poldisc(h)));
    my(rl=abs(ell^d*poldisc(power_polynomial(h,ell))/poldisc(h)));
    check(polisirreducible(h) && rot && rl,"chosen auxiliary prime permits rotations");
    check(actual==phin,"odd-prime conductor mask");
    if(h==hard,check(subst(h,x,-x)==h && !poldisc(power_polynomial(h,3)),"double obstruction"));
    my(s=abs(polresultant(h,phin)), ff=factor(s), framed=1, weighted=1, split=1, b=1);
    for(row=1,matsize(ff)[1],
      my(pr=ff[row,1],v=ff[row,2]);
      if(n%pr==0,framed*=pr^v;next);
      my(ord=znorder(Mod(pr,n)),f=ord);
      if(ord%2==0 && lift(Mod(pr,n)^(ord/2))==n-1,f=ord/2);
      if(f==1,
        my(sc=scalar_precision(q,psi,pr,v)); b*=pr^sc[1];split*=pr^v;hits++,
        if(f%2==0 || gcd(f,eulerphi(p*u))>1,
          framed*=pr^v;
          if(f%2 && f>1,special++),
          weighted*=pr^(v*(f-1))
        )
      )
    );
    check(rot%framed==0,"even and common-order residue budget");
    check(rl%weighted==0,"odd coprime-order residue budget");
    check(b^d%split==0,"actual scalar component");
    checks+=5
  );
  check(special>0 && hits>0,"common odd-order and scalar cases covered");
  print(checks," all-input mask and norm tests passed, with ",special,
        " common odd-order case and ",hits," scalar primes.")
}
