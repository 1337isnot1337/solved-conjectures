\\ Exact finite checks for the signed Coxeter polynomials in the averaging note.

check(condition, label) = if(!condition, error(label));

seed = x^3-x-1;
reversed = 1-x^2-x^3;
coxeter(n) = (x^n*seed-reversed)/(x-1);

\\ Reduce the polynomial in the augmented cycle using rational coefficients.
\\ The input polynomial is integral, so equality here implies equality over Z.
cycle_value(n, j) = {
  my(aug = (x^j-1)/(x-1), a = Mod(x,aug));
  (a^n*subst(seed,x,a)-subst(reversed,x,a))/(a-1)
};

{
  my(lehmer = x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1);
  check(coxeter(8)==lehmer,"E10 differs from Lehmer");
  check(polisirreducible(coxeter(368)),"E370 irreducibility");
  check(vecmax(abs(Vec(coxeter(368))))==1,"E370 signed coefficients");
  my(checks=3, n, period, z, value);
  for(y=7,55,
    n=Mod(8,360);
    forprime(p=7,y,n=chinese(n,Mod(1,p)));
    n=lift(n)+n.mod;
    forprime(p=2,y,
      z=Mod(x,polcyclo(p));
      value=(z^n*subst(seed,x,z)-subst(reversed,x,z))/(z-1);
      check(abs(norm(value))==1,"nontrivial prime section");
      checks++
    );
    period=lcm(360,lcm(vector(y,j,j)));
    for(j=2,y,
      check(cycle_value(8+period,j)==cycle_value(8,j),"augmented cycle mismatch");
      checks++
    )
  );
  print(checks," exact Coxeter and augmented-cycle checks passed.")
}

\\ Trace polynomial of a primitive ell-th root plus its inverse, ell odd prime.
prime_trace(ell) = {
  my(prev=2, curr=x, total=1, next);
  for(j=1,(ell-1)/2,
    total+=curr;
    next=x*curr-prev;
    prev=curr;
    curr=next
  );
  total
};

{
  my(examples=[x^2-3*x-1,x^5+x^4-5*x^3-5*x^2+4*x+3,x^7+x-1]);
  my(checks=0, matches=0);
  for(i=1,#examples,
    my(q=examples[i], deg=poldegree(q), h=simplify(x^deg*subst(q,x,x+1/x)));
    my(orders=select(isprime,[3..53]), traces=apply(prime_trace,orders));
    my(norms=apply(t->polresultant(q,t),traces));
    for(j=1,#orders,
      check(norms[j]^2==abs(polresultant(h,polcyclo(orders[j]))),"cyclotomic norm square");
      checks++
    );
    forprime(p=2,97,
      my(parts=factormod(q,p)[,1], seen=vector(#parts), budget=0);
      for(j=1,#orders,
        my(ell=orders[j], any=0);
        if(ell==p,next);
        for(k=1,#parts,
          if(poldegree(gcd(parts[k],Mod(1,p)*traces[j]))>0,
            my(f=poldegree(parts[k]));
            check(!seen[k],"one trace factor serves different prime orders");
            check(Mod(p,ell)^(2*f)==1,"wrong finite-field order");
            seen[k]=1;
            budget+=f;
            matches++;
            any=1
          )
        );
        check(any==(norms[j]%p==0),"Frobenius detection lost a prime divisor");
        checks++
      );
      check(budget<=deg,"trace-factor degree budget exceeded");
      checks++
    )
  );
  check(matches>10,"Frobenius test had insufficient positive cases");
  print(checks," norm and Frobenius checks passed, including ",matches," trace factors at prime order.")
}

{
  my(orders=[24,27,32,36,48,54,64,72,96,108,144], checks=0, hits=0);
  my(even=subst(reversed,x,-x)*seed-reversed*subst(seed,x,-x));
  my(odd=subst(reversed,x,-x)*seed+reversed*subst(seed,x,-x));
  check(even==-2*x*polcyclo(12) && odd==2*(x^2-1)*polcyclo(8),"antipodal eliminants");
  for(i=1,#orders,
    my(n=orders[i], phi=polcyclo(n));
    forprime(p=2,47,
      if(n%p==0,next);
      my(power=Mod(Mod(1,p)*x,Mod(1,p)*phi)^8);
      my(current=power*seed, radix=Mod(Mod(1,p)*x,Mod(1,p)*phi));
      my(t=n/gcd(n,p^2-1));
      check(znorder(Mod(p^2,n))==t,"residue degree over the quadratic alphabet");
      for(h=8,7+n,
        if(poldegree(gcd(lift(current-reversed),Mod(1,p)*phi))>0,
          check(t==1,"Coxeter norm has residue field beyond quadratic");
          if(omega(n)==1,check(p%n==1 || p%n==n-1,"pure-power trace beyond scalar"));
          hits++
        );
        current*=radix;
        checks++
      )
    )
  );
  check(polisirreducible(coxeter(90)) && polresultant(coxeter(90),polcyclo(144))==17^4,"pure quadratic norm at E92");
  check((coxeter(810)-coxeter(90))%polcyclo(144)==0 && polisirreducible(coxeter(810)),"irreducible translated example");
  forprime(p=2,3,
    my(order=if(p==2,27,32));
    for(h=8,7+order,
      check(poldegree(gcd(Mod(1,p)*coxeter(h),Mod(1,p)*polcyclo(order)))==0,"deep ramification excluded")
    )
  );
  check(hits>0,"missing Coxeter examples");
  print("Coxeter trace degrees verified on ",checks," exponent/primes at smooth periods, with ",hits," contributing cases.");
}

\\ Primitive slope product, ramification at one, and realizing a trace modulo b.
reciprocal_trace(poly) = {
  my(e=poldegree(poly)/2, prev=2, curr=x, next, total=polcoef(poly,e));
  for(j=1,e,
    total+=polcoef(poly,e+j)*curr;
    next=x*curr-prev;
    prev=curr;
    curr=next
  );
  total
};

{
  my(orders=[32,36,37,55,64,72,81], pairs=0, bounds=0, crt=0, multiprime=0);
  my(factors=[2,3,5,8,12,18,30]);
  for(i=1,#orders,
    my(n=orders[i], phi=polcyclo(n), prod_rows=1, pp=omega(n)==1 && gcd(n,6)>1);
    my(ell=if(n%2==0,2,3), psi=reciprocal_trace(phi));
    for(h=n,2*n-1,
      my(row=coxeter(h), s=abs(polresultant(row,phi)));
      check(s>0,"primitive slope contains a torus zero");
      prod_rows*=s*subst(phi,x,1);
      pairs++;
      if(!pp,next);
      my(ord_one=valuation(subst(Mod(1,ell)*row,x,1+x),x));
      check(ord_one<=6 && ord_one==valuation(s,ell),"ramified norm lost a Taylor coefficient");
      if(h%n==1,check(s==ell^valuation(s,ell),"exceptional slope has unramified norm"));
      my(salem=row);
      for(j=1,#factors,
        my(c=polcyclo(factors[j]));
        if(salem%c==0,salem/=c)
      );
      my(norm_salem=abs(polresultant(salem,phi)), primes=factor(norm_salem));
      my(q=reciprocal_trace(salem), a=Mod(0,1), chosen=0);
      for(j=1,matsize(primes)[1],
        my(p=primes[j,1], vp=primes[j,2]);
        if(p==ell,next);
        check(p%n==1 || p%n==n-1,"prime-power trace splitting");
        my(roots=poldegree(gcd(Mod(1,p)*salem,Mod(1,p)*phi)));
        check(roots*(roots-1)<=6*(n-1),"ratio bound on primitive roots");
        bounds++;
        if(n>64,next);
        my(ts=polrootspadic(psi,p,vp+1), vals=apply(t->valuation(subst(q,x,t),p),ts));
        my(which, top=vecmax(vals,&which));
        check(2*vecsum(vals)==vp && 2*#select(t->t>0,vals)==roots,"split local norm");
        check(vp<=roots*top,"maximum trace valuation lost norm");
        a=chinese(a,Mod(lift(ts[which]),p^top));
        chosen++
      );
      if(chosen,
        check(subst(q,x,a)==0 && subst(psi,x,a)==0,"CRT scalar does not solve both polynomials");
        my(shift=Mod(1,a.mod)*[0,1;-1,a], power=matid(2));
        for(k=1,n-1,
          power*=shift;
          check(gcd(lift(matdet(power-matid(2))),a.mod)==1,"a nonzero state closes early")
        );
        check(power*shift==matid(2) && (a.mod^2-1)%n==0,"primitive orbit count");
        crt++;
        if(chosen>1,multiprime++)
      )
    );
    check(prod_rows==abs(polresultant(phi,seed^n-reversed^n)),"full primitive-grid product")
  );
  check(crt && multiprime && bounds>50,"insufficient scalar examples");
  print(pairs," primitive slopes, ",bounds," root bounds, and ",crt," scalar CRT solutions passed (",multiprime," composite across primes).")
}

{
  my(seeds=[x-2,x^2-x-1,seed], periods=[37,105,210], cases=0);
  for(i=1,#seeds,
    my(f=seeds[i], fs=Polrev(Vec(f)));
    for(j=1,#periods,
      my(n=periods[j], phi=polcyclo(n), z=Mod(x,phi));
      forstep(sign_value=-1,1,2,
        my(prod_slopes=1, current=Mod(f,phi));
        for(h=n,2*n-1,
          prod_slopes*=abs(norm(current+sign_value*fs));
          current*=z
        );
        my(target=abs(polresultant(phi,f^n-(-sign_value*fs)^n)));
        check(prod_slopes==target && target>0,"two-sign primitive product for a fixed seed");
        cases++
      )
    )
  );
  print(cases," fixed-seed products passed at prime and squarefree periods.")
}
