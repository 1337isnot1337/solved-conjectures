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
