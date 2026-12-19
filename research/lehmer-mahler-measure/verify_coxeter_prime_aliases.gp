\\ Exact checks for prime-period transfer among the Coxeter specializations.
check(test, message) = if(!test, error(message));

seed = x^3-x-1;
reverse = 1-x^2-x^3;
orders = [2,3,5,8,12,18,30];
section(a) = (x^max(0,a)*seed-x^max(0,-a)*reverse)/(x-1);

salem_factor(a) = {
  my(s = section(a), c);
  for(j=1,#orders,
    c = polcyclo(orders[j]);
    if(s % c == 0, s = s / c)
  );
  s
};

trace_polynomial(s) = {
  my(e = poldegree(s) / 2, prev = 2, curr = x, result, next);
  check(denominator(e)==1, "trace degree is not integral");
  result = polcoef(s,e);
  for(j=1,e,
    result += polcoef(s,e+j)*curr;
    next = x*curr-prev;
    prev = curr;
    curr = next
  );
  result
};

{
  my(q=x^3+2*x^2-x-3, s=x^6+2*x^5+2*x^4+x^3+2*x^2+2*x+1);
  check(section(0)==2*x^2+3*x+2 && section(-4)==s,"two noncyclotomic shifts");
  check(section(1)==polcyclo(2)*polcyclo(3) && section(2)==polcyclo(5),"two cyclotomic shifts");
  check(trace_polynomial(s)==q && polisirreducible(s) && poldisc(q)==-31,"sextic trace and discriminant");
  check(subst(q,x,1)<0 && subst(q,x,23/20)>0,"real trace enclosure");
  check(3/(23/20)-(23/20+2)^2/4>1/8,"imaginary trace enclosure");
  check((9/4)/(25/6)+(1/8)/(1/6)>1,"Mahler ellipse inequality");
  print("Four shift identities, sextic irreducibility and rational ellipse bounds passed.")
}

{
  my(aliases=[-4,0,1,2,8,9,14], ideals=0, linear=0);
  forprime(p=31,127,
    my(e=(p-1)/2, psi=trace_polynomial(polcyclo(p)), t=Mod(x,psi));
    for(i=1,#aliases,
      my(a=aliases[i], ref);
      ref = if(a==-4, x^3+2*x^2-x-3, if(a==0,2*x+3,if(a==1 || a==2,1,trace_polynomial(salem_factor(a)))));
      for(k=1,2,
        my(h=k*p+a, raw=salem_factor(h), qh=trace_polynomial(raw));
        my(ratio = subst(qh,x,t) / subst(ref,x,t));
        check(denominator(lift(ratio))==1 && abs(norm(ratio))==1,"different primitive trace ideals");
        ideals++;
        if(a==0,
          my(b=abs(2^e*subst(psi,x,-3/2)));
          check(b==abs(polresultant(2*x+3,psi)) && b%2==1,"wrong linear-ideal norm");
          if(b>1,
            my(u=Mod(-3,b)/2);
            check(subst(qh,x,u)==0 && subst(psi,x,u)==0,"maximizing scalar witness")
          );
          linear++
        )
      )
    )
  );
  print(ideals," full trace-ideal and ",linear," exact scalar-modulus comparisons passed.")
}

{
  my(tests=0, zero=0, mixed=0);
  for(n=31,136,
    my(psi=trace_polynomial(polcyclo(n)), e=poldegree(psi));
    my(b=abs(2^e*subst(psi,x,-3/2)));
    for(k=1,2,
      my(h=k*n, poly=salem_factor(h), qh=trace_polynomial(poly));
      my(c=abs(polresultant(qh,psi)));
      check(c%2 && b==c,"divisor did not give the full odd scalar modulus");
      check(polresultant(poly,polcyclo(n))==c^2,"primitive-ring norm is not the scalar order squared");
      if(c>1,
        my(u=Mod(-3,c)/2);
        check(subst(qh,x,u)==0 && subst(psi,x,u)==0,"whole primitive ring not attained by the common rational trace")
      );
      tests++;
      for(a=1,2,
        my(v=trace_polynomial(salem_factor(h+a)));
        check(abs(polresultant(v,psi))==1,"nonzero primitive ring at vanishing divisor");
        zero++
      );
      for(a=8,10,
        my(t=Mod(x,psi), left=trace_polynomial(salem_factor(h+a)), right=trace_polynomial(salem_factor(a)));
        my(ratio=subst(left,x,t)/subst(right,x,t));
        check(denominator(lift(ratio))==1 && abs(norm(ratio))==1,"composite trace-ideal mismatch");
        mixed++
      )
    )
  );
  print(tests," full scalar, ",zero," zero ring and ",mixed," fixed-input ideal comparisons passed on divisor periods.")
}

lucas_u(n) = ([1,-2;1,0]^n)[2,1];

{
  my(tests=0);
  for(n=11,67,
    if(gcd(n,30)>1,next);
    my(f=(x^n-1)/(x-1), d=n-1, z=Mod(x,f), power=[z^(j-1) | j<-[1..d]]);
    for(a=0,1,
      my(s=subst(salem_factor(n+a),x,z));
      my(matrix_form=matrix(d,d,i,j,polcoef(lift(power[j]*s),i-1)));
      my(nonunits=select(t->t!=1,matsnf(matrix_form)));
      my(u=abs(lucas_u(n)), expected=if(a || u==1,[],[u,u]));
      check(Vec(nonunits)==expected,"wrong Smith invariants on entire augmented cycle");
      tests++
    )
  );
  my(h=31*37*43, divs=divisors(h), primitive=1, individual=List());
  for(j=2,#divs,
    my(n=divs[j], factors=divisors(n));
    my(b=prod(k=1,#factors,abs(lucas_u(factors[k]))^moebius(n/factors[k])));
    check(denominator(b)==1 && b>1,"imprimitive Lucas factor");
    check(gcd(b,primitive*h)==1,"subproduct moduli have a common prime");
    primitive *= b;
    listput(individual,b)
  );
  check(primitive==abs(lucas_u(h)),"pooled primitive moduli lose part of the full Lucas order");
  print(tests," complete augmented-cycle Smith forms and ",#individual," pairwise coprime subproduct moduli passed.")
}
