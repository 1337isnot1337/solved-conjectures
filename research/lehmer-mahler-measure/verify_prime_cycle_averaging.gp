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

\\ Norms at varying periods, confluent determinant, and folded Fourier weights.
{
  my(inputs=[coxeter(8),x^4-4*x^2+1,x^3-x-1], drops=0, cycles=0);
  for(i=1,#inputs,
    my(poly=inputs[i], companion=matcompanion(poly), root_degree=poldegree(poly));
    check(polisirreducible(poly),"power test requires an irreducible input");
    for(n=1,15,
      my(powered=charpoly(companion^n), ff=factor(powered));
      check(matsize(ff)[1]==1,"powered roots split into different rational orbits");
      my(r=poldegree(ff[1,1]), multiplicity=ff[1,2]);
      my(cyclic_norm=abs(polresultant(poly,x^n-1)));
      check(root_degree==r*multiplicity && cyclic_norm==abs(subst(ff[1,1],x,1))^multiplicity,
            "powered degree multiplicity in full cyclic norm");
      check(cyclic_norm==abs(matdet(companion^n-matid(root_degree))),"torus fixed-point count");
      drops+=(multiplicity>1); cycles++
    )
  );
  check(drops>0,"no degrees fell under powering");
  my(roots=[-3,1/2,3/2,2+I], r=#roots, base=prod(i=1,r,prod(j=i+1,r,roots[j]-roots[i])));
  for(k=1,5,
    my(size=r+k);
    my(vand=matrix(size,size,i,j,if(j<=r, roots[j]^(i-1),binomial(i-1,j-r-1))));
    check(matdet(vand)==base*prod(i=1,r,(1-roots[i])^k),"coincident nodes missing factorial")
  );
  my(zs=[-2,1/2,(1+I)/2,1-I,3/5+4*I/5,-I], rho=7/9, pairs=0);
  for(i=1,#zs,for(j=1,#zs,
    my(z=zs[i], y=zs[j], az=max(1,z*conj(z)), ay=max(1,y*conj(y)));
    my(v=(z/az)*conj(y/ay), diff=(z-y)*conj(z-y)/(az*ay), chord=(1-v)*conj(1-v));
    check(chord>=diff,"folding failed on an ordered conjugate pair");
    check((1-rho*v)*conj(1-rho*v)>=rho^2*chord,"radial smoothing lost a chord");
    pairs++
  ));
  my(indices=[5,6,7,9,10,11], cutoff=180, entries=0);
  for(i=1,#indices,for(j=1,#indices,
    my(p=indices[i],q=indices[j],l=lcm(p,q),tp=p/(1+p),tq=q/(1+q));
    my(actual=sum(k=1,cutoff,if(k%p==0 && k%q==0,tp^(k/p)*tq^(k/q)/k,0)));
    my(step=tp^(l/p)*tq^(l/q));
    check(actual==sum(a=1,cutoff\l,step^a/a)/l,"Gram common multiple coefficient");
    entries++
  ));
  print(cycles," power norms (",drops," degree drops), 5 confluent determinants, ",
        pairs," folded pairs and ",entries," exact Gram entries passed.")
}

\\ Short parametrizations of prime grids and exact detection after CRT suppression.
{
  my(checks=0);
  forprime(p=31,61,
    my(z=Mod(x,polcyclo(p)), bound=sqrtint(p)+1);
    for(h=0,p-1,
      my(a,b=0);
      for(v=1,bound,
        a=centerlift(Mod(-v*h,p));
        if(abs(a)<=bound,b=v;break)
      );
      check(b>0 && (a+b*h)%p==0,"missing short relation on the prime slope");
      my(short_x=z^b, short_y=z^(-a));
      forstep(s=-1,1,2,
        my(full=z^h*subst(seed,x,z)+s*subst(reversed,x,z));
        my(short=short_y*subst(seed,x,short_x)+s*subst(reversed,x,short_x));
        check(norm(full)==norm(short),"short torus section changed the primitive product");
        checks++
      )
    )
  );
  my(samples=0);
  forprime(y=7,53,
    my(class_h=Mod(8,360), first=0);
    forprime(p=7,y,class_h=chinese(class_h,Mod(1,p)));
    my(h=lift(class_h)+class_h.mod);
    forprime(p=2,500,
      my(z=Mod(x,polcyclo(p)));
      my(val=(z^(h%p)*subst(seed,x,z)-subst(reversed,x,z))/(z-1));
      my(s=abs(norm(val)));
      if(p<=y,check(s==1,"the imposed initial prime interval has a nontrivial norm"));
      if(s^8>=2^(p-1),first=p;break)
    );
    check(first>y,"no subsequent prime crossed the tested fixed rate");
    samples++
  );
  print(checks," compressed prime grids and ",samples," first-prime CRT checks passed.")
}

\\ Move all exponents independently and verify the support-divisor guard.
{
  my(grids=0, padding=0, collisions=0);
  forprime(p=11,43,
    my(z=Mod(x,polcyclo(p)));
    for(s=1,6,
      my(L=sqrtnint(p-1,s), exps=vector(s,j,j*p^(j+3)+j^2+j));
      if(#Set(concat([0],exps%p))<s+1,next);
      my(b=0, compressed, wide=sum(j=1,s,(-1)^j*j*z^(exps[j]%p))+1);
      for(t=1,p-1,
        my(a=vector(s,j,centerlift(Mod(t*exps[j],p))));
        if(vecmax(abs(a))*L<=p, b=t; compressed=a; break)
      );
      check(b!=0,"no simultaneous modular compression");
      my(short=sum(j=1,s,(-1)^j*j*z^compressed[j])+1);
      check(wide!=0 && subst(lift(wide),x,z^b)==short,"primitive samples differ under compression");
      check(norm(wide)==norm(short),"multivariate compression changed the primitive norm");
      grids++
    );
    for(u=2,28,
      forstep(v=3,9,2,
        my(h=x^2-3*x+1, cyc=(x^u-1)^2*polcyclo(v), f=cyc*h);
        my(supp=select(j->polcoef(f,j)!=0,[0..poldegree(f)]));
        if(u%p==0 || v%p==0,
          check(#Set(supp%p)<#supp,"p-torsion padding escaped the support guard");
          collisions++; next
        );
        check(abs(polresultant(f,polcyclo(p)))==p^2*abs(norm(subst(h,x,z))),"wrong norm after stripping repeated padding");
        check(subst(deriv(deriv(f)),x,1)/(2*subst(h,x,1))==u^2*subst(polcyclo(v),x,1),"wrong derivative guard");
        padding++
      )
    )
  );
  check(grids>30 && collisions>0,"insufficient guard or compression coverage");
  print(grids," moving-support grids, ",padding," repeated-padding norms and ",collisions," support collisions passed.")
}
