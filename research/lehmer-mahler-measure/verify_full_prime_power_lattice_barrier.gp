\\ Examples for the all-prime construction and the multiplicity argument.
check(ok,label) = if(!ok,error(label));
ct(n) = if(n==0,2,2*polchebyshev(n,1,x/2));
lift_trace(q) = simplify(x^poldegree(q)*subst(q,x,x+1/x));

{
  my(L=2,sites=6,R=2,A=L*sites,p=2,precision=17);
  my(u=vector(R,i,1+p*i), model=prod(i=1,R,x-u[i]-1/u[i]));
  my(B=x^R+sum(i=0,R-1,centerlift(Mod(polcoef(model,i),p^precision))*x^i));
  my(lengthbound=sum(i=0,R,abs(polcoef(B,i))*2^i)*(1+8*sites));
  my(C=p^precision * (1 + max(2*lengthbound,2+abs(subst(B,x,5/2))*(5/2)/2^R)\p^precision));
  my(degrees=List(), cyclo=List());
  for(j=2,5,
    my(m=A*j+1, W=-2*sites+sum(i=1,sites,ct(abs(L*i*(i-sites)-R+L*i*j))));
    my(Q=B*(1+x*W)-C*ct(A*j), H=lift_trace(Q), divs=polcyclofactors(H));
    my(cyclopart=prod(i=1,#divs,divs[i]), P=H/cyclopart);
    check(poldegree(H)==2*m && pollead(H)==1,"top corner");
    check(polsturm(Q,[-2,2])==m-1 && subst(Q,x,5/2)<0,"unique expanding Salem pair");
    check(polisirreducible(P) && gcd(H,deriv(H))==1,"simple Salem and cyclotomic parts");
    for(i=1,#divs,
      my(order=poliscyclo(divs[i]));
      check(order>0 && (4*A*j)%order==0 && (2*A*j)%order!=0,"torsion cutoff");
    );
    for(i=1,R,for(sign=0,1,
      my(v=if(sign,1/u[i],u[i]), val=valuation(subst(deriv(H),x,v),p));
      my(accuracy=valuation(subst(H,x,v),p)-val);
      check(accuracy>val,"Hensel margin");
      check(accuracy>max(valuation(v-1,p),valuation(v+1,p)),"ball excludes local torsion");
    ));
    my(fac=factorpadic(P,p,precision));
    check(sum(i=1,matsize(fac)[1],poldegree(fac[i,1])==1)>=2*R,"Salem linear places");
    listput(degrees,poldegree(P)); listput(cyclo,poldegree(cyclopart));
  );

  \\ Add a fixed cyclotomic factor to the horizontal padding: at j=3 the
  \\ resulting polynomial really has a cyclotomic part to discard.
  my(j=3, extra=4, Rextra=R+extra, m=A*j+1, Bextra=B*ct(extra));
  my(W=-2*sites+sum(i=1,sites,ct(abs(L*i*(i-sites)-Rextra+L*i*j))));
  my(Q=Bextra*(1+x*W)-3*C*ct(A*j), H=lift_trace(Q), divs=polcyclofactors(H));
  my(extra_padding=prod(i=1,#divs,divs[i]), extra_salem=H/extra_padding);
  check((extra_padding%polcyclo(16))==0,"actual cyclotomic padding");
  check(polisirreducible(extra_salem) && polsturm(Q,[-2,2])==m-1,"padded Salem factor");

  \\ A square Laurent profile illustrates why the relation is powered first.
  \\ Exponents {0,4,2j} have distinct residues mod 8 for every j = 3 mod 8.
  forstep(j=3,83,8,
    my(U=Mod(1,2)*(1+x^2+x^j), F=U^2);
    check(#Set([0,4,(2*j)%8])==3,"fixed progression");
    check(poldegree(gcd(F,U))<poldegree(F) && gcd(F,U^8)==F,"full Frobenius gcd");
    if(j%3==1,
      my(omit=Mod(1,2)*(x^2+x+1), rem=U/omit);
      check(poldegree(gcd(F,rem^8))>=poldegree(F)-7*poldegree(omit),"bounded missing roots");
    );
  );
  print("Salem degrees ",Vec(degrees),"; cyclotomic padding degrees ",Vec(cyclo),".");
  print("Extra padded specialization: Salem degree ",poldegree(extra_salem),
        ", removed degree ",poldegree(extra_padding),".");
  print("Four genuine 2-adic Salem places in each case; Frobenius gcd and progression checks passed.");
}
