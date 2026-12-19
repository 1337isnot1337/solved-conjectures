\\ Exact checks for the Laurent-profile construction. Run with gp -fq.
check(ok, label) = if(!ok, error(label));
chebtrace(n) = if(n == 0,2,if(n == 1,x,2*polchebyshev(n,1,x/2)));

\\ Store a reciprocal Laurent polynomial by its trace expression in x.
profile(j, L, sites, R) = {
  my(W = -2*sites);
  for(i=1,sites,W += chebtrace(abs(L*i*(i-sites)-R+L*i*j)));
  return(1 + x*W);
};

{
  my(s=2, L=2, sites=2*s+2, R=2, A=L*sites, p=2, q=5, m=25);
  my(j=(m-1)/A, u=vector(R,i,1+i*p), model=prod(i=1,R,x-u[i]-1/u[i]));
  my(M=p^17, D=M*q^2, pad=x^R, G=profile(j,L,sites,R));
  my(crt=lift(chinese(Mod(1,M),Mod(0,q^2))));
  my(c0=lift(chinese(Mod(0,M),Mod(q,q^2))));
  my(leading=chebtrace(m), cc=1, H0, Q, P);
  for(i=0,R-1,pad += centerlift(Mod(polcoef(model,i),M))*x^i);
  H0 = crt*pad*G + (1-crt)*leading + c0;
  \\ A global coefficient-length bound before specialization.
  my(padlength=sum(i=0,R,abs(polcoef(pad,i))*2^i));
  my(hbound=abs(crt)*padlength*(1+8*sites)+2*abs(1-crt)+abs(c0));
  cc = D*(1+hbound\D);
  Q = H0-cc*chebtrace(A*j);
  P = simplify(x^m*subst(Q,x,x+1/x));
  check(poldegree(P)==2*m && pollead(P)==1 && polcoef(P,0)==1,"monic reciprocal lift");
  check(polisirreducible(Q) && polisirreducible(P),"trace and reciprocal irreducibility");
  check(polsturm(Q,[-2,2])==m-1 && subst(Q,x,2)<0,"Salem trace signature");
  check(Q*Mod(1,q^2)==(leading+q)*Mod(1,q^2),"Eisenstein congruence");
  check(P*Mod(1,q)==(x^(2*m)+1)*Mod(1,q),"short word at auxiliary prime");
  check((Q-model*G)*Mod(1,M)==0,"local prescribed trace polynomial");
  for(i=1,R,for(b=0,1,
    my(v=if(b,1/u[i],u[i]));
    check(valuation(subst(P,x,v),p)>2*valuation(subst(deriv(P),x,v),p),"Hensel lift");
  ));
  my(fac=factorpadic(P,p,17));
  check(sum(i=1,matsize(fac)[1],poldegree(fac[i,1])==1)>=2*R,"genuine local places");

  \\ Verify the exposed exponents against the complete Laurent support.
  for(i=(sites+1)\2,sites,
    my(slope=2*i-sites, target= -L*i^2-R-1, occurrences=0);
    for(k=1,sites,forstep(sign=-1,1,2,forstep(shift=-1,1,2,
      my(value=sign*(L*k*(k-sites)-R-slope*L*k)+shift);
      check(value >= target,"supporting functional");
      occurrences += value==target;
    )));
    check(occurrences==1,"unique exposed vertex");
  );

  \\ Directly reduce every trinomial in a finite test window at seven slopes.
  \\ In the binary alphabet it suffices to test singletons, pairs and triples.
  for(jj=12,18,
    my(g=profile(jj,L,sites,R), degree=poldegree(g), width=2*degree+31);
    my(gx=simplify(x^degree*subst(g,x,x+1/x))*Mod(1,p));
    check(poldegree(gcd(gx,deriv(gx)))==0,"squarefree nonzero specialization");
    my(mask=subst(liftall(gx),x,2), top=2^poldegree(gx));
    my(powers=vector(width+1)); powers[1]=1;
    for(e=1,width,
      my(v=2*powers[e]); powers[e+1]=if(v>=top,bitxor(v,mask),v);
    );
    for(a=1,width,check(powers[a+1]!=1,"binomial word");
      for(b=a+1,width,check(bitxor(powers[a+1],powers[b+1])!=1,"trinomial word"));
    );
  );
  print("Degree-50 Salem lift: 24 compact traces, at least 4 linear 2-adic places.");
  print("Eisenstein and local congruences, exposed vertices, and seven squarefree profiles passed.");
}
