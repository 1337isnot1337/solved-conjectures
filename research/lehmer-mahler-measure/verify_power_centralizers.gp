commutator_matrix(A) = {
  my(d=matsize(A)[1]);
  matrix(d^2,d^2,r,c,
    my(i=(r-1)\d+1,j=(r-1)%d+1,u=(c-1)\d+1,v=(c-1)%d+1);
    (j==v)*A[i,u]-(i==u)*A[v,j]);
};

count_small(A,q) = {
  my(total=0);
  for(a=0,q^4-1,
    my(X=matrix(2,2,i,j,(a\q^(2*i+j-3))%q));
    if((A*X-X*A)%q==matrix(2,2),total++));
  total;
};

check_new_index_primes() = {
  my(polys=[x^2-4*x-1,x^3-x-1,x^4-x^2-1,x^4-x^3-x^2-x+1]);
  my(checks=0,new_primes=0,ramified_times=0);
  for(i=1,#polys,
    my(P=polys[i],d=poldegree(P),disc=poldisc(P),alpha=Mod(x,P));
    my(A=matcompanion(P),inv=A^-1);
    my(T=matrix(d^2,d^2,r,c,
      A[(r-1)\d+1,(c-1)\d+1]*inv[(c-1)%d+1,(r-1)%d+1]));
    my(ratios=charpoly(T),degree_limit=max(d,d^2\4));
    forprime(q=2,13,
      my(Q=minpoly(alpha^q)); if(poldegree(Q)!=d,next);
      my(index=sqrtint(abs(poldisc(Q)/disc)));
      my(test_primes=Set(concat(primes([2,31]),factor(index)[,1]~)));
      for(j=1,#test_primes,
        my(p=test_primes[j]);
        my(predicted=if(p==q,disc%p==0,
          poldegree(gcd(Mod(1,p)*ratios,Mod(1,p)*polcyclo(q)))>0));
        if(predicted!=(index%p==0),error("prime-time residue criterion"));
        if(p!=q && predicted && p^degree_limit<q+1,error("residue degree bound"));
        if(predicted,new_primes++; if(p==q,ramified_times++));
        checks++)));
  if(!new_primes || !ramified_times,error("missing prime-time fixtures"));
  print(checks," prime-time residue tests, ",new_primes," index prime incidences, ",
        ramified_times," in the time characteristic.");
};

check_power_centralizers() = {
  my(polys=[x^2-4*x-1,x^3-x-1,x^4-x^2-1,x^4-x^3-x^2-x+1]);
  my(cases=0,depths=0,proper=0,nontrivial=0,deep=0,enumerated=0);
  for(i=1,#polys,
    my(nf=nfinit(polys[i]),alpha=Mod(x,polys[i]),d=poldegree(polys[i]));
    for(k=1,6,
      my(beta=alpha^k,P=minpoly(beta),b=poldegree(P),e=d/b,free=b*e^2);
      my(A=matconcat(vector(d,j,nfalgtobasis(nf,beta*nf.zk[j]))));
      my(D=commutator_matrix(A),smith=matsnf(D));
      my(nonzero=select(t->t!=0,smith),torsion=prod(j=1,#nonzero,nonzero[j]));
      if(#smith-#nonzero!=free,error("rational centralizer dimension"));
      my(ratio=abs(poldisc(P)/nfdisc(P)));
      if(torsion!=ratio^(e^2),error("index and torsion disagree"));
      cases++; if(e>1,proper++); if(torsion>1,nontrivial++);
      forprime(p=2,7,
        my(excess=d^2-matrank(Mod(1,p)*D)-free);
        if(excess!=sum(j=1,#nonzero,nonzero[j]%p==0),error("first centralizer layer"));
        if(valuation(torsion,p)>excess,deep++);
        for(a=1,3,
          my(q=p^a,expected=p^(a*free)*prod(j=1,#nonzero,gcd(q,nonzero[j])));
          if(d==2 && q<=9,
            if(count_small(A,q)!=expected,error("enumerated centralizer"));
            enumerated++);
          depths++))));
  if(!proper || !deep || !nontrivial,error("missing substantive fixtures"));
  print(cases," integral commutators, ",proper," proper power fields, ",nontrivial,
        " nontrivial torsion groups.");
  print(depths," prime/depth fixtures, ",deep," prime-power contributions beyond depth one, ",
        enumerated," independent exhaustive matrix counts.");
};

iferr(check_power_centralizers(),err,print(err);quit(1));
iferr(check_new_index_primes(),err,print(err);quit(1));
