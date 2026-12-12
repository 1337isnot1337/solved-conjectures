check_sparse_residue_kernel() = {
  my(polys=[x^2-4*x-1,x^2-4*x+1,x^3-x-1,x^4-x^3-x^2-x+1]);
  my(relations=[x-1,x+1,x^2+1,x^3-1,x^4+x+1,x^5+x^2-1]);
  my(cases=0,strict=0,partial=0,ramified_partial=0,norm_tests=0,layer_tests=0);
  for(i=1,#polys,
    my(P=polys[i], nf=nfinit(P), alpha=Mod(x,P), d=poldegree(P));
    forprime(p=2,11,
      my(A=Mod(1,p)*matconcat(vector(d,k,nfalgtobasis(nf,alpha*nf.zk[k]))));
      my(factors=factor(Mod(1,p)*P)[,1]);
      for(J=1,3,
        my(sum_kernels=0,acc=matid(d)*Mod(1,p));
        for(k=1,3,
          for(a=1,#factors,if(poldegree(factors[a])==k,
            my(cols=matconcat(vector(d,l,nfalgtobasis(nf,subst(lift(factors[a]),x,alpha)*nf.zk[l]))));
            acc=acc*(Mod(1,p)*cols)^J));
          sum_kernels+=d-matrank((A^(p^k)-A)^J);
          if(d-matrank(acc)>sum_kernels,error("Frobenius layer bound"));
          layer_tests++));
      for(j=1,#relations,
        my(F=relations[j], f=subst(F,x,alpha));
        my(matrix=matconcat(vector(d,k,nfalgtobasis(nf,f*nf.zk[k]))));
        my(nullity=d-matrank(Mod(1,p)*matrix));
        my(common=poldegree(gcd(Mod(1,p)*P,Mod(1,p)*F)));
        my(I=idealadd(nf,p,f));
        if(nullity<common || idealnorm(nf,I)!=p^nullity,error("gcd or ideal norm"));
        cases++; if(nullity>common,strict++);
        if(nullity>0 && nullity<d,
          partial++; if(nf.disc%p==0,ramified_partial++));
        for(m=1,4,
          my(test=(alpha+1)*f^m+p^m*(alpha-1));
          my(norm=abs(nfeltnorm(nf,test)));
          if(idealnorm(nf,idealpow(nf,I,m))!=p^(m*nullity),error("ideal-power norm"));
          if(norm && norm%p^(m*nullity),error("auxiliary norm divisibility"));
          norm_tests++))));
  if(!strict || !partial || !ramified_partial,error("missing nontrivial cases"));
  my(P=polys[1]^2*polys[2]*polys[3]^3, repeated_tests=0, repeated_strict=0);
  forprime(p=2,11,for(j=1,#relations,
    my(F=Mod(1,p)*relations[j], mult=[2,1,3]);
    my(component_sum=sum(i=1,3,mult[i]*poldegree(gcd(Mod(1,p)*polys[i],F))));
    my(common=poldegree(gcd(Mod(1,p)*P,F)));
    if(common>component_sum,error("reducible gcd degree"));
    repeated_tests++; if(common<component_sum,repeated_strict++)));
  if(!repeated_strict,error("missing strict repeated-factor example"));
  print(cases," residue operators, ",strict," with nullity strictly above gcd degree; ",
        partial," partial kernels including ",ramified_partial," at ramified primes.");
  print(norm_tests," ideal powers and principal norms; ",repeated_tests," repeated-factor gcds; ",
        layer_tests," Frobenius layer comparisons.");
};

iferr(check_sparse_residue_kernel(),err,print(err);quit(1));
