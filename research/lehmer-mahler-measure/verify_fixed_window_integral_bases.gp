least_monic_degree(nf, theta, prime, depth) = {
  my(degree=poldegree(nf.pol), cols=Mat(nfalgtobasis(nf,1)), modulus=prime^depth);
  for(k=1,degree,
    my(target=nfalgtobasis(nf,theta^k));
    if(type(matsolvemod(cols,modulus,target))=="t_COL",return(k));
    cols=matconcat([cols,Mat(target)]);
  );
  error("missing monic relation");
};

check_staircases() = {
  my(cases=0, sharp=0, ordinary=0);
  forprime(p=3,7,
    for(d=2,9,
      if(d%p==0,next);
      my(f=x^d+p*x+1, nf=nfinit(f), beta=Mod(x,f), theta=1+p*beta);
      if(norm(theta)!=1 || nf.disc%p==0,error("unit or unramified hypothesis"));
      my(v=valuation(abs(poldisc(minpoly(theta))/nf.disc),p)/2);
      if(v!=d*(d-1)/2,error("exact valuation in Perron family"));
      for(a=1,d+1,
        my(k=least_monic_degree(nf,theta,p,a));
        if(k!=min(a,d),error("least monic degree in Perron family"));
        my(bound=a*sum(j=0,d-1,j\k));
        if(v<bound,error("local index bound"));
        if(bound==v,sharp++);
        cases++;
      );
    );
  );
  for(i=1,3,
    my(f=[x^2-5,x^3-x-1,x^4-4*x^2+2][i],nf=nfinit(f));
    for(power=1,3,
      my(theta=Mod(x,f)^power, g=minpoly(theta),d=poldegree(f));
      if(poldegree(g)!=d,next);
      my(index=sqrtint(abs(poldisc(g)/nf.disc)));
      forprime(p=2,7,
        for(a=1,4,
          my(k=least_monic_degree(nf,theta,p,a));
          if(valuation(index,p)<a*sum(j=0,d-1,j\k),error("native index bound"));
          ordinary++;
        );
      );
    );
  );
  print(cases," exact depth tests on Perron units, including ",sharp,
        " sharp index bounds; ",ordinary," further field/prime/depth tests.");
};

check_lehmer_grid() = {
  my(f=x^5+x^4-5*x^3-5*x^2+4*x+3, nf=nfinit(f), t=Mod(x,f));
  my(u=[t,t^2-2,t^3-3*t], delta=prod(i=1,3,(4-u[i]^2)^2));
  my(basis=matconcat(concat([nfalgtobasis(nf,1)],vector(3,i,nfalgtobasis(nf,u[i])))));
  if(matsnf(basis)!=[0,1,1,1,1],error("signed powers not saturated"));
  for(i=1,3,for(j=i+1,3,delta*=(u[i]^2-u[j]^2)^4));
  my(det_grid=matdet(matrix(3,3,i,j,u[i]^(j-1))));
  if(abs(norm(det_grid))!=3 || abs(norm(delta))!=3^12,error("window product"));
  my(dec=idealprimedec(nf,3), valuations=vecsort(apply(pr->[pr.f,idealval(nf,delta,pr)],dec)));
  if(valuations!=[[1,12],[4,0]],error("window prime support"));
  for(i=1,3,for(j=i+1,3,forstep(sign=-1,1,2,
    my(c=u[i]+sign*u[j]);
    if(norm(c)%2==0,error("dyadic midpoint numerator"));
  )));
  print("Lehmer's first three signed powers: primitive lattice, interpolation index 3,",
        " product norm 3^12, six midpoint denominators equal to (2).");
};

iferr(check_staircases(),err,print(err);quit(1));
iferr(check_lehmer_grid(),err,print(err);quit(1));
