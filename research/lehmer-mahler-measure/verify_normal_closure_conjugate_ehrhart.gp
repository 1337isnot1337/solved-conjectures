\\ Count independently in the splitting field, using its true integral basis.
require(ok,msg)=if(!ok,error(msg));

simplex_counts(field,roots,maxm)={
  my(d=#roots-1);
  my(cols=vector(d,j,nfalgtobasis(field,roots[j]-roots[d+1])));
  my(edges=matconcat(cols), invariants=matsnf(edges));
  require(matrank(edges)==d,"affine independence for this fixture");
  my(den=vecmax(invariants));
  \\ In an integral basis, the denominators of any coefficients giving an
  \\ integral output divide the largest invariant factor of the edge matrix.
  \\ Count representatives in a fundamental parallelotope and then all of
  \\ their integral translates in each simplex dilation.
  my(limits=vector(d,i,[0,den-1]), counts=vector(maxm+1), inside=vector(maxm+1));
  forvec(v=limits,
    if(denominator(edges*v~/den)==1,
      my(first=ceil(vecsum(v)/den));
      for(m=first,maxm,counts[m+1]+=binomial(m-first+d,d));
      my(first_inside=1+floor(vecsum(v)/den)+sum(i=1,d,v[i]==0));
      for(m=first_inside,maxm,inside[m+1]+=binomial(m-first_inside+d,d));
    );
  );
  [counts,inside]
};

main()={
  my(maxm=8, pcs=[x^3-x-1,x^3+x^2-1,x^4-6*x^2-4*x+2]);
  my(dimensions=[6,6,8], numerators=[[1,1,1],[1],[1,1,1,1]]);
  for(i=1,#pcs,
    my(d=poldegree(pcs[i])-1, num=numerators[i]);
    my(field=nfinit(subst(nfsplitting(pcs[i]),x,y)), roots=nfroots(field,pcs[i]));
    require(poldegree(field.pol)==dimensions[i] && #roots==d+1,"splitting-field data");
    my(counts=simplex_counts(field,roots,maxm));
    my(expected=vector(maxm+1,j,sum(l=0,min(#num-1,j-1),num[l+1]*binomial(j-1-l+d,d))));
    my(expected_inside=vector(maxm+1,j,sum(l=0,#num-1,
      if(j-1>=d+1-l,num[l+1]*binomial(j-2+l,d),0))));
    require(counts==[expected,expected_inside],"closed and interior Ehrhart values");
    print(pcs[i]," : ",counts);
  );
  my(p=(x^2-x+2)^2-2, field=nfinit(subst(nfsplitting(p),x,y)), roots=nfroots(field,p));
  require(poldegree(field.pol)==8 && #roots==4,"dependent block example");
  my(a=roots[1], b=1-a, other=select(t->t!=a && t!=b,roots));
  require(#other==2 && other[1]+other[2]==1,"two equal block centroids");
  my(upper=simplex_counts(field,[a,b,other[1]],maxm));
  my(lower=simplex_counts(field,[a,b,other[2]],maxm));
  my(diag=simplex_counts(field,[a,b],maxm));
  my(closed=upper[1]+lower[1]-diag[1], inside=upper[2]+lower[2]+diag[2]);
  require(closed==vector(maxm+1,j,j^2),"quadrilateral closed count");
  require(inside==vector(maxm+1,j,if(j==1,0,(j-2)^2)),"quadrilateral interior count");
  print(p," : ",[closed,inside]);
};
iferr(main(),err,print(err);quit(1));quit(0);
