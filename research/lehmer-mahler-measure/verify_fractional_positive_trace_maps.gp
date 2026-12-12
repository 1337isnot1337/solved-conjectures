\\ Verify the Coxeter trace presentations, dyadic denominators and subset averaging.
require(b, label) = if(!b, error(label));

check_tree(N) = {
  my(n=N/2, length=[1,2,N-4], edges=List(), near=List(1), far=List(), site=1);
  my(leaf, internal, prev, B, A, trpol, cox=(x^(N-2)*(x^3-x-1)+x^3+x^2-1)/(x-1));
  for(arm=1,3,
    prev=1;
    for(pos=1,length[arm],
      site++;
      listput(edges,[prev,site]);
      if(pos%2, listput(far,site), listput(near,site));
      if(arm==2 && pos==2, leaf=site);
      if(arm==3 && pos==2, internal=site);
      prev=site;
    );
  );
  near=Vec(near); far=Vec(far);
  require(#near==n && #far==n,"unbalanced graph");
  B=matrix(n,n);
  for(i=1,#edges,
    my(e=edges[i],u=e[1],v=e[2]);
    if(!setsearch(near,u),u=e[2];v=e[1]);
    B[setsearch(near,u),setsearch(far,v)]=1;
  );
  A=B*B~-2*matid(n); trpol=charpoly(A);
  require(simplify(x^n*subst(trpol,x,x+1/x))==cox,"Coxeter trace presentation");
  require(polisirreducible(cox) && polisirreducible(trpol),"irreducibility");
  leaf=setsearch(near,leaf); internal=setsearch(near,internal);
  require(A[internal,internal]-A[leaf,leaf]==1,"vertex difference");
  require(subst(cox,x,1)==9-N,"endpoint value");
  if(n==5,
    my(sums=polresultant(subst(trpol,x,y),subst(trpol,x,x-y),y));
    my(pairpol=factor(sums), pairdegree=0);
    for(i=1,matsize(pairpol)[1],if(pairpol[i,2]==2,pairdegree+=poldegree(pairpol[i,1])));
    require(matsize(pairpol)[1]==2 && pairdegree==10,"pair-sum field");
  );
};

check_dyadic(l) = {
  my(k=2^(l-2), z=Mod(x,polcyclo(2^l)), w=2+z+z^-1, Q=minpoly(w));
  require(poldegree(Q)==k && abs(polcoef(Q,0))==2,"native dyadic ideal");
  require(denominator(norm(w/4))==2^(2*(2*k-1)),"normalized exact denominator");
  for(a=1,3, require(denominator(norm(a*w/4))>1,"integer clearing minimality"));
};

check_subsets(n,s) = {
  my(rows=binomial(n,s), W=matrix(rows,n), idx=0);
  for(mask=0,2^n-1,
    if(hammingweight(mask)==s,
      idx++;
      for(i=1,n,if(bittest(mask,i-1),W[idx,i]=1/s));
    );
  );
  my(G=n/rows*W~*W, c=(n-s)/(s*(n-1)));
  require(G==c*matid(n)+(1-c)/n*matrix(n,n,i,j,1),"subset spectrum");
};

for(i=1,5,check_tree([10,22,70,82,130][i]));
for(l=3,7,check_dyadic(l));
for(n=5,9,for(s=2,n-2,check_subsets(n,s)));
print("5 Coxeter polynomials and vertex pairs, 5 exact dyadic denominator norms, 20 subset spectra verified.");
