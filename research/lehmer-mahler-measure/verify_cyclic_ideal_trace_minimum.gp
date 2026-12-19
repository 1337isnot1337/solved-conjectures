require(test, message) = if(!test, error(message));

\\ Translation and overall sign fix a first positive term at exponent zero.
check_signed(size, previous, val, invval, u, v, q) = {
  if(size==0,
    require(val!=0 || invval!=0, "short signed vector passes both evaluations");
    return(1);
  );
  my(tested=0);
  for(i=previous+1, q-size,
    forstep(signvalue=-1, 1, 2,
      tested += check_signed(size-1,i,val+signvalue*u^i,invval+signvalue*v^i,u,v,q);
    );
  );
  tested
};

check() = {
  my(q=29, ell=59, u=Mod(3,ell), v=1/u, tested=0);
  require(znorder(u)==q && lift(v)==20, "inverse residue kernels");
  my(G=1+x+x^3+x^5+x^6, z=Mod(x,polcyclo(q)), t=z+1/z);
  my(F=minpoly(t,y), b=y^3+y^2-3*y-1);
  require(subst(G,x,u)==0 && subst(G,x,v)==0, "ideal membership");
  require(subst(G,x,z)==z^3*subst(b,y,t), "real generator");
  require(polresultant(F,b)==ell && polresultant(polcyclo(q),G)==ell^2, "principal index");
  require((q*5-25)/(q-1)==30/7, "exhibited vector energy");
  for(size=1,4,tested+=check_signed(size-1,0,1,1,u,v,q));
  for(i=0,q-1,
    forstep(signvalue=-1,1,2,
      require(2+signvalue*u^i!=0 || 2+signvalue*v^i!=0, "magnitude-two term with one more site");
    );
  );
  my(Q=b^2+(y+3)*F^2, P=x^q*subst(Q,y,x+1/x));
  require(poldegree(P)==2*q && polisirreducible(P), "irreducible reciprocal presentation");
  require(polsturm(Q,[-2,2])==0 && subst(P,x,z)==subst(b,y,t)^2, "positive trace and squared ideal");
  require(polresultant(P,polcyclo(q))==ell^4, "squared ideal index");
  print("Checked ",tested," signed vectors up to rotations and sign, minimum 30/7, and index 59^4 for the degree-58 presentation.");
};

check();
