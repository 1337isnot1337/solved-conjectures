\\ Exact tests for normalized traces and a family with an integral projection.
require(condition, label) = if(!condition, error(label));

cheb(j, value) = {
  my(previous=2, current=value, next);
  if(j==0, return(previous));
  for(i=2, j,
    next=value*current-previous;
    previous=current;
    current=next;
  );
  current
};

check_family(p) = {
  my(q=cheb(p,x)-p*cheb(p-1,x), xmod=Mod(x,q), d=poldegree(q), liftpoly);
  my(trace_vector, order_trace);
  require(poldegree(q)==p && pollead(q)==1, "trace degree");
  require(lift(Mod(q,p))==lift(Mod(x^p,p)), "Frobenius shape");
  require(valuation(polcoef(q,0),p)==1, "Eisenstein constant");
  require(polisirreducible(q), "global trace irreducibility");
  require(polsturm(q, [-2,2])==p-1 && subst(q,x,2)<0, "Salem signature");
  liftpoly=x^(2*p)+1-p*(x^(2*p-1)+x);
  require(polisirreducible(liftpoly), "reciprocal lift irreducibility");
  require(subst(liftpoly,x,p)<0 && subst(liftpoly,x,p+1)>0, "exterior root bracket");
  trace_vector=Vec(vector(d,k,trace(xmod^(k-1))));
  require(gcd(trace_vector)==p, "integral normalized trace on the power basis");
  for(a=1,4,
    order_trace=vector(d-1,k,trace(cheb(a*k,xmod)));
    require(gcd(concat([p],order_trace))==p, "every indicated power order");
  );
};

check_residue_multiplicity(q, a) = {
  my(n=poldegree(q), t=Mod(x,q), value=cheb(a,t), f=minpoly(value));
  my(g, fac, mult);
  require(poldegree(f)==n, "power-reduced input");
  g=gcd(concat([n],vector(n-1,j,trace(cheb(j,value)))));
  fac=factor(g);
  for(i=1,matsize(fac)[1],
    mult=factormod(f,fac[i,1])[,2];
    require(gcd(Vec(mult)) % (fac[i,1]^fac[i,2])==0, "all residue multiplicities");
  );
  g
};

forprime(p=3,31,check_family(p));
print("Checked 10 totally ramified Salem trace fields and 40 power orders.");
{
  my(q=x^5+x^4-5*x^3-5*x^2+4*x+3, inputs=0, nontrivial=0);
  for(a=1,64,
    my(g=check_residue_multiplicity(q,a));
    if(g>1,nontrivial++);
    inputs++;
  );
  forprime(p=3,19,
    my(f=cheb(p,x)-p*cheb(p-1,x));
    for(a=1,4,
      require(check_residue_multiplicity(f,a)==p, "ramified trace content");
      inputs++; nontrivial++;
    );
  );
  print("Checked residue multiplicities for ",inputs," powers (",nontrivial," with nonunit content).");
}
