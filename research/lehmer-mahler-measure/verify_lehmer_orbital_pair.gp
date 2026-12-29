\\ Exact field and adjoint denominators on Lehmer's degree-ten example.
check_pair_map() = {
  my(q=x^5+x^4-5*x^3-5*x^2+4*x+3, n=poldegree(q), pair_poly);
  my(lehmer=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1);
  my(ordered_pairs, diagonal, source, target, t, s, old_den, new_den);
  my(edge_count=n*(n-1)/2, W=matrix(edge_count,n), idx=0, gram);
  if(simplify(x^n*subst(q,x,x+1/x))!=lehmer, error("reciprocal lift"));
  if(polgalois(q)[1]!=n!, error("trace action is not symmetric"));

  ordered_pairs=polresultant(subst(q,x,y),subst(q,x,x-y),y);
  diagonal=2^n*subst(q,x,x/2);
  if(!issquare(simplify(ordered_pairs/diagonal),&pair_poly), error("pair resolvent"));
  pair_poly=pair_poly/pollead(pair_poly);
  if(poldegree(pair_poly)!=edge_count || !polisirreducible(pair_poly), error("pair field"));
  source=nfinit(q); target=nfinit(pair_poly);
  t=Mod(x,q); s=Mod(x,pair_poly);

  \\ Here s is the unnormalized sum of the two trace values. The adjoint
  \\ averages that sum over all pairs through the distinguished trace t.
  old_den=denominator(nfalgtobasis(target,s/2));
  new_den=denominator(nfalgtobasis(source,((n-2)*t+trace(t))/(n-1)));
  if(old_den!=2 || new_den!=n-1, error("denominators in the maximal orders"));

  for(i=1,n-1,for(j=i+1,n,idx++; W[idx,i]=1/2; W[idx,j]=1/2));
  gram=(n/edge_count)*W~*W;
  if(charpoly(gram)!=(x-1)*(x-(n-2)/(2*(n-1)))^(n-1), error("Gram spectrum"));
  print("Lehmer trace and pair fields have degrees ",n," and ",edge_count,
        ". Clearing integers are ",old_den," and ",new_den,
        ". The centered Gram eigenvalue is ",(n-2)/(2*(n-1)),".");
};
iferr(check_pair_map(),err,print(err);quit(1));
quit(0);
