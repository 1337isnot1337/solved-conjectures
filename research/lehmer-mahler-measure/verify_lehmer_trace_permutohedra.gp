\\ Integral points of the first eight trace permutohedra in Lehmer's actual field.
require(test, message) = if(!test, error(message));

pair_sums(p) = {
  my(n=poldegree(p), s, ordered=polresultant(subst(p,x,y),subst(p,x,x-y),y));
  my(diagonal=2^n*subst(p,x,x/2));
  require(issquare(simplify(ordered/diagonal),&s),"pair-sum resultant");
  s/pollead(s)
};

squarefree_part(p) = p/gcd(p,deriv(p));

compare_max(p,q) = {
  my(s=simplify(squarefree_part(p*q)), roots=polrootsreal(s), threshold);
  \\ The floating approximation only proposes a rational separating point.
  \\ All decisions use exact polynomial evaluation and Sturm counts.
  for(bits=2,90,
    threshold=(floor(roots[#roots]*2^bits)-1)/2^bits;
    if(subst(s,x,threshold)!=0 && polsturm(s,[threshold,+oo])==1,
      my(left=polsturm(squarefree_part(p),[threshold,+oo]));
      my(right=polsturm(squarefree_part(q),[threshold,+oo]));
      return(left-right)
    );
  );
  error("no rational isolating interval for the top root")
};

extreme_polynomials(w) = {
  my(p=charpoly(w), pairs=pair_sums(p));
  [p,subst(p,x,-x),pairs,subst(pairs,x,-x)]
};

main() = {
  my(q=x^5+x^4-5*x^3-5*x^2+4*x+3, n=poldegree(q), field=nfinit(q));
  my(t=Mod(x,q), z=vector(n,i,Mod(field.zk[i],q)));
  my(gram=matrix(n,n,i,k,trace(z[i]*z[k])), inverse=gram^-1);
  my(older=2, current=t, next, counts=vector(8));
  require(polgalois(q)[1]==120 && polsturm(q)==5,"Lehmer trace field");
  for(j=1,8,
    my(total=trace(current), budget=trace(current^2), choices, found=List());
    my(source_extreme=extreme_polynomials(current));
    \\ Cauchy-Schwarz gives |u_i|^2 <= budget*(gram^-1)_ii in this integral basis.
    choices=vector(n,i,my(r=sqrtint(floor(budget*inverse[i,i]))); [-r,r]);
    forvec(u=choices,
      if(u*gram*u~<=budget,
        my(value=sum(i=1,n,u[i]*z[i]));
        if(trace(value)==total,
          my(candidate=extreme_polynomials(value));
          if(vecmax(vector(4,k,compare_max(candidate[k],source_extreme[k])))<=0,
            listput(found,value)
          );
        );
      );
    );
    counts[j]=#found;
    require(sum(i=1,#found,found[i]==current)==1,"native point missing");
    if(j==8,require(sum(i=1,#found,found[i]==t^2-2)==1,"second power missing"));
    next=t*current-older; older=current; current=next;
  );
  require(counts==[1,1,1,1,1,1,1,4],"unexpected integral point count");
  my(square_root_trace=subst(q,x,x^2-2));
  require(polisirreducible(square_root_trace) && polsturm(square_root_trace)==10,
          "dependent half-power trace field");
  print("Lehmer integral point counts: ",counts,
        ". Its real half-power trace has degree ten and trace zero.");
};
iferr(main(),err,print(err);quit(1));
quit(0);
