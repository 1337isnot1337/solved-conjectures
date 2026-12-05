\\ The complete set of powers whose hull has a unique integral point for Lehmer's number.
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
  \\ Representatives of the five trace residues; their translates work at every k >= 8.
  my(reps=[0*t,t^2-2,t^4-4*t^2-t+2,3-t^2+t,3-t^2]);
  for(i=1,5,
    require(trace(reps[i])==i-1 && polsturm(minpoly(reps[i]),[-oo,-3])==0,
            "trace residue or conjugate lower bound");
  );
  older=2; current=t;
  for(k=1,22,
    if(k>=8 && k<22,
      my(s=trace(current), rep=reps[1+(s%5)]+floor(s/5));
      my(out=extreme_polynomials(rep), src=extreme_polynomials(current));
      require(trace(rep)==s && vecmax(vector(4,i,compare_max(out[i],src[i])))<0,
              "translated representative must be strictly interior");
    );
    if(k==22,require(polsturm(charpoly(current),[35,+oo])==1,
                     "expanding coordinate for all subsequent powers"));
    next=t*current-older; older=current; current=next;
  );
  \\ For k>=22 the expanding coordinate increases and exceeds 35. The other
  \\ four exceed -2, giving trace >27. The translated rep is everywhere >2.
  my(square_root_trace=subst(q,x,x^2-2));
  require(polisirreducible(square_root_trace) && polsturm(square_root_trace)==10,
          "dependent half-power trace field");
  print("Lehmer integral point counts: ",counts,
        ". Exactly powers 1 through 7 have a unique point; every later hull has an integral interior.",
        " Its real half-power trace has degree ten and trace zero.");
};
iferr(main(),err,print(err);quit(1));
quit(0);
