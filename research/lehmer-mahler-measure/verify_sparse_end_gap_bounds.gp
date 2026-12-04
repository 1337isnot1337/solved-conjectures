\\ Check numerical constants with rational arithmetic and exercise the residue
\\ decomposition on sample sections where nontrivial dyadic extraction occurs.

check_factors(P, lower_bound) = {
  my(factors = factor(P), maximum_packet = 1);
  for(i = 1, matsize(factors)[1],
    my(f = factors[i, 1], d = poldegree(f));
    if(poliscyclo(f), next);
    if(d < lower_bound, error("degree bound failed for ", f, " in ", P));
    my(K = 1);
    while(sum(j = 0, d, if(j % (2*K), abs(polcoef(f,j)), 0)) == 0, K *= 2);
    my(g = sum(j = 0, d/K, polcoef(f, j*K) * x^j));
    for(r = 0, K-1,
      my(slice = sum(j = 0, (poldegree(P)-r)\K, polcoef(P, j*K+r) * x^j));
      if(slice % g, error("dyadic residue fails for ", f, ", residue ", r));
    );
    maximum_packet = max(maximum_packet, K);
  );
  return(maximum_packet);
}

{
  if(400^4 >= 2^35 || (5/4)^40 * (1-4/5) <= 3 ||
     3*(1+5/4)*(1+(5/4)^2) >= 32 || 23/800 <= 1/35 ||
     31/(100*70*5!) != 31/840000, error("five-term constants"));
  if(768 >= 2^10 || (5/4)^64 * (1-4/5) <= 6 ||
     6*(1+5/4)*(1+(5/4)^2) >= 64 || 43/1536 <= 1/40,
     error("figure-eight constants"));
  my(inputs = [[0,1,3], [0,2,3,8], [0,1,4,7,8], [0,1,2,74,77]],
     count_signed = 0, count_fillings = 0, largest_packet = 1);
  for(i = 1, #inputs,
    my(exponents = inputs[i], k = #exponents);
    for(mask = 0, 2^(k-1)-1,
      my(P = x^exponents[k] + sum(j = 1, k-1,
                      (1-2*bittest(mask,j-1))*x^exponents[j]));
      for(h = 1, if(i == 4, 1, 4),
        my(Q = subst(P, x, x^h));
        largest_packet = max(largest_packet, check_factors(Q, poldegree(Q)/70));
        count_signed++;
      );
    );
  );
  if(largest_packet < 4, error("expected a nontrivial dyadic packet"));
  for(p = 1, 22, for(q = 1, 7,
    if(gcd(p,q)>1 || p==2*q || p==4*q, next);
    my(H = max(p,4*q), exponents = vecsort([p,2*q,4*q]));
    if(H-exponents[1] < H/2, error("third exponent gap"));
    forstep(sign_L = -1, 1, 2,
      my(P = sign_L*(x^(H+p)+x^(H-p)) - x^(H+4*q) - x^(H-4*q)
                              + x^(H+2*q) + x^(H-2*q) + 2*x^H);
      check_factors(P, H/80);
      count_fillings++;
    );
  ));
  print("Exact constants and residue slices passed on ", count_signed,
        " signed sections and ", count_fillings, " figure-eight sections.");
}

\\ The finite monomial map in the four-vertex case and the extra fifth term.
{
  my(coeffs=[-2,-1,1,2], comparisons=0, salems=0);
  for(i=1,#coeffs,for(j=1,#coeffs,for(k=1,#coeffs,for(l=1,#coeffs,
    my(A=coeffs[i],B=coeffs[j],C=coeffs[k],D=coeffs[l]);
    if(A*D==B*C,next);
    my(form=A+B*x+C*y+D*x*y, inv=D+C*x+B*y+A*x*y);
    my(share=polresultant(form,inv,y)==0);
    if(share!=(form==inv || form==-inv),error("inversion test for a bilinear form"));
    comparisons++
  ))));
  for(b=3,52,
    my(s=x^b*(x-2)+1-2*x, host=(1+2*x)*s);
    if(host!=1-4*x^2-2*x^b-3*x^(b+1)+2*x^(b+2),error("five-term cancellation"));
    my(factors=factor(host), found=0);
    for(j=1,matsize(factors)[1],
      my(f=factors[j,1],d=poldegree(f));
      if(subst(f,x,2)*subst(f,x,5/2)>=0,next);
      if(d<4 || Vecrev(f)!=Vec(f) || factors[j,2]!=1,error("reciprocal Salem factor"));
      found++
    );
    if(found!=1,error("the expanding Salem root is not isolated"));
    salems++
  );
  my(radicals=0);
  for(A=2,9,
    my(q=x^4-A*x^3+x^2-A*x+1, p=x^5+(1-A^2)*x^3+(1-A^2)*x+A);
    if(!polisirreducible(q) || q*(x+A)!=p,error("normalized four-term Salem witness"));
    for(m=1,9,
      my(h=subst(p,x,x^m), exps=select(i->polcoef(h,i)!=0,[0..poldegree(h)]));
      if(gcd(exps)!=m || poldegree(h)/m!=5,error("normalized host width"));
      if(subst(q,x,x^m)!=gcd(h,subst(q,x,x^m)),error("the radial factor was lost"));
      radicals++
    )
  );
  print(comparisons," bilinear inversions, ",salems," five-term Salem hosts and ",radicals," normalized radical sections passed.")
}
