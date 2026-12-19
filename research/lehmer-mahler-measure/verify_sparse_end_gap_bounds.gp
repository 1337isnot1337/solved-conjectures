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

\\ A genuine pair of distinct witnesses and the power extraction exception.
{
  my(h=x^4-x^3-x^2-x+1, rows=[[1,4,-1,1,-2],[2,3,1,1,-2],[2,10,-1,1,-3],[3,10,1,1,-5]]);
  my(forms=List(),pairs=0,branches=0);
  for(i=1,#rows,
    my(r=rows[i],a=r[1],b=r[2],s=r[3],A=r[4],B=r[5]);
    my(f=A+B*x^a+s*x^b*(B+A*x^a));
    if(f%h!=0 || deriv(f)%h==0,error("rectangle factor or multiplicity"));
    listput(forms,f)
  );
  if(forms[1]!=(1-x)*h || forms[2]!=(1+x)*h,error("two nonscalar-associated hosts"));
  for(i=1,#forms,for(j=1,i-1,
    if(gcd(forms[i],forms[j])%h!=0 || forms[i]==forms[j] || forms[i]==-forms[j],error("shared Salem factor"));
    pairs++
  ));
  for(b=3,28,
    my(N=2*x-1,D=x-2,f=D*x^b-N);
    for(hp=2,5,
      my(w=D^hp*x^(hp*b)-N^hp);
      my(lifted=subst(w,x,x^hp), branch=subst(D,x,x^hp)*x^(hp*b)-subst(N,x,x^hp));
      if(w%f!=0 || lifted%branch!=0 || poldegree(gcd(lifted/branch,branch))!=0,error("recovering a primitive graph branch"));
      branches++
    )
  );
  print(pairs," distinct four-term witness pairs and ",branches," common-power graph sections passed.")
}

{
  my(checks=0);
  forstep(r=-3,3,1,for(d=1,3,if(r==0 || abs(r)==d || gcd(r,d)>1,next);
    forstep(sig=-1,1,2,for(j=1,6,
      my(t=x^j, P=r*d+sig*(d^2-r^2)*t-r*d*t^2, B=d^2-r^2*t^2);
      if(P*subst(P,x,1/x)!=B*subst(B,x,1/x),error("five-term graph inversion"));
      if(P+y*B!=(d-sig*r*t)*(r+sig*d*t+y*(d+sig*r*t)),error("wrong surviving rectangle"));
      checks++
    ))
  ));
  print(checks," binomial-trinomial graph factorizations passed.")
}

\\ Exact trace generators and power orders in both signs of the Salem family.
{
  my(checks=[0,0], limit=23);
  my(c=vector(limit+2));
  c[1]=2; c[2]=x;
  for(j=2,limit+1,c[j+1]=x*c[j]-c[j-1]);
  forstep(s=-1,1,2,for(B=2,4,for(b=3,limit,
    my(f=1-B*x+s*x^b*(x-B), fac=factor(f));
    for(row=1,matsize(fac)[1],
      my(h=fac[row,1],n=poldegree(h));
      if(n<4 || n%2 || poliscyclo(h),next);
      my(e=n/2,q=polcoef(h,e)+sum(j=1,e,polcoef(h,e+j)*c[j+1]));
      if(x^e*subst(q,x,x+1/x)!=h,next);
      if(polsturm(q,[-2,2])!=e-1 || polsturm(q,[2,+oo])!=1,next);
      my(p=Mod((2*s+c[b+2])/B^2,q), small=Mod(c[b],q), large=Mod(c[b+2],q));
      if(denominator(lift(p))!=1 || p!=2*s+small,error("two integral Pisot generators"));
      my(m=minpoly(p), span=if(s==1,[0,1],[-1,0]));
      if(poldegree(m)!=e || polsturm(m,span)!=e-1 || polsturm(m,[1,+oo])!=1,error("Pisot signature"));
      my(gens=[p,small,large],det=vector(3));
      for(i=1,3,
        my(powers=vector(e,j,lift(gens[i]^(j-1))));
        det[i]=abs(matdet(matrix(e,e,l,j,polcoef(powers[j],l-1))))
      );
      if(det[2]!=det[1] || det[3]!=B^(e*(e-1))*det[1],error("power-order indices"));
      checks[(s+3)/2]++
    )
  )));
  if(vecmin(checks)<20,error("insufficient coverage of signed Pisot generators"));
  print(checks," signed Salem traces passed the Pisot, Sturm and order-index checks.")
}
