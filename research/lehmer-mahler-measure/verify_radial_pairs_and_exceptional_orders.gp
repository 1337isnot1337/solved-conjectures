require(test, message) = if(!test, error(message));
reversepol(P) = Polrev(Vec(P));

checkrows() = {
  my(inside = [1/2, 2*(3+4*I)/15, 2*(3-4*I)/15]);
  my(outside = apply(z -> 1/conj(z), inside));
  my(roots = concat(concat(inside, outside), [I, -I]));
  my(d = #roots, h = #inside, V = matrix(d, d, i, j, roots[i]^(j-1)));
  my(A = prod(i=1, d, x-roots[i]), B = V);
  A /= content(A);
  require(pollead(A)>1 && vecmax(apply(c -> denominator(c), Vec(A)))==1, "nonmonic integral input");
  require(poldisc(A)==pollead(A)^(2*d-2)*matdet(V)^2, "leading coefficient in discriminant");
  for(i=1, h,
    for(j=1, d, B[h+i,j]=(V[h+i,j]-V[i,j])/(outside[i]-inside[i]));
  );
  require(matdet(B)*prod(i=1,h,outside[i]-inside[i])==matdet(V), "simultaneous divided rows");
  print("Exact nonmonic determinant with ", h, " disjoint radial pairs");
};

checkfamily(limit) = {
  my(Q = 1, checks = 0);
  for(m=1, limit,
    Q *= polcyclo(m);
    my(a = if(polcoef(Q,poldegree(Q)-1)==1, 2, 1));
    my(P = 1+x^2*(x-a)*Q, factors = factor(P)[,1], found = 0);
    require(polcoef(P,0)==1 && polcoef(P,1)==0 && polcoef(P,poldegree(P)-1)!=0, "asymmetric endpoints");
    for(i=1, #factors,
      my(F = factors[i], rev = reversepol(F));
      if(F==rev || F==-rev, next);
      found++;
      require(abs(polcoef(F,0))==1 && pollead(F)==1, "nonreciprocal unit");
      for(q=1, m,
        require(abs(polresultant(F, polcyclo(q)))==1 && abs(polresultant(F, x^q-1))==1, "both unit conditions");
        checks++;
      );
    );
    require(found>0, "nonreciprocal factor exists");
  );
  print("Verified both unit conditions at ", checks, " factor-order pairs through m=", limit);
};

checkrows();
checkfamily(24);
