\\ Direct cyclic constraint matrices over arbitrary finite cyclic color groups.
filter_rows(f, ell) = {
  my(coeffs = vector(ell));
  for(i = 0, poldegree(f), coeffs[1 + i % ell] += polcoef(f, i));
  matrix(ell, ell, i, j, coeffs[1 + (j-i) % ell])
};

color_count(rows, q) = {
  my(n = matsize(rows)[2]);
  abs(matdet(mathnf(matconcat([rows~, q * matid(n)]))))
};

real_cycle_polynomial(ell) = {
  my(prev = 2, current = x, value = 1);
  for(j = 1, (ell-1)/2,
    value += current;
    [prev,current] = [current,x*current-prev]
  );
  value
};

cyclic_rows(ell,u,v) = matconcat([filter_rows(u,ell); filter_rows(v,ell); matrix(1,ell,i,j,1)]);

check_cycle(ell, u, v, tracepoly, padding) = {
  my(base = cyclic_rows(ell,u,v));
  my(reflect = matrix(ell,ell,i,j,(i+j-2) % ell == 0));
  my(plus = matconcat([base; reflect-matid(ell)]));
  my(minus = matconcat([base; reflect+matid(ell)]));
  my(realpoly = real_cycle_polynomial(ell), order = abs(polresultant(realpoly,tracepoly)));
  my(t = Mod(x,tracepoly), n = poldegree(tracepoly));
  my(mul = matrix(n,n,i,j,polcoef(lift(subst(realpoly,x,t)*t^(j-1)),i-1)));
  my(qs = Set(concat([1,2,4,6,order,2*order,ell,ell^2,ell*order], Vec(factor(order)[,1]))));
  if(gcd(order,ell) != 1, error("unexpected ramification at cycle prime"));
  for(j = 1, #qs,
    my(q = qs[j], section = color_count(mul,q), g = gcd(q,ell));
    if(color_count(base,q) != g^padding*section^2 ||
       color_count(plus,q) != g^ceil(padding/2)*section ||
       color_count(minus,q) != g^floor(padding/2)*section,
       error("color sections disagree at ", [ell,q,padding]));
    if(q == order && section != order, error("saturation failed"));
  );
  #qs
};

check_substitution(ell,u,v,q,k) = {
  my(base = cyclic_rows(ell,u,v), liftrows = cyclic_rows(ell,subst(u,x,x^k),subst(v,x,x^k)));
  my(reflect = matrix(ell,ell,i,j,(i+j-2) % ell == 0));
  my(b = gcd(q,gcd(subst(u,x,1),subst(v,x,1))));
  for(sign=-1,1,
    my(extra = reflect-sign*matid(ell));
    my(countrow = if(sign, matconcat([liftrows; extra]), liftrows));
    my(orig = if(sign, matconcat([base; extra]),base));
    my(expected = if(k % ell,color_count(orig,q),b^if(sign,(ell-1)/2,ell-1)));
    if(color_count(countrow,q) != expected,error("substitution failed"))
  )
};

{
  my(tracepoly=x^2-x-3, h=x^4-x^3-x^2-x+1);
  my(u=h*(1-x^4), v=h*(1+x^8), checked=0);
  for(padding=0,3,
    if(vecmax(abs(Vec(u))) != 1 || vecmax(abs(Vec(v))) != 1, error("signed filters"));
    forprime(ell=17,31, checked += check_cycle(ell,u,v,tracepoly,padding));
    forstep(k=2,17,15,check_substitution(17,u,v,34,k));
    u *= 1-x^(16*2^padding);
    v *= 1-x^(16*2^padding)
  );
  print("Full and reflected coloring counts passed on ",checked," prime/alphabet/padding triples.")
}
