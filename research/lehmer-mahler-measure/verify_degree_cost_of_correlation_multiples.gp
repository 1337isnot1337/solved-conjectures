\\ Exact checks for the positive masks and rounded Salem trace construction.
check(test, label) = { if(!test, error(label)) };
tracepoly(n, y) = { if(n == 0, 1, 2 * polchebyshev(n, 1, y/2)) };

check_mask(q, v) = {
  my(s = 1/q, a = s^2, mask = 1-x, base = 1-polchebyshev(q, 1, x));
  for(j = 1, v-1,
    mask -= a*base^j;
    a *= (j^2-s^2)/((j+1)*(2*j+1));
  );
  check(valuation(subst(mask, x, 1+x), x) == v, "angle zero multiplicity");
  my(n = poldegree(mask), ref = z^n*(1-(z+1/z)/2));
  my(circle = simplify(z^n*subst(mask, x, (z+1/z)/2)));
  my(werror = vecsum(abs(Vec(simplify(circle-ref)))));
  check(werror < 5/q^2, "Wiener error");
  check(valuation(subst(circle, z, 1+z), z) == 2*v, "Laurent zero multiplicity");
  for(k = 0, 80, check(subst(mask, x, (k-40)/40) >= 0, "positive mask"));
};

check_salem(d) = {
  my(sites = vector(d-1, j, -2+4*j/d), L = 10^(2*d));
  my(A = prod(j = 1, d-1, x-sites[j]));
  my(p = tracepoly(d,x)-L*A, rem = p-(x^d+2));
  forstep(j = d-1, 0, -1,
    my(b = polcoef(rem,j), c = tracepoly(j,x));
    p += (4*round(b/4)-b)*c;
    rem -= b*c;
  );
  check(rem == 0 && lift(Mod(p,4)) == x^d+2, "Eisenstein rounding");
  my(gap = 1/(10*d));
  for(j = 1, d-1,
    check(subst(p,x,sites[j]-gap)*subst(p,x,sites[j]+gap) < 0, "trace bracket");
  );
  check(-polcoef(p,d-1)-2*(d-1) > 2, "remaining trace");
  my(S = simplify(z^d*subst(p,x,z+1/z)));
  check(polisirreducible(p) && polisirreducible(S), "irreducible reciprocal lift");
  check(polrecip(S) == S, "reciprocity");
};

{
  for(q = 2, 10, for(v = 1, 8, check_mask(q,v)));
  for(d = 3, 10, check_salem(d));
  print("72 exact positive masks and 8 irreducible Salem trace lifts passed.");
}
