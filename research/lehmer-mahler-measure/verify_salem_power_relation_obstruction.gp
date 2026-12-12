\\ Exact example with two norm-one factors and four degree-one places at 2 and 3.
check(ok, label) = if(!ok, error(label));
reciprocal_lift(f) = simplify(x^poldegree(f) * subst(f, x, x + 1/x));

{
  my(k = 5, t = 2, r = 2, m = k*t+r, primes = [2,3], aux = 5);
  my(coeffs = vector(m, j, Mod(if(j == 1, aux, 0), aux^2)));
  my(C = vector(m+1), modulus, left, Q0, Q, P, binary_ann);
  setrand(1);
  for(h = 1, #primes,
    my(p = primes[h], M = p^k+1, modulus_p = p^(16*r+1));
    my(z = ffprimroot(ffgen(ffinit(p,2*k,'y),'u))^(p^k-1));
    my(G = 1, ann = Mod(1,p)*(x-1), a = 1, Hp, target);
    check(fforder(z) == M, "norm-one order");
    for(i = 1, t,
      while(a%p == 0, a++);
      my(w = z^a, f = minpoly(w+1/w,'x), g = minpoly(w,'x));
      check(poldegree(f) == k && reciprocal_lift(f) == g, "trace lift");
      check(poldegree(gcd(ann,g)) == 0, "Frobenius orbit separation");
      ann *= g;
      G *= liftall(f);
      a++;
    );
    while(a%p == 0, a++);
    Hp = a-1;
    check(Hp >= t && (p != 2 || Hp == 2*t), "syndrome length");
    for(b = -Hp, Hp, check(subst(ann,x,z^b) == 0, "consecutive root"));
    check(poldegree(ann) == 2*k*t+1, "native dimension");
    if(p == 2, binary_ann = ann);
    target = G;
    for(j = 1, r, my(v = 1+p+p^4*j); target *= x-v-1/v);
    my(V = reciprocal_lift(target));
    for(j = 1, r,
      my(v = 1+p+p^4*j);
      for(idx = 1, 2,
        my(w = if(idx == 1,v,1/v));
        check(subst(V,x,w) == 0, "exact local model root");
        check(valuation(subst(deriv(V),x,w),p) < 8*r, "Hensel margin");
      );
    );
    for(j = 1, m,
      coeffs[j] = chinese(coeffs[j],Mod(polcoef(target,j-1),modulus_p));
    );
  );
  modulus = coeffs[1].mod;
  C[1] = 2; C[2] = x;
  for(j = 2, m, C[j+1] = x*C[j] - C[j-1]);
  left = x^m + sum(j = 1, m,lift(coeffs[j])*x^(j-1)) - C[m+1];
  Q0 = C[m+1];
  forstep(j = m-1, 0, -1,
    my(cc = polcoef(left,j), base = if(j == 0,1,C[j+1]));
    Q0 += centerlift(Mod(cc,modulus))*base;
    left -= cc*base;
  );
  check(left == 0, "Chebyshev coordinates");
  Q = Q0-(2*m+4)*modulus*C[m];
  P = reciprocal_lift(Q);
  check(polisirreducible(Q) && polisirreducible(P), "global irreducibility");
  check(polsturm(Q,[-2,2]) == m-1 && subst(Q,x,2) < 0, "Salem signature");
  for(h = 1, #primes,
    my(p = primes[h], fac = factorpadic(P,p,16*r+1));
    my(degs = vecsort(vector(matsize(fac)[1], j, poldegree(fac[j,1]))));
    check(degs == [1,1,1,1,10,10], "complete local factor degrees");
  );
  my(n = 2^k+1, count = sum(j = 0,2*t,binomial(n,j)));
  my(words = vectorsmall(count), pos = 0);
  my(cols = vector(n,j,subst(liftall(lift(Mod(x,binary_ann)^(j-1))),x,2)));
  for(j = 0, 2*t,
    forsubset([n,j], support,
      my(w = 0);
      for(i = 1, #support, w = bitxor(w,cols[support[i]]));
      pos++; words[pos] = w;
    );
  );
  check(pos == count && #Set(words) == count, "all binary word sums distinct");
  print("Degree ",2*m," Salem lift: local degrees 1,1,1,1,10,10 at 2 and 3.");
  print("Native dimensions ",2*k*t+1,"; periods 33 and 244; ",count," binary words distinguished.");
}
