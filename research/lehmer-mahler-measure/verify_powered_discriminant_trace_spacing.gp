\\ Run with gp -fq verify_powered_discriminant_trace_spacing.gp.
check(ok, msg) = if(!ok, error(msg));

cheb(t, m) = {
  my(prev = 2, cur = t, next);
  if(m == 0, return(prev));
  for(j = 2, m, next = t*cur-prev; prev = cur; cur = next);
  return(cur);
};

tracecontent(Q, m) = {
  my(u = cheb(Mod(x, Q), m), v = Mod(1, Q), d = poldegree(Q), g = d);
  for(j = 1, d-1, v *= u; g = gcd(g, trace(v)));
  return(g);
};

residue_count(F, p) = {
  my(factors = factormod(F, p));
  return(sum(j = 1, matsize(factors)[1], poldegree(factors[j, 1])));
};

fibre_content(F, p) = {
  my(factors = factormod(F, p));
  return(gcd(vector(matsize(factors)[1], j, factors[j, 2])));
};

test_saturation(Q, p) = {
  my(d = poldegree(Q), tests = 0, t = Mod(x, Q));
  for(m = 1, 7,
    my(fibres = fibre_content(charpoly(cheb(t, m), y), p));
    for(a = 1, valuation(d, p),
      for(k = 0, a,
        my(divides = tracecontent(Q, m*p^k) % p^a == 0);
        if(divides, check(fibres % p^a == 0, "necessary fibre multiplicity"));
        if(k >= a-1, check(divides == (fibres % p^a == 0), "exact saturation"));
        tests++;
      );
    );
  );
  return(tests);
};

test_energy(Q, primes) = {
  my(d = poldegree(Q), N = 2*d, P = x^d*subst(Q, x, x+1/x));
  my(field = nfinit(P), z = Mod(x, P), tests = 0, sharp = 0);
  for(j = 1, #primes,
    my(p = primes[j], dec = idealprimedec(field, p));
    my(a = sum(i = 1, #dec, dec[i][4])/N);
    check(valuation(poldisc(P), p) >= N*(1-a), "native different bound");
    for(m = 1, 20,
      my(Pm = charpoly(z^m, y), r = residue_count(Pm, p), disc = poldisc(Pm));
      my(v = valuation(disc, p), bound = max(0, N*(N*a^2/r-a)));
      check(disc != 0 && v >= bound, "powered discriminant energy");
      if(bound > 0 && v == bound, sharp++);
      my(g = p^valuation(tracecontent(Q, m), p));
      check(r*g <= N, "oriented fibre count from trace content");
      if(m % p == 0,
        check(r == residue_count(charpoly(z^(m/p), y), p), "Frobenius bijection");
      );
      tests++;
    );
  );
  return([tests, sharp]);
};

run() = {
  my(saturation = 0, energy = 0, sharp = 0);
  for(j = 1, 4,
    my(p = [2, 2, 3, 3][j], d = [4, 8, 6, 9][j]);
    saturation += test_saturation(x^d+p*x+p, p);
    saturation += test_saturation((x-1)^d+p*x^(d-1)+p, p);
  );
  for(a = 2, 4,
    my(p = 3, d = p^a, Q = x^(d-1)*(x-p));
    check(valuation(cheb(p, p^(a-2)), p) == a-1, "sharp pre-saturation digit");
    check(tracecontent(Q, p^(a-2)) % p^a != 0, "one level too early");
    check(tracecontent(Q, p^(a-1)) % p^a == 0, "sharp saturation level");
  );
  my(examples = [x^3-4*x-1, x^4+2*x+2, x^5+x^4-5*x^3-5*x^2+4*x+3]);
  for(i = 1, #examples,
    my(result = test_energy(examples[i], [2, 3, 5, 7, 11]));
    energy += result[1];
    sharp += result[2];
  );
  check(sharp > 0, "positive exact local equality");
  print(saturation, " exact trace-content checks; ", energy,
        " local energy checks, including ", sharp, " positive equalities.");
};
run()
