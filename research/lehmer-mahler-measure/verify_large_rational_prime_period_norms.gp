\\ Exact checks of the divisor weights, local Frobenius and ratio norm product.
require(test, message) = if(!test, error(message));

check_divisor_weights(limit) = {
  for(n = 1, limit,
    my(weights = divisors(n), fac = factor(n));
    require(sum(i = 1, #weights, eulerphi(weights[i])) == n, "divisor mass");
    for(i = 1, matsize(fac)[1],
      my(p = fac[i,1], a = fac[i,2]);
      my(left = sum(j = 1, #weights,
        eulerphi(weights[j]) * valuation(n/weights[j], p)));
      require(left == sum(j = 1, a, n/p^j), "mean log cofactor at p");
    );
  );
  limit
};

check_local_types(P, bound) = {
  my(counts = [0,0,0], disc = poldisc(P));
  forprime(p = 3, bound,
    if(disc % p == 0, next);
    my(factors = factormod(P,p));
    for(i = 1, matsize(factors)[1],
      my(Q = factors[i,1], d = poldegree(Q), z = ffgen(Q, 'z));
      my(image = z^p, order = fforder(z));
      if(image == z,
        require(d == 1 && (p-1) % order == 0, "fixed residue");
        counts[1]++,
        if(image == 1/z,
          require(d == 2 && (p+1) % order == 0, "inverted residue");
          counts[2]++,
          require(image != z && image != 1/z, "moved residue");
          counts[3]++
        )
      );
    );
  );
  require(vecmin(counts) > 0, "missing local type");
  counts
};

check_ratio_norms(P, bound) = {
  my(d = poldegree(P), all_ratios = polresultant(P, y^d*subst(P,x,x/y),x));
  my(nontrivial = all_ratios/(y-1)^d);
  require(type(nontrivial) == "t_POL" && subst(nontrivial,y,1) != 0, "reduced");
  my(factors = factor(nontrivial));
  for(n = 1, bound,
    my(power = polresultant(P,y-x^n,x));
    my(squared_index = abs(poldisc(power)/poldisc(P)));
    my(product = 1);
    for(i = 1, matsize(factors)[1],
      my(Q = factors[i,1], degree = poldegree(Q));
      my(period = abs(polresultant(Q,y^n-1,y)), native = abs(subst(Q,y,1)));
      require(polcoef(Q,degree)==1 && abs(polcoef(Q,0))==1, "unit quotient");
      product *= (period/native)^factors[i,2];
    );
    require(product == squared_index, "product of Galois-orbit norms");
  );
  bound
};

print("Divisor-weight identities through ",check_divisor_weights(500));
P = x^4-x^3-x^2-x+1;
print("Quartic Salem residual factors, fixed/inverted/moved: ",check_local_types(P,149));
print("Ratio norm/discriminant identities: ",check_ratio_norms(P,25)+check_ratio_norms(x^3-x-1,25));

check_local_period_counts(limit) = {
  my(witness = vector(limit), chosen = [], counts = vector(limit));
  for(m = 2, limit,
    my(p = m^2+1);
    while(!isprime(p) || setsearch(chosen,p), p += m^2);
    witness[m] = p; chosen = setunion(chosen,[p]);
  );
  for(n = 1, limit,
    my(count = 2^(2*(2+valuation(n,2))));
    fordiv(n,m,
      if(m > 1,
        my(p = witness[m], depth = 1 + (m % 3));
        count *= p^(2*(depth+valuation(n/m,p)));
      );
    );
    forprime(p = 3, n+1,
      if(!setsearch(chosen,p) && n % (p-1) == 0,
        count *= p^(2*(1+valuation(n,p)));
      );
    );
    counts[n] = count;
  );
  for(n = 1, limit,
    my(exact = sumdiv(n,m,moebius(n/m)*counts[m]));
    require(exact >= 0 && exact % n == 0, "integral primitive orbit count");
    for(m = 1, n, require(gcd(counts[m],counts[n])==counts[gcd(m,n)],"strong divisibility"));
    if(n > 2 && isprime(n),
      require(counts[n]/counts[1]==witness[n]^(2*(1+n%3)),"distinct prime-period support");
    );
  );
  limit
};
print("Local strong divisibility, primitive orbits and prime supports through ",check_local_period_counts(60));
