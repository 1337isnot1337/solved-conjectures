\\ The exact trace congruences for the two primitive order-17 orbits.
my_factors = [x^8+x^5+x^4+x^3+1, x^8+x^7+x^6+x^4+x^2+x+1];
square_seeds = [x^2+x+1, x^4+x^3-2*x^2+x+1, x^6+x^5+x^3+x+1];
tested = 0;
{
  if (Mod(1,2) * (my_factors[1]*my_factors[2]-polcyclo(17)) != 0,
    error("incorrect order-17 factorization")
  );
  for (i=1, #my_factors,
    if (!polisirreducible(Mod(1,2)*my_factors[i]),
      error("factor is reducible over the residue field")
    );
    for (j=1, #square_seeds,
      my(base=my_factors[i]*square_seeds[j]^2, degree=poldegree(base));
      my(P=base+2*x^(degree/2), alpha=Mod(x,P));
      if (!polisirreducible(P) || polrecip(P) != P,
        error("example is not reciprocal irreducible")
      );
      forprime (p=2, 500,
        if (p != 17,
          my(difference=trace(alpha^p)-trace(alpha));
          if (difference % p || (difference % 2) != (kronecker(p,17) == -1),
            error("trace discrepancy at ", [i,j,p])
          );
          tested++;
        );
      );
    );
  );
}
print(tested, " exact prime trace congruences verified on six reciprocal irreducibles");
