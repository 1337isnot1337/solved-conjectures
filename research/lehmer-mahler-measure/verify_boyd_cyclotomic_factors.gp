\\ Classify every cyclotomic root of B(X,X^n), including its multiplicity.
\\ The arc estimate in the accompanying note bounds the order by 30.

{
  my(orders = [7, 12, 30], residues = [[2, 4], [4, 7], [11, 18]]);
  for(m = 1, 30,
    my(z = Mod(x, polcyclo(m)), actual = List());
    for(k = 0, m - 1,
      my(w = z^k);
      my(value = (1 + z) * (1 + z * w^2) + (1 + z + z^2) * w);
      if(value != 0, next);
      listput(actual, k);
      my(dx = 1 + (1 + 2*z) * (w + w^2));
      my(dy = 2*z*(1 + z)*w + 1 + z + z^2);
      if(dy == 0, error("ramified branch at order ", m));
      my(critical_exponent = lift(-z * dx / (w * dy)));
      if(poldegree(critical_exponent) < 1,
        error("rational exponent requires a separate multiplicity test at ", m));
    );
    my(i = setsearch(orders, m));
    my(expected = if(i, residues[i], []));
    if(Vec(actual) != expected, error("residue mismatch at order ", m));
  );
  print("Cyclotomic factors and simplicity verified for all 30 candidate orders.");
}
