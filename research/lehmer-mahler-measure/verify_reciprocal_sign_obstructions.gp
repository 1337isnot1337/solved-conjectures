\\ Obstruct every convex combination of individual signed lifts on odd-order roots.
\\ Each input row is [conductor, exponents of the phases, mixture multiplicity].

orbit_product(atom, center, symcount, pluscount) = {
  my(d = atom[1], indices = atom[2], n = #indices, modulus = polcyclo(d));
  my(answer = 1, count = 0);
  for (word = 0, 4^n - 1,
    my(bits = word, signed_sum = center, symmetric = 0, positive = 0);
    for (j = 1, n,
      my(digit = bits % 4, a = 1 - 2*(digit % 2), b = 1 - 2*(digit \ 2));
      bits = bits \ 4;
      if (a == b, symmetric++; if (a == 1, positive++));
      signed_sum += a*x^indices[j] + b*x^((-indices[j]) % d);
    );
    if (symmetric == symcount && positive == pluscount,
      answer *= abs(polresultant(modulus, signed_sum));
      count++;
    );
  );
  return([answer, count]);
};

certify(atoms, center) = {
  my(n = #(atoms[1][2]), common = lcm(vector(#atoms, j, eulerphi(atoms[j][1]))));
  my(total = sum(j = 1, #atoms, atoms[j][3]), cases = 0);
  for (symmetric = 0, n, for (positive = 0, symmetric,
    my(lhs = 1, count = binomial(n,symmetric)*binomial(symmetric,positive)*2^(n-symmetric));
    for (j = 1, #atoms,
      my(atom = atoms[j], value = orbit_product(atom, center, symmetric, positive));
      if (value[2] != count, error("incorrect signed orbit size"));
      lhs *= value[1]^(atom[3]*common/eulerphi(atom[1]));
    );
    if (lhs <= 2^(count*common*total), error("threshold failed", [symmetric, positive]));
    cases++;
  ));
  print(n, " reciprocal pairs, center coefficient ", center, ": all ", cases, " sign classes exceed 2");
};

nine = [[3,[0,0,1,1],240], [3,[1,1,1,1],50], [9,[0,0,0,1],124], [9,[0,1,3,3],51], [15,[0,0,1,4],279], [15,[1,1,4,4],111], [15,[1,4,6,6],145]];
ten = [[3,[0,0,0,0,1],263], [3,[0,0,1,1,1],503], [5,[0,0,1,1,2],234]];
certify(nine, 1);
certify(ten, 0);

\\ Four pairs without the center when pair signs are averaged uniformly.
certify_uniform_four() = {
  my(atoms = [[3,[0,0,0,1],2], [3,[0,1,1,1],3]]);
  for (s = 0, 4,
    my(lhs = 1, count = binomial(4,s)*16);
    for (j = 1, #atoms,
      my(atom = atoms[j], val = 1, terms = 0);
      for (p = 0, s,
        my(block = orbit_product(atom, 0, s, p));
        val *= block[1]; terms += block[2];
      );
      if (terms != count, error("incorrect count for uniform signs"));
      lhs *= val^atom[3];
    );
    if (lhs <= 2^(2*5*count), error("uniform signed threshold failed", s));
  );
  print("4 centerless pairs: all 5 uniform pair-sign tests exceed 2");
};
certify_uniform_four();
