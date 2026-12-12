\\ Run with gp -fq verify_marked_geodesic_counts.gp.
\\ Rows give the trace exponent, class-group order after squaring,
\\ 2-torsion in that subgroup, and predicted unoriented packet count.
cases = [[13, 3, 1, 2], [21, 15, 1, 8], [23, 6, 2, 4], [33, 96, 2, 49], [37, 112, 4, 58]];

check_case(row) = {
  my(m = row[1], phi = Mod(y, y^2-y-1));
  my(P = polresultant(y^2-y-1, x^2-(2+lift(phi^m))*x+1, y));
  if(poldegree(P) != 4 || !polisirreducible(P), error("quartic degree or irreducibility"));
  my(field_data = bnfinit(P, 1));
  if(bnfcertify(field_data) != 1, error("unconditional certification failed"));
  my(coords = bnfisunit(field_data, Mod(x, P)));
  if(#coords != 3 || gcd(abs(coords[1]), abs(coords[2])) != 1, error("imprimitive multiplier"));
  my(h = 1, fixed = 1);
  for(j = 1, #field_data.cyc,
    my(n = field_data.cyc[j] / gcd(2, field_data.cyc[j]));
    h *= n;
    fixed *= gcd(2, n);
  );
  my(count = (h+fixed)/2);
  if([h, fixed, count] != row[2..4], error("packet count mismatch"));
  print([m, field_data.disc, field_data.cyc, h, fixed, count]);
};

for(j = 1, #cases, check_case(cases[j]));
