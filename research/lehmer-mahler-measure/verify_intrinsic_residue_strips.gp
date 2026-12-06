\\ PARI/GP. Run with gp -fq verify_intrinsic_residue_strips.gp.
\\ residue_strip(P, a, r) returns [step, shift, multiplier] or [].
\\ P must satisfy the hypotheses in the accompanying proof, with variable x.

cyclotomics_to_degree(d) = {
  my(orders = select(j -> eulerphi(j) <= d, vector(2*d^2, j, j)));
  vector(#orders, j, polcyclo(orders[j]));
}

kernel_basis(basis, relations) = {
  my(coordinates = matker(relations));
  vector(matsize(coordinates)[2], j,
    sum(i = 1, #basis, basis[i]*coordinates[i,j]));
}

cyclotomic_member(basis, cyclotomics) = {
  if(#basis == 0, return(0));
  my(common = basis[1]);
  for(i = 2, #basis, common = gcd(common, basis[i]));
  common /= pollead(common);
  if(common != 1 && !poliscycloprod(common), return(0));
  my(reduced = vector(#basis, i, basis[i]/common));
  my(d = vecmax(vector(#basis, i, poldegree(reduced[i]))));
  my(coefs = matrix(d+1, #basis, i, j, polcoef(reduced[j], i-1)));
  my(constant = vector(d+1, i, i==1)~);
  if(#matinverseimage(coefs, constant), return(common));
  for(i = 1, #cyclotomics,
    my(f = cyclotomics[i], t = poldegree(f));
    if(t > d, next);
    my(remainders = vector(#basis, j, reduced[j] % f));
    my(relations = matrix(t, #basis, row, j, polcoef(remainders[j], row-1)));
    my(child = kernel_basis(reduced, relations));
    if(#child,
      my(found = cyclotomic_member(child, cyclotomics));
      if(found != 0, return(common*found))));
  0;
}

strip_mask(a, r, b, shift) = {
  my(mask = vector(a));
  for(i = 0, r, mask[1+((shift+i*b) % a)] = 1);
  mask;
}

multiplier_for_mask(p, d, mask, cyclotomics) = {
  my(n = poldegree(p), a = #mask);
  my(forbidden = select(i -> !mask[1+(i%a)], vector(n+d+1, j, j-1)));
  my(relations = matrix(#forbidden, d+1, i, j, polcoef(p, forbidden[i]-j+1)));
  my(basis = kernel_basis(vector(d+1, j, x^(j-1)), relations));
  cyclotomic_member(basis, cyclotomics);
}

residue_strip(p, a, r) = {
  if(r < 1 || a <= 24*r || polcoef(p,0) == 0, error("requires r >= 1, a > 24r and P(0) != 0"));
  my(n = poldegree(p), d = (24*r*n)\(a-24*r));
  if(n > r && a > (2*n+24)*r, return([]));
  my(cyclotomics = cyclotomics_to_degree(d));
  for(b = 1, a-1, if(gcd(b,a)==1,
    for(j = 0, r,
      my(shift = (-j*b)%a, mask = strip_mask(a,r,b,shift));
      my(found = multiplier_for_mask(p, d, mask, cyclotomics));
      if(found != 0, return([b, shift, found])))));
  [];
}

check(ok, message) = if(!ok, error(message));

\\ Enumerate all degree-at-most-four cyclotomic products independently.
small_products(factors, first, space) = {
  my(values = List([1]));
  for(j = first, #factors,
    my(f = factors[j], d = poldegree(f));
    if(d <= space,
      my(rest = small_products(factors, j, space-d));
      for(i = 1, #rest, listput(values, f*rest[i]))));
  Vec(values);
}

self_check() = {
  my(phi = cyclotomics_to_degree(4), catalog = small_products(phi, 1, 4));
  my(recovered = 0, absent = 0);
  for(seed = 1, 96,
    my(h1 = vector(5, j, ((seed*(2*j+1)+j^2)%7)-3));
    my(h2 = vector(5, j, ((seed*j^2+2*j+seed\5)%5)-2));
    my(rows = matrix(2,5,i,j,if(i==1,h1[j],h2[j])));
    my(space = kernel_basis(vector(5,j,x^(j-1)), rows));
    my(found = cyclotomic_member(space, phi), expected = 0);
    for(i=1,#catalog,
      my(v = vector(5,j,polcoef(catalog[i],j-1))~);
      if(rows*v == [0,0]~, expected = 1; break));
    check((found!=0)==expected, "catalog disagrees with recursion");
    if(found!=0,
      check((found==1 || poliscycloprod(found)) && rows*vector(5,j,polcoef(found,j-1))~ == [0,0]~, "invalid subspace witness");
      recovered++, absent++));
  check(recovered && absent, "catalog did not test both outcomes");
  my(a = 61, p = (x^(a+1)+x+1)/polcyclo(3));
  check(polisirreducible(p), "example must be irreducible");
  my(w = residue_strip(p,a,1));
  check(#w==3 && poldegree(w[3])>0 && poliscycloprod(w[3]), "missing nontrivial multiplier");
  my(mask = strip_mask(a,1,w[1],w[2]), prod = p*w[3]);
  for(i=0,poldegree(prod), if(polcoef(prod,i),check(mask[1+(i%a)], "exponent outside mask")));
  my(dense = x^4-x^3-x^2-x+1);
  check(residue_strip(dense,30,1)==[], "unexpected width-one witness");
  check(residue_strip(dense,33,1)==[], "upper-limit regression");
  check(residue_strip(x-2,100,1)==[1,0,1], "collinear regression");
  print("96 subspaces against ",#catalog," exact products: ",recovered," positive and ",absent," negative");
  print("degree ",poldegree(p),", modulus ",a,", multiplier ",w[3],"; dense, cutoff and collinear checks passed");
}
iferr(self_check(), failure, print(failure); quit(1));
