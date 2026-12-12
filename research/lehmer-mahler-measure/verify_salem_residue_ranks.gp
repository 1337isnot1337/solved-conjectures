\\ Run with gp -fq verify_salem_residue_ranks.gp. All comparisons are exact.

require_value(ok, message) = if(!ok, error(message));

power_columns(field, element, width) = {
  my(cols = vector(width, j, nfalgtobasis(field, element^(j-1))));
  matconcat(cols);
};

\\ Use maximal-order coordinates for the integral index. Independent computation
\\ via pairwise resultants gives the discriminant of the polynomial product.
check_grid(field, beta, exponent, primes, lengths) = {
  my(n = poldegree(field.pol), alpha = beta^exponent, grid = [1]);
  for(i = 1, #primes,
    grid = concat(vector(lengths[i], j, grid * primes[i]^(j-1))));
  my(T = #grid, N = n*T, sum_powers = vecsum(grid));
  my(elements = vector(T, i, alpha^grid[i]));
  my(factors = vector(T, i, minpoly(elements[i])));
  require_value(#Set(factors) == T && vecmin(vector(T,i,poldegree(factors[i]))) == n,
                "power fields or polynomial separation");
  my(blocks = vector(T, i, power_columns(field, elements[i], N)));
  my(order_index = abs(matdet(matconcat(blocks~))));
  my(poly_disc = abs(poldisc(prod(i = 1, T, factors[i]))));
  my(by_resultants = prod(i = 1, T, abs(poldisc(factors[i])) *
                            prod(j = 1, i-1, polresultant(factors[i], factors[j])^2)));
  require_value(poly_disc == by_resultants &&
                poly_disc == abs(field.disc)^T * order_index^2, "product discriminant");
  my(weight = 1);
  for(i = 1, #primes,
    my(p = primes[i], J = lengths[i], m = n*J);
    my(r = matrank(Mod(1,p) * power_columns(field, alpha, n)));
    my(column_bound = sum(k = 0, m-1, k\ r));
    my(rem = m % r, exact = m*(m/r-1) + rem*(1-rem/r));
    require_value(2*column_bound == exact, "floor-sum normalization");
    for(j = 1, T,
      if(grid[j] % p == 0, next);
      my(column = matconcat(vector(J,l,
        power_columns(field, alpha^(grid[j]*p^(l-1)), m))~));
      require_value(valuation(matdet(column), p) >= column_bound, "grouped column index"));
    require_value(valuation(order_index,p) >= (T/J)*column_bound, "full-order index");
    weight *= p^((T/J)*2*column_bound));
  require_value(order_index^2 % weight == 0, "simultaneous weighted local divisibility");
  my(arch = N^N * beta^(2*(N-1)*exponent*sum_powers));
  require_value(nfeltsign(field, arch-poly_disc, [2])[1] >= 0, "Hadamard inequality");
  if(T == 1 && exponent == 5,
    require_value(order_index == 2^8, "exact fifth-power index"));
  print("  alpha=beta^",exponent,", U=",vecsort(grid),", local valuations ",
        vector(#primes,i,valuation(order_index,primes[i])));
};

\\ Compute the Jordan exponents in an actual splitting field. Compare power
\\ prediction with both the reduced multiplication operator and the cyclic span.
check_residue_powers(field, beta, multiplication, p, base_exponent, powers) = {
  my(n = poldegree(field.pol), matrix_base = Mod(1,p)*multiplication^base_exponent);
  my(M = minpoly(matrix_base), primary = factor(M));
  my(f = lcm(vector(matsize(primary)[1], i, poldegree(primary[i,1]))));
  my(splitting = ffgen([p,f], 'a), roots = List(), multiplicities = List());
  for(i = 1, matsize(primary)[1],
    my(rr = polrootsmod(lift(primary[i,1]), splitting));
    require_value(#rr == poldegree(primary[i,1]), "splitting field");
    for(j = 1, #rr, listput(roots,rr[j]); listput(multiplicities,primary[i,2])));
  require_value(#roots == #polrootsmod(lift(charpoly(matrix_base)),splitting),
                "distinct eigenvalues of characteristic and minimal polynomial");
  for(i = 1, #powers,
    my(u = powers[i], pa = p^valuation(u,p), images = List(), heights = List());
    for(j = 1, #roots,
      my(z = roots[j]^u, h = (multiplicities[j]+pa-1)\pa, pos = 0);
      for(k = 1, #images, if(images[k] == z, pos = k; break));
      if(pos, heights[pos] = max(heights[pos],h), listput(images,z); listput(heights,h)));
    my(power_min = minpoly(matrix_base^u));
    my(direct = matrank(Mod(1,p)*power_columns(field,beta^(u*base_exponent),n)));
    require_value(direct == vecsum(Vec(heights)) && direct == poldegree(power_min),
                  "FR3 rank by Jordan blocks versus direct power columns");
    require_value(#images == #polrootsmod(lift(power_min),splitting), "FR3 distinct roots");
    if(u == pa, require_value(direct <= #roots+n/pa, "FR4 finite nilpotent bound")));
  if(p==2 && base_exponent==5, require_value(poldegree(M)==1, "nonmaximal residue order"));
  if(p==3 && base_exponent==1, require_value(#roots==3 && poldegree(M)==4, "ramified rank"));
  if(p==13 && base_exponent==1, require_value(#roots==2 && poldegree(M)==4, "ramified rank"));
  if(p<=3,
    print("  p=",p,", beta^",base_exponent,", distinct roots=",#roots,
          ", ranks of powers 1 through 6: ",vector(6,k,poldegree(minpoly(matrix_base^k)))));
};

frobenius_defect(A,B,p) = {
  my(C = (B^p*subst(A,x,x^p)-A^p*subst(B,x,x^p))/p);
  require_value(denominator(C)==1 && C!=0, "nonzero integral Frobenius defect");
  C;
};

\\ beta^j is an actual Salem power; cut its exact polynomial H into x^2 A-B.
check_presentations(field,beta,multiplication) = {
  my(count = 0, active = 0, powers = [2,3,4,5,6,8,9,10,12,25,27]);
  for(i = 1, #powers,
    my(j = powers[i], H = minpoly(beta^j), parts = divrem(H,x^2));
    my(A=parts[1], B=-parts[2]);
    require_value(x^2*A-B == H, "actual presentation");
    forprime(p=2,j,
      if(j%p, next);
      my(a=valuation(j,p), gamma=beta^(j/p), C=frobenius_defect(A,B,p));
      require_value(valuation(content(nfalgtobasis(field,subst(H,x,gamma))),p)>=a,
                    "original polynomial does not vanish modulo the required power");
      require_value(valuation(content(nfalgtobasis(field,subst(C,x,gamma))),p)>=a,
                    "FR5 at the true Salem subpower");
      my(t=valuation(content(C),p));
      if(t<a,
        my(reduced = Mod(1,p)*(C/p^t));
        my(stripped = reduced/x^valuation(reduced,x));
        my(ann = minpoly(Mod(1,p)*multiplication^(j/p)));
        require_value(stripped%ann == 0 && poldegree(stripped)<=p*(poldegree(A)+poldegree(B)),
                      "FR6 stripped annihilator"); active++);
      count++));
  print("  ",count," exact power presentations; ",active," normalized nonzero annihilators");
};

predicted_linear_valuation(b,epsilon,p) = {
  if(p != 2,
    for(delta=-1,1, if((b-delta)%p==0, return(valuation(b-delta,p)-1)));
    return(0));
  if(b%2==0, return(if(epsilon==1, valuation(b,2)-1, 0)));
  my(delta = if(b%4==1,1,-1));
  if(-epsilon*delta==1,valuation(b-delta,2)-1,0);
};

check_plane_resultants(field,beta) = {
  my(powers = [2,3,4,6,9], count = 0);
  for(i=1,#powers,
    my(j=powers[i], H=minpoly(beta^j));
    my(F=H+(y-x^2)*(y+x+1));
    require_value(subst(F,y,x^2)==H,"quadratic plane presentation");
    forprime(p=2,j,
      if(j%p,next);
      my(gamma=beta^(j/p), a=valuation(j,p));
      my(Psi=(subst(subst(F,y,y^p),x,x^p)-F^p)/p);
      my(R=polresultant(F,Psi,y));
      require_value(R!=0 && denominator(R)==1 &&
                    poldegree(R,x)<=2*p*poldegree(F,x)*poldegree(F,y),"plane resultant degree");
      my(value=nfalgtobasis(field,subst(R,x,gamma)));
      require_value(valuation(content(value),p)>=a,"plane resultant at the exact subpower");
      count++));
  print("  ",count," plane-curve resultant divisibilities");
};

check_linear_defects() = {
  my(count = 0, positive = 0, maxdepth = 0);
  forprime(p=2,31,
    my(bs = Set(concat(vector(63,i,i+1),
      concat(vector(3,d,vector(4,k,p^(k+1)+d-2))))));
    bs=Set(concat(bs,-bs));
    for(i=1,#bs,
      my(b=bs[i]); if(abs(b)<2,next);
      forstep(epsilon=-1,1,2,
        my(C = frobenius_defect(x-b,epsilon*(1-b*x),p));
        my(t=valuation(content(C),p), expected=predicted_linear_valuation(b,epsilon,p));
        require_value(t==expected,Str("linear content at (b,epsilon,p)=",[b,epsilon,p]));
        count++; if(t>0,positive++); maxdepth=max(maxdepth,t))));
  print("  ",count," linear Mobius coefficient-content checks; ",positive,
        " positive, maximum depth ",maxdepth);
};

\\ Compare the summed orbitwise p-index against the exact determinant in a
\\ maximal-order basis. Use local prime ideals independently to count masses.
trace_iterate(element, exponent) = {
  my(previous=2, current=element, following);
  for(i=2,exponent,
    following=element*current-previous;
    previous=current; current=following);
  current;
};

check_primary_indices(field, beta, multiplication, p, exponent, {trace_model=0}) = {
  my(n=poldegree(field.pol), alpha=beta^exponent, matrix=Mod(1,p)*multiplication^exponent);
  if(trace_model, require_value(exponent==1,"trace input is the original generator"));
  my(primes=idealprimedec(field,p), cp=factor(charpoly(matrix)), mp=minpoly(matrix));
  my(local_mass=vector(matsize(cp)[1]), heights=vector(#local_mass));
  my(degrees=vector(#local_mass,i,poldegree(cp[i,1])));
  for(i=1,#primes,
    my(place=primes[i], val=nfmodpr(field,alpha,place));
    my(factor_index=0);
    for(j=1,#local_mass,
      if(subst(lift(cp[j,1]),variable(cp[j,1]),val)==0, factor_index=j; break));
    require_value(factor_index>0,"residue field gives a characteristic factor");
    local_mass[factor_index]+=place.e*place.f);
  for(i=1,#local_mass,
    require_value(local_mass[i]==degrees[i]*cp[i,2],"local degree on residue orbit");
    heights[i]=valuation(mp,cp[i,1]));
  my(strict=0, total=0);
  for(a=0,1, for(J=1,3,
    my(q=p^a, size=n*J, iterates=vector(J,i,if(trace_model,
      trace_iterate(alpha,q*p^(i-1)),alpha^(q*p^(i-1)))));
    my(blocks=vector(J,i,power_columns(field,iterates[i],size)));
    my(index=abs(matdet(matconcat(blocks~))), grouped=0, together=0);
    for(i=1,#local_mass,
      my(r=degrees[i]*ceil(heights[i]/q));
      grouped+=sum(k=0,J*local_mass[i]-1,k\r);
      together+=r);
    require_value(valuation(index,p)>=grouped,"LD2 orbitwise determinant divisibility");
    my(unsplit=sum(k=0,size-1,k\together));
    require_value(grouped>=unsplit,"orbitwise floor sums dominate common annihilator");
    if(grouped>unsplit,strict++); total++));
  [total,strict];
};

check_primary_examples() = {
  my(polys=[x^4-x^3-x^2-x+1,x^3-x-1,x^6-x^4-x^3-x^2+1]);
  my(total=0,strict=0);
  for(i=1,#polys,
    my(field=nfinit(polys[i]), n=poldegree(field.pol), beta=Mod(x,field.pol));
    my(matrix=matconcat(vector(n,j,nfalgtobasis(field,beta*field.zk[j]))));
    forprime(p=2,7, for(j=1,2,
      my(stats=check_primary_indices(field,beta,matrix,p,if(j==1,1,5)));
      total+=stats[1]; strict+=stats[2])));
  require_value(strict>0,"at least one genuine improvement over the unsplit index");
  print("  ",total," orbitwise maximal-order determinants; ",strict," strict improvements");
  my(traces=[x^2-x-3,x^3-4*x-1,x^5+x^4-5*x^3-5*x^2+4*x+3,x^3-x-1]);
  total=0; strict=0;
  for(i=1,#traces,
    my(field=nfinit(traces[i]), n=poldegree(field.pol), tau=Mod(x,field.pol));
    my(matrix=matconcat(vector(n,j,nfalgtobasis(field,tau*field.zk[j]))));
    forprime(p=2,7,
      require_value(valuation(content(nfalgtobasis(field,trace_iterate(tau,p)-tau^p)),p)>=1,
                    "trace Frobenius polynomial modulo p");
      my(stats=check_primary_indices(field,tau,matrix,p,1,1));
      total+=stats[1]; strict+=stats[2]));
  print("  ",total," trace-field determinants, including a mixed-signature field; ",
        strict," strict improvements");
};

verify() = {
  my(P=x^4-x^3-x^2-x+1, field=nfinit(P), beta=Mod(x,P));
  require_value(field.disc == -507 && field.index == 1 && field.sign==[2,1] &&
                nfeltsign(field,beta-1)==[-1,1], "quartic field and real embedding order");
  my(columns = vector(4,j,nfalgtobasis(field,beta*field.zk[j])));
  my(multiplication = matconcat(columns));
  print("Quartic field discriminant ",field.disc,"; order grids:");
  for(i=1,2,
    my(k=if(i==1,1,5));
    check_grid(field,beta,k,[2,3],[1,1]);
    check_grid(field,beta,k,[2,3],[3,2]));
  my(powers=[1,2,3,4,5,6,8,9,12,13,16,25,26,27,39,65]);
  forprime(p=2,13,
    for(j=1,2,check_residue_powers(field,beta,multiplication,p,if(j==1,1,5),powers)));
  print("  192 Jordan-spectrum/power-rank comparisons at the primes through 13");
  check_presentations(field,beta,multiplication);
  check_plane_resultants(field,beta);
  check_linear_defects();
  check_primary_examples();
};
iferr(verify(),failure,print(failure);quit(1));
