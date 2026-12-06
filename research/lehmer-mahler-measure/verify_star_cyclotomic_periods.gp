\\ Verify the exact primitive norm left after all copies of Phi_n are removed.
path_polynomial(j) = (x^j-1)/(x-1);
prime_to_six(a) = a / (2^valuation(a,2)*3^valuation(a,3));

star_polynomial(arms) = {
  my(paths=apply(path_polynomial,arms), product=vecprod(paths));
  (x+1)*product-x*sum(i=1,#arms,path_polynomial(arms[i]-1)*(product/paths[i]))
};

verify_star(arms) = {
  my(star=star_polynomial(arms), periods=Set(concat(apply(divisors,arms))));
  my(count=0, exceptional=0, largest_degree=0);
  for(j=1,#periods,
    my(n=periods[j]);
    if(n<=2,next);
    my(active=select(a->a%n==0,arms), m=#active-1, order=polcyclo(n));
    my(scale=lcm(active), expected=sum(i=1,#active,scale/active[i]));
    my(q=star, qr);
    for(i=1,m,
      qr=divrem(q,order);
      if(qr[2]!=0,error("missing cyclotomic factor at ",n));
      q=qr[1]
    );
    q=q%order;
    if(q==0,error("extra cyclotomic factor at ",n));
    my(primitive_norm=abs(polresultant(order,q)));
    if(prime_to_six(primitive_norm)!=prime_to_six(expected)^eulerphi(n),
       error("incorrect primitive norm at ",n));
    forprime(p=5,expected,
      if(expected%p,next);
      my(f=znorder(Mod(p,n)));
      if(f%2==0 && Mod(p,n)^(f/2)==Mod(-1,n),f/=2);
      largest_degree=max(largest_degree,f);
      exceptional++
    );
    count++
  );
  [count,exceptional,largest_degree]
};

{
  my(examples=[[16,24,2],[36,48,2],[648,576,2],[108,144,192],[18,36,54,72]]);
  my(results=apply(verify_star,examples));
  if(results[3][3]<2,error("missing a nonscalar example"));
  if(results[5][2]==0,error("missing a four-way collision"));
  print("Verified primitive norm identities on ",vecsum(apply(z->z[1],results)),
        " covered periods across ",#examples," star trees.");
}

verify_prescription(n, c) = {
  my(order=polcyclo(n), arms=[n,(c-1)*n,2]);
  my(cofactor=star_polynomial(arms)/path_polynomial(n), factors=factor(cofactor)[,1]);
  if((cofactor-c*(1+x))%order!=0,error("prescribed residue before factoring"));
  my(noncyclotomic=select(f->!poliscyclo(f),factors));
  if(#noncyclotomic!=1,error("noncyclotomic factor count"));
  my(h=noncyclotomic[1]);
  if(abs(polresultant(order,h))!=c^eulerphi(n),error("primitive norm prescription"));
  my(hmod=h%order);
  if(denominator(hmod/c)!=1 || abs(polresultant(order,hmod/c))!=1,
     error("quotient by the prescribed integer should be a unit"));
  if(c==5 && n%72==0,
    my(factors_mod=factormod(order,5));
    if(matsize(factors_mod)[1]!=4 || !vecprod(apply(f->poldegree(f)==n/12,factors_mod[,1])),
       error("expected four extension-field factors"))
  )
};

{
  my(cases=[[12,13],[12,25],[12,35],[72,5],[72,7],[144,5]]);
  for(i=1,#cases,verify_prescription(cases[i][1],cases[i][2]));
  print("Verified the complete prescribed residue ideal in ",#cases," Salem factors.")
}

{
  my(m=432,c=5,orders=select(n->n%72==0,divisors(m)));
  my(all=vecprod(apply(polcyclo,orders)));
  my(cofactor=star_polynomial([m,(c-1)*m,2])/path_polynomial(m));
  \\ Each cyclotomic irreducible of degree at most deg(cofactor) with nonunit
  \\ value at an order n would have index n * c^j here. Exclude them directly.
  for(i=1,#orders,
    my(n=orders[i]);
    for(j=1,32,
      my(s=n*c^j);
      if(eulerphi(s)>poldegree(cofactor),break);
      if(cofactor%polcyclo(s)==0,error("cyclotomic loss at a divisor period"))
    )
  );
  if((cofactor-c*(1+x))%all!=0,error("simultaneous residue on divisor periods"));
  if(abs(polresultant(all,(cofactor%all)/c))!=1,error("simultaneous quotient unit"));
  if(poldegree(all)!=(2^valuation(m,2)-4)*(3^valuation(m,3)-3),
    error("incorrect simultaneous dimension"));
  print("Verified the joint residue on ",#orders," divisor periods, total degree ",poldegree(all),".")
}
