\\ Exact finite checks for the two-scale Salem construction.
check(ok, message) = if(!ok, error(message));

check_factors(j, shift) = {
  my(a=fibonacci(j), n=fibonacci(j+1)+shift, g=x^2-x-1);
  my(d=x^(n+a)*g + x^n - (1-x-x^2) - x^(a+2));
  my(factors=factor(d), c=1, s=1);
  for(row=1, matsize(factors)[1],
    my(h=factors[row,1]);
    check(factors[row,2]==1, "repeated root");
    if(poliscyclo(h), c*=h, check(s==1, "two nontorsion factors"); s=h)
  );
  check(s!=1 && poldegree(s)>2 && polrecip(s)==s, "Salem factor");
  check(c%(x-1)==0 && c%(x^2+1)==0, "missing marked roots");
  check(subst(s,x,1)*subst(deriv(c),x,1)==2*(1-a), "sample at one");
  check(polsturm(s,1,2)==1 && polsturm(s,2,+oo)==0, "real exterior");
  check(subst(d,x,Mod(x,g))==Mod(x,g)^n-subst(1-x-x^2,x,Mod(x,g))-Mod(x,g)^(a+2), "golden-ratio test");
  [poldegree(s),poldegree(c)]
};

check_intersections(shift) = {
  my(points=[[0,1,1],[1,1,1],[2,1,1],[0,1,0],[0,0,0],[1,0,0],[2,0,0],[2,0,1]]);
  my(diff=List(), tested=0);
  for(i=1,#points, for(j=i+1,#points,listput(diff,points[i]-points[j])));
  for(i=1,#diff, for(j=i+1,#diff,
    my(A=diff[i],B=diff[j],det=A[2]*B[3]-A[3]*B[2]);
    if(det,
      my(n0=(A[3]*B[1]-A[1]*B[3])/det, a0=(A[1]*B[2]-A[2]*B[1])/det);
      check(max(abs(n0),abs(a0))<=4, "Cramer range");
      my(u=n0-shift, v=a0);
      check(denominator(det^2*(u^2-u*v-v^2-1))==1 && u^2-u*v-v^2>1, "Cassini witness");
      tested++
    )
  ));
  tested
};

checks() = {
  my(total=0);
  forstep(shift=32,40,4,
    total+=check_intersections(shift);
    check(x^(shift+1)*((x^2-x-1)+1)-(1-x-x^2)-x^2==(x-1)*(x^(shift+2)+1), "complete returned cofactor");
    forstep(j=6,12,6,
      my(a=fibonacci(j), u=fibonacci(j+1));
      check([a%4,u%4]==[0,1] && u^2-u*a-a^2==1, "Fibonacci data");
      my(degs=check_factors(j,shift));
      check(degs[1]+degs[2]==a+u+shift+2, "degree accounting")
    )
  );
  print("Verified six exact Salem factorizations, three returned cofactors and ",total," independent projected pairs.")
};

check_coxeter() = {
  my(f=x^3-x-1, g=polrecip(f), orders=[2,3,5,8,12,18,30]);
  forstep(n=10,730,360,
    my(d=x^n*f-g, c=1);
    for(i=1,#orders,
      my(h=polcyclo(orders[i]));
      if(d%h==0, c*=h)
    );
    check((x-1)*c==x^3-1 && gcd(d,deriv(d))==1, "exact Coxeter cofactor");
    check(polisirreducible(d/(x^3-1)), "irreducible subplastic example");
    my(z=Mod(x,x^3-1));
    for(s=-4,4,
      check(z^n*subst(f,x,z)==subst(g,x,z), "residue at the poles");
      check((z^(n+s)==1)==(s%3==2), "bounded unrotated offsets")
    )
  );
  print("Verified three exact subplastic factorizations and 27 rotation targets.")
};

checks();
check_coxeter();
