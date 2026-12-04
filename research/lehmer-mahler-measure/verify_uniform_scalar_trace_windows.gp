\\ Check short cyclic relations, confluent determinants, ramified norms and torsion packets.
check(ok,msg) = if(!ok,error(msg));

short_relation(n,j) = {
  my(k=sqrtint(n)+1);
  for(a=1,k,for(b=1,k,
    if((a-b*j)%n==0 || (a+b*j)%n==0,return([a,b]))
  ));
  error("no short relation")
};

power_polynomial(f,a) = polresultant(subst(f,x,y),x-y^a,y);

{
  my(tested=0, composite_equal=0);
  for(n=3,150,for(j=1,n-1,if(gcd(j,n)==1,
    my(ab=short_relation(n,j));
    check(ab[1]^2 <= (sqrtint(n)+1)^2 && ab[2]<=sqrtint(n)+1,"coefficient limit");
    if(ab[1]==ab[2] && j!=1 && j!=n-1,
      check(!isprime(n),"equal exponents at distinct prime-order traces");
      composite_equal++
    );
    tested++
  )));
  check(composite_equal>0,"equality at composite orders must be covered");
  print(tested," short relations passed, including ",composite_equal," equal-exponent composite cases.")
}

{
  my(nodes=[1,1,2,2,3,4,5,6], r=[0,1,0,1,0,0,0,0], n=#nodes);
  my(matrix_rows=matrix(n,n,i,j,if(j-1<r[i],0,binomial(j-1,r[i])*nodes[i]^(j-1-r[i]))));
  my(within=(2-1)^4*prod(i=5,8,prod(j=i+1,8,nodes[j]-nodes[i])));
  my(cross=prod(i=1,4,prod(j=5,8,nodes[j]-nodes[i])));
  check(abs(matdet(matrix_rows))==abs(within*cross),"confluent cross factors");
  my(f=x^4-4*x^2+1, power, rad, multiplicity, cumulative=0);
  check(polisirreducible(f),"input used in the power multiplicity check");
  for(a=1,15,
    power=power_polynomial(f,a);
    rad=power/gcd(power,deriv(power));
    multiplicity=poldegree(power)/poldegree(rad);
    check(multiplicity==gcd(a,2),"power fiber size");
    cumulative+=multiplicity;
    for(b=1,a-1,check(polresultant(power,power_polynomial(f,b))!=0,"different-height powers"))
  );
  check(cumulative <= 2*15*sqrtint(poldegree(f)),"power multiplicity sum");
  my(g=x^2-7*x+1);
  for(k=1,2,check(valuation(polresultant(g,polcyclo(5*11^k)),11)==2,"ramified cost per input root"));
  print("Confluent determinant, repeated powers, and ramified norms passed.")
}

{
  my(l=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1, h, c, g, comparisons=0);
  check(polisirreducible(l) && subst(l,x,17)%23==0 && subst(deriv(l),x,17)%23==3 &&
        kronecker(17,23)==-1,"Lehmer nonsquare certificate");
  h=subst(l,x,x^2);
  check(polisirreducible(h),"irreducible square substitution");
  check(abs(polresultant(h,polcyclo(28)))==13^4,"period-28 norm");
  check(13%28!=1 && 13%28!=27,"period-28 scalar modulus is one");
  for(s=2,8,
    h=subst(l,x,x^s);
    for(n=2*s+1,56,
      g=gcd(n,s); c=eulerphi(n)/eulerphi(n/g);
      check(abs(polresultant(h,polcyclo(n)))==abs(polresultant(l,polcyclo(n/g)))^c,"primitive fiber norm");
      comparisons++
    )
  );
  print(comparisons," exact primitive fiber norms passed. Period 28 has full norm 13^4 and no scalar prime.")
}

trace_chebyshev(n) = {
  my(a=2,b=x);
  for(i=1,n,[a,b]=[b,x*b-a]);
  a
};

simple_lift(f,r,q,e) = {
  check(subst(f,x,r)%q==0 && subst(deriv(f),x,r)%q!=0,"simple lift seed");
  for(i=1,e-1,
    r-=q^i*lift(Mod(subst(f,x,r)/q^i,q)/subst(deriv(f),x,Mod(r,q)));
    r%=q^(i+1)
  );
  check(subst(f,x,r)%q^e==0,"lift precision");
  r
};

multiplication_matrix(f,g) = {
  my(d=poldegree(f), t=Mod(x,f), w=subst(g,x,t));
  matrix(d,d,i,j,polcoef(lift(w*t^(j-1)),i-1))
};

{
  my(q=13,n=28,prec=4,m=q^prec);
  my(seed_trace=x^5+x^4-5*x^3-5*x^2+4*x+3);
  my(Q=subst(seed_trace,x,x^2-2), primitive=x^6-7*x^4+14*x^2-7);
  my(cheb=trace_chebyshev(n), powered=minpoly(subst(cheb,x,Mod(x,Q)),y));
  my(k=poldegree(Q)/poldegree(powered));
  check(k==2 && powered==y^5-8*y^4-19*y^3+10*y^2+20*y-1,"powered trace and fiber size");
  check(subst(powered,y,2)==-q^2 && subst(deriv(powered),y,2)%q==7,"unique active rational powered trace");
  my(u=simple_lift(seed_trace,6,q,prec), t=lift(Mod(subst(trace_chebyshev(14),x,u),m)));
  check(t==4734 && subst(powered,y,t)%m==0 && valuation(t-2,q)==2,"powered trace depth");
  my(B=x^2-u-2, residual=Mod(1,q)*B, intrinsic=gcd(residual,(Mod(1,q)*primitive)^k));
  check(intrinsic/pollead(intrinsic)==Mod(1,q)*(x^2+5) && polisirreducible(residual),"unique active residue fiber");
  my(r=poldegree(intrinsic), w=valuation(t-2,q)/2, remainder=lift(Mod(subst(primitive,x,Mod(x,B)),m)));
  check(r==2 && w==1 && remainder==3523 && valuation(remainder,q)==1,"quadratic fiber quotient");
  check(select(v->v>1,matsnf(multiplication_matrix(Q,primitive)))==[q,q] && abs(polresultant(Q,primitive))==q^(r*w),"rank-two native trace group");

  \\ Work in the unramified quadratic algebra modulo 13^4, with s^2=8.
  my(s=Mod(Mod(1,m)*y,y^2-8), v=simple_lift(x^3-7*x^2+14*x-7,8,q,prec));
  my(theta=s*simple_lift(8*x^2-(u+2),1,q,prec), tau=s*simple_lift(8*x^2-v,1,q,prec));
  my(alpha=(theta+simple_lift(x^2-(u-2),2,q,prec))/2, z=(tau+simple_lift(x^2-(v-4),2,q,prec))/2);
  my(L=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1);
  check(subst(L,x,alpha^2)==0 && subst(Q,x,theta)==0 && subst(primitive,x,tau)==0,"compatible lifted roots");
  check(alpha+1/alpha==theta && z+1/z==tau && alpha^n+alpha^(-n)==t,"compatible lifted traces");
  check(q^(prec-1)*(alpha-z)==0 && q^(prec-2)*(alpha-z)!=0,"exact root distance one");
  check(z^n==1 && z^(n/2)==-1 && q^(prec-1)*(z^4-1)!=0,"exact primitive order on reduction");
  check(q^(prec-1)*(z^q+1/z)==0,"Frobenius negates the inverse at order 28");
  print("At period 28 the unique powered trace equals 4734 modulo 13^4; its active fiber has rank two and order 169.")
}

{
  my(q=5,n=7,H=x^14-7*x^7+1,B=trace_chebyshev(n)-7,primitive=x^3+x^2-2*x-1);
  my(k=poldegree(B),residual=Mod(1,q)*B,p=Mod(1,q)*primitive);
  check(polisirreducible(H) && H==x^7*subst(B,x,x+1/x),"irreducible input with rational powered trace");
  check(residual==(x-2)*p^2 && polisirreducible(p),"ramified powered fiber and its one residue factor");
  my(r=poldegree(gcd(residual,p^k)),w=valuation(7-2,q)/2);
  check(poldegree(gcd(residual,p))==3 && r==6 && w==1/2,"multiplicity needs the full power");
  check(lift(Mod(B,primitive))==-q && select(v->v>1,matsnf(multiplication_matrix(B,primitive)))==[q,q,q],"native quotient is the cubic residue field");
  check(abs(polresultant(B,primitive))==q^(r*w) && abs(polresultant(H,polcyclo(n)))==q^(2*r*w),"half-integral weight and both norms");
  print("At period 7 the powered trace 7 has multiplicity six and weight 1/2; its native quotient is F125.")
}

primitive_trace_polynomial(n) = {
  my(f=polcyclo(n), e=poldegree(f)/2, a=2, b=x, out=polcoef(f,e));
  for(j=1,e,out+=polcoef(f,e+j)*b;[a,b]=[b,x*b-a]);
  out
};

{
  my(seed=x^5+x^4-5*x^3-5*x^2+4*x+3, cases=[[2,28],[2,24],[2,18],[5,25],[6,36],[6,42],[6,35],[10,30],[15,75]]);
  my(conductor=0, max_rank=0);
  for(j=1,#cases,
    my(s=cases[j][1],n=cases[j][2],g=gcd(s,n),c=eulerphi(n)/eulerphi(n/g));
    check(n/g>2,"nondegenerate lower field");
    my(lower=multiplication_matrix(primitive_trace_polynomial(n/g),seed));
    my(upper=multiplication_matrix(primitive_trace_polynomial(n),subst(seed,x,trace_chebyshev(s))));
    my(lo=matsnf(lower),hi=matsnf(upper));
    check(hi==vector(c*#lo,i,lo[(i-1)\c+1]),"repeated integral Smith invariants");
    check(charpoly(upper^2,y)==charpoly(lower^2,y)^c,"spectrum of squared multiplication");
    if(gcd(abs(matdet(lower)),n)>1,conductor++);
    max_rank=max(max_rank,#hi)
  );
  check(conductor>0,"at least one nontrivial summand at a conductor prime");
  print(#cases," substitutions have the predicted Smith invariants and squared spectra. Nontrivial conductor tests: ",conductor,". Maximum rank: ",max_rank,".")
}
