\\ Run with gp -fq verify_taylor_signs_of_salem_powers.gp.
require_sign_test(ok,msg) = if(!ok,error(msg));

switches(P) = {
  my(last=-1, previous=0, result=List());
  for(i=0,poldegree(P),
    my(s=sign(polcoef(P,i)));
    if(!s,next);
    if(previous && s!=previous,listput(result,last));
    last=i;
    previous=s;
  );
  Vec(result);
};

check_real_polynomial(B,D) = {
  my(n=#B,r=#D,P=prod(i=1,n,x+B[i])*prod(j=1,r,x-D[j]),indices=switches(P));
  require_sign_test(#indices==r,"number of sign changes");
  for(j=1,r,
    my(mu=sum(i=1,n,D[j]/(D[j]+B[i])), offset=indices[j]-mu-j);
    require_sign_test(offset<=0 || offset^2<=n*j,"upper derivative bound");
    my(gap=-3-offset);
    require_sign_test(gap<=0 || gap^2<=n*(r-j+1),"lower derivative bound");
  );
};

check_integer_examples() = {
  my(count=0);
  for(n=1,12,for(r=1,7,for(seed=1,12,
    my(B=vector(n,i,(1+(i^2+seed*i)%11)/(1+(seed+i)%5)));
    my(D=vecsort(vector(r,j,(1+(j^2+seed)%9)/(1+(j*seed)%7))));
    check_real_polynomial(B,D);count++;
  )));
  for(n=1,18,for(r=1,12,
    check_real_polynomial(vector(n,i,1),vector(r,j,1));count++;
  ));
  print(count," exact rational polynomials, including repeated roots and zero coefficients");
};

check_lehmer() = {
  my(Q=y^5+y^4-5*y^3-5*y^2+4*y+3);
  my(original=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1);
  require_sign_test(x^5*subst(Q,y,x+x^-1)==original,"Lehmer trace lift");
  my(t=Mod(y,Q), k=1, previous=0, indices=List());
  for(s=0,7,
    my(P=subst(minpoly(t,x),x,2+x), S=switches(P));
    require_sign_test(poldegree(P)==5 && #S==1,"dyadic trace degree and signs");
    if(previous,require_sign_test(content(P-previous)%k==0,"dyadic matrix trace congruence"));
    listput(indices,S[1]);
    previous=P;t=t^2-2;k*=2;
  );
  print("Lehmer's sign indices for powers 1 through 128 by doubling: ",Vec(indices));
};

check_integer_examples();
check_lehmer();

check_leading_signs() = {
  my(count=0, positive_tests=0, negative_tests=0);
  forstep(n=32,160,32,for(r=1,4,for(seed=0,11,
    my(B=vector(n,i,1+(i+seed)%4));
    my(D=vecsort(vector(r,j,2^((j+seed)%12-5))));
    my(P=prod(i=1,n,x+B[i])*prod(j=1,r,x-D[j]), indices=switches(P));
    for(j=1,r,
      my(nu=sum(i=1,n,B[i]/(D[j]+B[i])), detected=indices[j]>=n+r-8*r);
      if(nu<=r,require_sign_test(detected,"small complementary mean");positive_tests++);
      if(nu>=25*r,require_sign_test(!detected,"large complementary mean");negative_tests++);
    );
    count++;
  )));
  require_sign_test(positive_tests && negative_tests,"both implications exercised");
  print(count," leading-sign profiles; ",positive_tests," low and ",negative_tests," high complementary means");
};

check_several_pairs() = {
  my(n=25,r=2,d=n+r,Q=(y^2-5)*2*polchebyshev(n,1,y/2)+1);
  require_sign_test(polisirreducible(Q) && polsturm(Q)==d,"irreducible real trace");
  require_sign_test(polisirreducible(x^d*subst(Q,y,x+1/x)),"irreducible reciprocal lift");
  require_sign_test(polsturm(Q,[-2,2])==n && polsturm(Q,[-9/4,9/4])==d,"two small expanding pairs");
  my(A=Mod(y,Q), counts=List(), prev=0);
  for(power=1,5,
    A=A^2-2;
    my(F=minpoly(A,x), P=subst(F,x,2+x), indices=switches(P), high=sum(j=1,#indices,indices[j]>=d-8*r));
    require_sign_test(poldegree(F)==d && #indices==r,"squared trace and sign count");
    my(upper=0,cumulative=0);
    for(i=1,32,
      my(t=-2+i/8, c=polsturm(F,[-2,t]));
      upper+=t*(c-cumulative);cumulative=c;
    );
    require_sign_test(cumulative==n && upper<=n,"Sturm upper bound for compact trace sum");
    my(cutoff=2+4*n/r);
    require_sign_test(high>=polsturm(F,[cutoff,+oo]),"count from leading coefficient signs");
    if(prev,require_sign_test(content(F-prev)%2^power==0,"dyadic characteristic congruence"));
    prev=F;listput(counts,high);
  );
  print("Degree-54 reciprocal input, leading-sign counts at powers 2 through 32 by doubling: ",Vec(counts));
};

check_leading_signs();
check_several_pairs();

check_arbitrary_phases() = {
  my(cases=[[2*I,-2*I],[(3+4*I)/2,(3-4*I)/2],[2*I,-2*I,(3+4*I)/2,(3-4*I)/2]]);
  my(measures=[4,25/4,25], compact=[1,-1,(3+4*I)/5,(3-4*I)/5]);
  my(checked=0);
  for(c=1,#cases,for(k=1,24,
    my(outer=cases[c],s=#outer,D=2*s+#compact);
    my(F=prod(i=1,s,(x-outer[i]^k)*(x-outer[i]^(-k)))*prod(j=1,#compact,x-compact[j]^k));
    my(A=vecmax(vector(s+1,j,abs(polcoef(F,D-j+1)))),B=binomial(D,s),M=measures[c]^k);
    require_sign_test(A<=B*M && M<=B*A,"truncated magnitude certificate");
    checked++;
  ));
  print(checked," exact powered reciprocal rows with nonreal exterior roots");
};

check_arbitrary_phases();
