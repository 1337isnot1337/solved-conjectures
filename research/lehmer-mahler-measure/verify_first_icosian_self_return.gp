\\ Run with gp -fq verify_first_icosian_self_return.gp.
\\ All comparisons are exact in Q(phi) at the embedding phi > 1.
phi = Mod(y, y^2-y-1);
t = 1+phi;
H = 1+2*phi;

conjugateF(value) = subst(lift(value), y, 1-phi);

signF(value) = {
  my(f = lift(value), b = polcoef(f,1), c = 2*polcoef(f,0)+b);
  \\ Twice the value is c + b*sqrt(5).
  if(c==0, return(sign(b)));
  if(b==0 || sign(c)==sign(b), return(sign(c)));
  return(sign(c)*sign(c^2-5*b^2));
};

nonnegativeBoth(value) = signF(value)>=0 && signF(conjugateF(value))>=0;
bounded(value,bound) = signF(bound-value)>=0 && signF(bound+value)>=0;
integralF(value) = denominator(polcoef(lift(value),0))==1 && denominator(polcoef(lift(value),1))==1;

polar(v,w) = 2*(v[1]*w[1]+v[2]*w[2])+t*(v[1]*w[2]+v[2]*w[1]);
binaryNorm(v) = polar(v,v)/2;

candidateColumns() = {
  my(coefficients = List(), columns = List());
  for(a=-6,6, for(b=-6,6,
    my(z = a+b*phi);
    if(bounded(z,11) && bounded(conjugateF(z),11/10), listput(coefficients,z));
  ));
  for(i=1,#coefficients, for(j=1,#coefficients,
    my(x=coefficients[i], z=coefficients[j], v=[x,z]~);
    if(bounded(z,6) && bounded(x+t*z/2,3) && nonnegativeBoth(1-binaryNorm(v)),
      listput(columns,v);
    );
  ));
  return(columns);
};

inReflectionOrbit(C) = {
  my(Q=[0,-1;1,t], R=[-1,-t;0,1], C0=[1+phi,-phi;-phi,1+phi]);
  for(a=-2,2, for(b=-2,2, for(c=0,1, for(e=0,1,
    if(C==Q^a*R^c*C0*R^e*Q^b, return(1));
  ))));
  return(0);
};

checkShell() = {
  my(columns=candidateColumns(), beforeDual=0, fixedPlane=0, firstShell=0);
  for(i=1,#columns, for(j=1,#columns,
    my(v=columns[i], w=columns[j], C=matconcat([v,w]));
    if(signF(2*w[2]-t*v[2])<=0, next);
    my(n0=binaryNorm(v), n1=binaryNorm(w), cross=polar(v,w));
    my(s=1-n0, u=1-n1, z=t-cross);
    if(!nonnegativeBoth(4*s*u-z^2), next);
    my(traceK=(4*n0+4*n1-2*t*cross)/(4-t^2), detK=matdet(C)^2);
    if(signF(2*H^2-traceK)<0 || signF(H^4-H^2*traceK+detK)<0, next);
    beforeDual++;
    my(dualNorm=(4*u+t^2*s-2*t*z)/(t^2-4)^2);
    if(!integralF(dualNorm), next);
    if(s==0 && u==0, fixedPlane++; next);
    if(traceK!=1+H^2 || detK!=H^2, error("unexpected eigenvalues",C));
    if(!inReflectionOrbit(C), error("unmatched first-shell matrix",C));
    firstShell++;
  ));
  my(counts=[#columns,beforeDual,fixedPlane,firstShell]);
  if(counts!=[49,70,8,4], error("unexpected enumeration counts",counts));
  print("columns, ordered matrices before dual test, fixed-plane matrices, first-shell matrices: ",counts);
};
checkShell();
