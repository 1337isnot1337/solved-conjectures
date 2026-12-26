\\ Power-order indices are exact integers. Numerical comparisons below use
\\ the native conjugates at 100 decimal digits, with a separate pair sum.
default(realprecision, 100);
default(parisizemax, 500000000);

check_orders(P, maxpower) = {
  my(N = poldegree(P), delta = poldisc(P), powerpoly);
  for(m = 1, maxpower,
    powerpoly = charpoly(Mod(x,P)^m);
    if(poldegree(powerpoly) != N || !issquare(poldisc(powerpoly)/delta),
      error("bad index at powered order ",m));
    if(!poldisc(powerpoly), error("powered roots collided"));
  );
};

check_energy(P, K, salem=0) = {
  my(N = poldegree(P), z = polroots(P), w, h, D, J = 16*N, rho, y, clipped);
  my(via_pairs, pieces, threshold, removed);
  w = vector(N, i, z[i]/max(1,abs(z[i]))^2);
  h = sum(i = 1, N, log(max(1,abs(z[i]))));
  D = log(abs(poldisc(P)))/(2*N);
  rho = exp(-1./(4*N));
  if(K*h > D/2, error("outside the claimed range"));
  y = vector(K*J, l, (sum(i = 1,N,abs(w[i])^(2*l))-abs(sum(i = 1,N,w[i]^l))^2)/(2*N));
  pieces = vector(K*J);
  for(m = 1, K,
    via_pairs = sum(i = 1,N-1,sum(t = i+1,N,log(abs(1-(w[i]*conj(w[t]))^m))))/N;
    if(via_pairs < D-(1-1./N)*m*h-1e-50, error("radial discriminant bound"));
    if(salem && abs(via_pairs+(1-1./N)*m*h-log(abs(poldisc(charpoly(Mod(x,P)^m))))/(2*N))>1e-50,
      error("exact reflected Salem energy"));
    clipped = sum(j = 1,J,rho^j/j*y[m*j]);
    if(clipped < via_pairs-1./16-exp(-4)/8-1e-50, error("trigonometric truncation"));
    for(j = 1,J,pieces[m*j] += rho^j/(K*j)*y[m*j]);
  );
  threshold = floor(K*D^2/(8*Pi^2));
  pieces = vecsort(pieces,,4);
  removed = sum(i=1,min(#pieces,threshold),max(pieces[i],0));
  if(vecsum(pieces)-removed < D/4, error("frequency removal"));
  print("degree ",N,", K=",K,", D=",printf_value(D),", finite deficit=",printf_value(vecsum(pieces)));
};

printf_value(t) = Strprintf("%.6f", t);

check_frozen_angles(P, K) = {
  my(z=polroots(P), n=#z, D=log(abs(poldisc(P)))/(2*n));
  my(h=sum(i=1,n,log(max(1,abs(z[i])))), L=D/(2*K*h), tol=1e-70);
  my(realroots=select(w -> abs(imag(w))<tol,z));
  my(groups=select(w -> imag(w)>tol && abs(w)>1-tol,z));
  my(group_size=vector(#groups,i,if(abs(abs(groups[i])-1)<tol,2,4)));
  my(radius(w)=exp(-L*abs(log(abs(w)))));
  my(J=16*n, rho=exp(-1./(4*n)), total);
  my(sites, cached, by_group);
  if(#realroots+vecsum(group_size)!=n,error("angular multiplicities"));
  if(floor(L/2)<1,error("empty test block"));
  for(v=1,floor(L/2),
    sites=vector(n,i,radius(z[i])*(z[i]/conj(z[i]))^v);
    cached=vector(K*J,ell,sum(i=1,n,sites[i]^ell));
    for(ell=1,min(60,K*J),
      by_group=sum(i=1,#realroots,radius(realroots[i])^ell);
      by_group+=sum(i=1,#groups,group_size[i]*radius(groups[i])^ell*cos(2*v*ell*arg(groups[i])));
      if(abs(cached[ell]-by_group)>1e-60,error("even angles and grouped trace"));
    );
    total=sum(m=1,K,sum(j=1,J,rho^j/j*(sum(i=1,n,abs(sites[i])^(2*m*j))-abs(cached[m*j])^2)))/(2*n*K);
    if(total<=D/3,error("early angular bound"));
    print("degree ",n,", even dilation ",2*v,", frozen statistic ",printf_value(total),", D/3 ",printf_value(D/3));
  );
};

check_parity_blocks(P) = {
  my(tol=1e-65,z=polroots(P),g=select(w -> imag(w)>tol && abs(abs(w)-1)<tol,z));
  my(s=#g, angles=vector(s,i,arg(g[i])), scale=sqrt(2./s));
  my(cosine=matrix(s,s,i,j,scale*cos((j-0.5)*angles[i])));
  my(sine=matrix(s,s,i,j,scale*sin((j-0.5)*angles[i])));
  my(dc=abs(matdet(cosine)),ds=abs(matdet(sine)),raw=matrix(2*s,2*s,i,j,if(i<=s,g[i],conj(g[i-s]))^(j-1)/sqrt(2.*s)));
  my(endpoint=prod(i=1,s,abs((1+g[i])/(1-g[i]))));
  if(abs(dc/ds-endpoint)>1e-50 || abs(dc*ds-abs(matdet(raw)))>1e-50,error("sine-cosine determinant split"));
};

check_gcd_weights() = {
  my(factor, lhs, coefficient);
  for(K=1,55,
    factor=sum(m=1,K,sum(n=1,K,gcd(m,n)^2/(m*n)));
    if(factor > 3*K, error("gcd-kernel bound"));
    coefficient=vector(90,l,sumdiv(l,m,if(m<=K,m/l,0))/K);
    lhs=vecsum(vector(#coefficient,l,coefficient[l]^2));
    if(lhs > Pi^2*factor/(6*K^2),error("coefficient square bound"));
  );
};

run() = {
  my(f=x^3-x-1,g=1-x^2-x^3,P,N,delta,ratio,lambda,G,B);
  check_gcd_weights();
  check_frozen_angles(x^94-x^48-x^47-x^46+1,1);
  forstep(H=30,150,30,
    P=(x^H*f-g)\(x-1); N=H+2;
    if(!polisirreducible(P) || subst(P,x,1)!=7-H, error("Coxeter inputs"));
    if(abs(polresultant(P,f))!=1, error("fixed resultant"));
    delta=abs(poldisc(P));
    G=(x-1)*P;
    B=H*f*g+x*(deriv(f)*g-f*deriv(g));
    if(abs(polresultant(G,B))!=delta*(H-7)^2*abs(polresultant(G,f)),
      error("derivative resultant disagrees with the discriminant"));
    lambda=vecmax(polrootsreal(P));
    ratio=delta/(H^(N-3)*lambda^(2*H));
    print("Coxeter H=",H,", discriminant ratio=",printf_value(ratio));
    if(H==90,check_orders(P,5);check_energy(P,3,1));
    if(H==30,check_parity_blocks(P));
  );
  P=x^65-x-1;
  if(!polisirreducible(P),error("nonreciprocal test"));
  check_orders(P,3);
  check_energy(P,1);
  print("Power-order indices, native energy inequalities and harmonic weights passed.");
};

run();
