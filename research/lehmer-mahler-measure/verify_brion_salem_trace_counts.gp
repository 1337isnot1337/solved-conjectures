\\ Exact cubic Salem counts in the monogenic native order.
require(ok,msg)=if(!ok,error(msg));

root_boxes(q) = {
  my(roots=polrootsreal(q), scale=10^9);
  require(#roots==poldegree(q),"all embeddings real");
  vector(#roots,i,
    my(j=floor(scale*roots[i]), lo=(j-1)/scale, hi=(j+2)/scale);
    require(polsturm(q,[lo,hi])==1,"Sturm root isolation");
    [lo,hi]
  )
};

native_points(t,a) = {
  my(basis=[1+0*t,t,t^2], src=sum(i=1,3,a[i]*basis[i]));
  my(q=minpoly(src), srcbox=root_boxes(q), ans=List());
  my(gram=matrix(3,3,i,j,trace(basis[i]*basis[j])), inv=gram^-1);
  my(radii=vector(3,i,sqrtint(floor(trace(src^2)*inv[i,i]))));
  my(ranges=vector(3,i,[-radii[i],radii[i]]));
  forvec(c=ranges,
    my(v=sum(i=1,3,c[i]*basis[i]));
    if(trace(v)!=trace(src) || trace(v^2)>trace(src^2),next);
    if(v==src,listput(ans,Vec(c));next);
    my(poly=minpoly(v), box=root_boxes(poly));
    require(poly!=q,"nonnative conjugate in a nonnormal cubic");
    my(left=box[1], right=box[#box]);
    require(left[2]<srcbox[1][1] || left[1]>srcbox[1][2],
            "separate two minima");
    require(right[2]<srcbox[#srcbox][1] || right[1]>srcbox[#srcbox][2],
            "separate two maxima");
    if(left[1]>srcbox[1][2] && right[2]<srcbox[#srcbox][1],
       listput(ans,Vec(c)));
  );
  Set(Vec(ans))
};

characters(M,D) = {
  my(snf=matsnf(M,1), U=snf[1], s=vector(3,i,snf[3][i,i]));
  my(ans=List(), ranges=vector(3,i,[0,s[i]-1]));
  require(prod(i=1,3,s[i])==D,"Smith index");
  forvec(j=ranges,
    my(c=sum(i=1,3,(D/s[i])*j[i]*U[i,]));
    require(vecmin(Vec(c*M)%D)==0 && vecmax(Vec(c*M)%D)==0,"dual residue");
    listput(ans,Vec(c)%D);
  );
  require(#Set(Vec(ans))==D,"full characters");
  Vec(ans)
};

physical_model(M,a) = {
  my(v=M*a~, lo=vecmin(v), hi=vecmax(v), target=vecsum(v), ans=List());
  for(x1=lo,hi,for(x2=lo,hi,
    my(x3=target-x1-x2); if(x3<lo || x3>hi,next);
    my(c=M^-1*[x1,x2,x3]~);
    if(denominator(c)==1,listput(ans,Vec(c)));
  ));
  Set(Vec(ans))
};

brion_count(M,a,chars,p,gen) = {
  my(D=abs(matdet(M)), omega=gen^((p-1)/D), b=vecsort(Vec(M*a~)));
  my(exps=List(), vals=List(), degree=3*(b[3]-b[1]), shift=-3*b[1]);
  for(i=1,p-1,
    my(T=gen^i); if(T^(2*D)==1,next);
    my(total=0*gen);
    for(k=1,6,
      my(perm=numtoperm(3,k-1), v=vector(3), h=[0,1,2]);
      for(j=1,3,v[perm[j]]=b[j]);
      my(hv=h*v~, h1=h[perm[1]]-h[perm[2]], h2=h[perm[2]]-h[perm[3]]);
      for(j=1,#chars,
        my(c=chars[j], d1=c[perm[1]]-c[perm[2]], d2=c[perm[2]]-c[perm[3]]);
        total+=omega^(c*v~)*T^hv/((1-omega^d1*T^h1)*(1-omega^d2*T^h2));
      );
    );
    listput(exps,T); listput(vals,T^shift*total/D);
    if(#exps==degree+1,break);
  );
  require(#exps==degree+1,"enough regular parameters for Laurent interpolation");
  \\ After the shift, the filtered transform is a polynomial of degree at most degree.
  my(xs=Vec(exps), ys=Vec(vals), value=polinterpolate(xs,ys,Mod(1,p)));
  require((b[3]-b[1]+1)^2<p,"count recovered without modular ambiguity");
  lift(value)
};

check_spike_coefficients(n) = {
  my(coeff=vector(n));
  for(i=1,n!,
    my(p=numtoperm(n,i-1), den=prod(j=1,n-1,p[j]-p[j+1]));
    for(j=1,n,coeff[j]+=(-1)^(n-1)*p[j]^(n-1)/den);
  );
  require(coeff==vector(n,j,(-1)^(n-j)*binomial(n-1,j-1)),"spike coefficients");
};

main() = {
  my(q=x^3-2*x^2-2*x+2,t=Mod(x,q),M=[3,-4,4;3,2,1;3,8,19]);
  require(polisirreducible(q) && poldisc(q)==148 && polsturm(q,[-2,2])==2 &&
          polsturm(q,[2,+oo])==1,"cubic Salem trace signature");
  my(D=abs(matdet(M)), chars=characters(M,D), p=D*100+1);
  while(!isprime(p),p+=D);
  my(gen=Mod(lift(znprimroot(p)),p), inputs=[[0,1,0],[-2,0,1]], counts=[]);
  for(i=1,#inputs,
    my(a=inputs[i], native=native_points(t,a), model=physical_model(M,a));
    require(native==model,"finite-window native and rationalized coefficient sets");
    require(brion_count(M,a,chars,p,gen)==#native,"Brion character-filtered count");
    counts=concat(counts,#native);
  );
  require(counts==[1,2],"native first two powers");
  my(area=(2^2-3*(-2)-3*subst(deriv(q),x,t))/2);
  require(poldegree(minpoly(area))==3,"irrational cubic volume numerator");
  for(n=3,7,check_spike_coefficients(n));
  print("Native counts ",counts," in the degree-three Salem trace order, ",
        D," characters, all six unimodular cones and irrational area verified.");
};
iferr(main(),err,print(err);quit(1));
quit(0);
