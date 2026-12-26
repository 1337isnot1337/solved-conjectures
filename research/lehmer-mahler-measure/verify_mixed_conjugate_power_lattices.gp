\\ Mixed Minkowski dilations in an integral basis of the full S3 closure.
\\ The two triangles use conjugates of t and of C2(t) = t^2 - 2.
require(ok,msg)=if(!ok,error(msg));
triangle(m,first)=if(m>=first,binomial(m-first+2,2),0);

actual_counts(edges,M)={
  my(snf=select(v->v!=0,matsnf(edges)),den=vecmax(snf),reps=0);
  my(limits=vector(4,j,[0,den-1]),closed=matrix(M+1,M+1),inside=matrix(M,M));
  \\ Enumerate representatives of the true saturation quotient, then
  \\ count integral translates of each in the product of two triangles.
  forvec(v=limits,
    if(denominator(edges*v~/den)==1,
      reps++;
      my(offset=vector(2,j,ceil((v[2*j-1]+v[2*j])/den)));
      my(strict=vector(2,j,1+floor((v[2*j-1]+v[2*j])/den)+(v[2*j-1]==0)+(v[2*j]==0)));
      for(m=0,M,for(n=0,M,
        closed[m+1,n+1]+=triangle(m,offset[1])*triangle(n,offset[2]);
        if(m*n,inside[m,n]+=triangle(m,strict[1])*triangle(n,strict[2]));
      ));
    );
  );
  require(reps==prod(i=1,#snf,snf[i]),"enumerated quotient versus Smith index");
  [closed,inside]
};

trace_prediction(S,M)={
  my(closed=matrix(M+1,M+1),inside=matrix(M,M));
  \\ Common fractional coordinates a/3 and b/3 contribute exactly
  \\ when the corresponding rational combination of traces is integral.
  for(a=0,2,for(b=0,2,
    if((a*S[1]+b*S[2])%3==0,
      for(m=0,M,for(n=0,M,
        closed[m+1,n+1]+=triangle(m,a)*triangle(n,b);
        if(m*n,inside[m,n]+=triangle(m,if(a,a,3))*triangle(n,if(b,b,3)));
      ));
    );
  ));
  [closed,inside]
};

fixture(P,S,disc,expected_snf,expected_layers,good)={
  my(M=6,L=nfinit(subst(nfsplitting(P),x,y)),t=nfroots(L,P));
  require(polisirreducible(P) && poldegree(L.pol)==6 && #t==3,"S3 splitting field");
  require(poldisc(P)==disc,"cubic discriminant");
  my(lift=simplify(x^3*subst(P,x,x+1/x)));
  require(polisirreducible(lift) && subst(lift,x,0)==1,"reciprocal unit lift");
  my(quot=polresultant(subst(lift,x,y),subst(lift,x,x*y),y));
  my(quot_factors=factor(quot)[,1]);
  require(select(q->poliscyclo(q)!=0,quot_factors)==[x-1]~,"only trivial torsion quotient");
  my(c=vector(3,i,t[i]^2-2));
  require(vecsum(t)==S[1] && vecsum(c)==S[2],"two field traces");
  my(A=matconcat(vector(2,j,nfalgtobasis(L,t[j]-t[3]))));
  my(B=matconcat(vector(2,j,nfalgtobasis(L,c[j]-c[3]))));
  my(E=concat(A,B),snf=select(v->v!=0,matsnf(E)));
  require(matrank(E)==4 && snf==expected_snf,"mixed dimension and Smith factors");
  require([select(v->v!=0,matsnf(A)),select(v->v!=0,matsnf(B))]==expected_layers,"separate Smith factors");
  \\ A coefficient pair kills every within-layer difference modulo p iff
  \\ it belongs to the kernel of this stacked integral matrix.
  my(stack=matconcat([A[,1],B[,1];A[,2],B[,2]]),primes=factor(abs(3*disc))[,1]);
  for(j=1,#primes,
    my(p=primes[j],clear=valuation(disc,p)<2,rk=matrank(Mod(stack,p)));
    require(clear==(good || p!=2),"square-divisibility criterion at this prime");
    require(rk==if(clear,2,1),"conjugate-difference rank at this prime");
  );
  my(actual=actual_counts(E,M),predicted=trace_prediction(S,M));
  if(good,
    require(actual==predicted,"all mixed closed and relative-interior counts"),
    require(actual[1][2,2]>predicted[1][2,2],"extra lattice points at (1,1)");
    for(j=1,3,require(denominator(nfalgtobasis(L,(c[j]-t[j])/2))==1,"mixed integer at two"));
    my(mid=(t[1]+t[2]+c[1]+c[2])/2);
    require(denominator(nfalgtobasis(L,mid))==1,"mixed diagonal midpoint");
    require(denominator(nfalgtobasis(L,(t[1]+t[2])/2))==2,"first separate midpoint");
    require(denominator(nfalgtobasis(L,(c[1]+c[2])/2))==2,"second separate midpoint");
  );
  print(P," : traces ",S,", mixed Smith ",snf,", (1,1) count ",actual[1][2,2]," (trace prediction ",predicted[1][2,2],")");
};

\\ Native trace order. The exponent of sat(A)/A is the largest nonzero
\\ Smith factor of A in a full integral basis, even for rectangular A.
native_index(P,wanted,index_wanted,W,h)={
  my(F=nfinit(P),t=Mod(x,P),n=poldegree(P),C=vector(n),Q=vector(n-1));
  my(lift=simplify(x^n*subst(P,x,x+1/x)));
  require(polisirreducible(P) && polisirreducible(lift) && subst(lift,x,0)==1,"native reciprocal trace fixture");
  C[1]=1; C[2]=t;
  if(n>2,C[3]=t^2-2);
  for(j=4,n,C[j]=t*C[j-1]-C[j-2]);
  my(power=matconcat(vector(n,j,nfalgtobasis(F,t^(j-1)))));
  my(cheb=matconcat(vector(n,j,nfalgtobasis(F,C[j]))));
  my(index=abs(matdet(power)));
  require(index==index_wanted && F.index==index && matdet(cheb)==matdet(power),"native full basis indices");
  require(poldisc(P)==F.disc*index^2,"signed polynomial and field discriminants");
  for(d=1,n-1,
    my(A=vecextract(power,"..",Str("1..",d+1)));
    my(B=vecextract(cheb,"..",Str("1..",d+1)));
    my(snf=select(v->v!=0,matsnf(A)),e=sum(a=0,n-1,a\d));
    require(#snf==d+1 && matsnf(A)==matsnf(B),"power and Chebyshev slice invariants");
    Q[d]=vecmax(snf);
    require(snf==concat(vector(d,j,Q[d+1-j]),[1]),"entire nested Smith profile");
    require(index%(Q[d]^e)==0,"native index divisibility at each degree");
  );
  require(Q==wanted && prod(i=1,n-1,Q[i])==index,"exact denominator sequence and index");
  for(i=1,n-2,for(j=1,n-1-i,require(Q[i+j]%(Q[i]*Q[j])==0,"denominator products")));
  if(h>1,
    my(d=poldegree(W),w=subst(W,x,t));
    \\ W is primitive, so the displayed polynomial really uses denominator h.
    require(content(W)==1 && denominator(nfalgtobasis(F,w/h))==1,"integral primitive witness");
    require(Q[d]==h && (d==1 || Q[d-1]==1),"first denominator degree");
    require(index==h^sum(a=0,n-1,a\d),"sharp principal exponent");
    if(2*d<n,
      require(Q[2*d]==h^2 && Q[2*d-1]==h,"first double-depth degree");
      require(content(W^2)==1 && denominator(nfalgtobasis(F,w^2/h^2))==1,"integral squared witness");
    );
  );
  print("Native degree ",n,", Q_d ",Q,", index ",index,", discriminants ",[F.disc,poldisc(P)]);
  Q;
};

main()={
  fixture(x^3-x-1,[0,-4],-23,[3,1,1,1],[[3,1],[1,1]],1);
  fixture(x^3+x^2-1,[-1,-5],-23,[3,1,1,1],[[1,1],[1,1]],1);
  fixture(x^3-x^2-2*x-8,[1,-1],-2012,[6,2,1,1],[[1,1],[1,1]],0);
  print("Positive fixtures: all 49 closed and 36 positive relative-interior bidilations each agree.");
  my(W=x^2-x-1);
  native_index(x^3-x-1,[1,1],1,1,1);
  native_index(x^3-x^2-2*x-8,[1,2],2,x^2-x-2,2);
  native_index(W^2-32,[1,4,4],16,W,4);
  native_index(W^3-128,[1,4,4,16,16],4096,W,4);
  native_index(W^3-432,[1,6,6,36,36],46656,W,6);
  \\ Scaling the first sextic generator by two makes degrees one and two
  \\ both contribute at the same prime to the optimal degree-three denominator.
  my(U=x^2-2*x-4,P=U^3-8192);
  my(Q=native_index(P,[2,16,32,256,512],2^27,1,1));
  my(F=nfinit(P),t=Mod(x,P));
  require(Q[3]==Q[1]*Q[2] && Q[3]>max(Q[1]^3,Q[2]),"strict mixed-degree denominator gain");
  require(content(x*U)==1 && denominator(nfalgtobasis(F,t*subst(U,x,t)/Q[3]))==1,"mixed-degree monic witness");
};
iferr(main(),err,print(err);quit(1));quit(0);
