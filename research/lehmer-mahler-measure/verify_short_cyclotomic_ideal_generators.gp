\\ Exact indices of polynomial evaluations in Z[zeta_p] and of coefficient lattices.
require(ok,msg)=if(!ok,error(msg));
coeffmat(V,n)=matrix(n,#V,i,j,polcoef(V[j],i-1));
columns(F,p)={
  my(Q=polcyclo(p),n=p-1,V=List());
  for(i=1,#F,for(j=0,n-1,listput(V,lift(Mod(x^j*F[i],Q)))));
  coeffmat(Vec(V),n)
};
indexmat(M)=abs(matdet(mathnf(M)));
normideal(F,p)=indexmat(columns(F,p));
primefree(N,p)=N/p^valuation(N,p);

checkmatrix(F,p)={
  my(D=vecmax(apply(poldegree,F)),G=F[1]);
  for(i=2,#F,G=gcd(G,F[i]));
  my(H=apply(u->u/G,F),h=poldegree(G),r=2*D-h+1,W=List(),M=List());
  for(i=1,#F,for(j=0,2*D-poldegree(F[i]),listput(W,x^j*H[i]);listput(M,x^j*F[i])));
  my(A=coeffmat(Vec(W),r),T=coeffmat(Vec(M),2*D+1));
  my(ids=matindexrank(T),minor=abs(matdet(matrix(r,r,i,j,T[ids[1][i],ids[2][j]]))));
  my(m=indexmat(A),nj=normideal(F,p),nj0=normideal(H,p));
  require(matrank(A)==r && m%nj0==0 && minor%m==0,"cofactor index and full-rank minor");
  require(nj==abs(polresultant(G,polcyclo(p)))*nj0,"common factor decomposition");
  [nj,nj0,m,minor]
};
forprime(p=7,29,checkmatrix([(2*x-1)*(2*x-3),(2*x-1)*(x+13),(2*x-1)*(3*x+10)],p));
require(checkmatrix([2*x-3,x+13],7)[2]==29,"coprime inputs with common residual prime");
require(checkmatrix([x^2-1,x^2+x+1,x-1],7)[1]==1,"collective coprimality");
require(checkmatrix([2*(x+1),3*(x+1)],11)[2]==1,"constant cofactors");

checksigned(p)={
  my(Q=polcyclo(p),checks=0);
  for(mask=0,2^(p-1)-1,
    my(pos=select(i->bittest(mask,i-1),[1..p-1])); if(#pos>3,next);
    for(t=0,2^#pos-1,
      my(F=1+sum(j=1,#pos,(1-2*bittest(t,j-1))*x^pos[j]),n=poldegree(F));
      my(G=polrecip(F),I=normideal([F,G],p),R=abs(polresultant(F,Q)));
      my(trsq=trace(Mod(F*subst(F,x,1/x),Q)));
      require(trsq==p*(1+#pos)-subst(F,x,1)^2,"exact trace square");
      require(primefree(I,p)==1 && valuation(R,p)<=#pos,"stable ideal signed obstruction and ramification");
      checks++;
    );
  );
  print("p=",p,", normalized signed lists checked ",checks);
};
forprime(p=5,11,checksigned(p));
x5=1+x+x^3+x^5+x^6;
require(normideal([x5,polrecip(x5)],29)==59^2,"five-term boundary");
print("Multi-generator coefficient indices and stable five-term boundary passed.");
