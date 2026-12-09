default(parisizemax,1000000000);
eqs(m,n)={
 my(q=(m/n)^5,D=4*(1-q)/5);
 [ellinit([0,2*q,0,q^2*(1-D),0]),ellinit([0,2*q,0,q*(q+D),0]),ellinit([0,-2*q,0,q*(q+4)*(4*q+1)/25,0])]
};
weightok(w)={my(f=factor(w));for(i=1,matsize(f)[1],my(p=f[i,1],k=f[i,2]);if(p==5,if(k%4!=0 && k%4!=3,return(0)),if(p%5!=1 && k%4,return(0))));1};
unit(w,p)=w/p^valuation(w,p);
ok(m,n)=gcd(m,n)==1 && weightok(m) && weightok(n) && (valuation(m*n,3) || (m-n)%3==0) && (unit(m,5)-unit(n,5))%5==0;
sqclass(x)={my(f=factor(numerator(x)*denominator(x)),t=1);for(i=1,matsize(f)[1],if(f[i,2]%2,t*=f[i,1]));t};
alpha(P,B)=if(#P==1,1,if(P[1]==0,sqclass(B),sqclass(P[1])));
mul(a,b)=a*b/gcd(a,b)^2;
modcert(e,G)={
 my(A=e.a2,B=e.a4,L=(1<<#G)-1,used=[],K=vector(L,i,i));
 forprime(p=3,149,
  if((B*(A^2-4*B))%p==0 || sum(k=1,#G,denominator(G[k][1])%p==0 || denominator(G[k][2])%p==0),next);
  my(F=ellinit([0,A,0,B,0],p), points=[[0]],g=apply(P->lift(Mod(P,p)),G),D,Q,J=[]);
  for(x=0,p-1,my(w=Mod(x*(x^2+A*x+B),p));if(issquare(w),my(y=lift(sqrt(w)));points=concat(points,[[x,y]]);if(y,points=concat(points,[[x,p-y]]))));
  D=Set(apply(P->lift(elladd(F,P,P)),points));
  for(k=1,#K,Q=[0];for(i=1,#G,if(bittest(K[k],i-1),Q=lift(elladd(F,Q,g[i]))));if(setsearch(D,Q),J=concat(J,[K[k]])));
  if(#J<#K,used=concat(used,[p]));K=J;
  if(!#K,return([1,used]))
 );
 [0,used,K]
};
certificate(m,n,i)={
 my(q=(m/n)^5,E=eqs(m,n)[i],sc=5*n^5,e=ellinit([0,E.a2*sc^2,0,E.a4*sc^4,0]),r=ellrank(e,0),V=r[4],B=e.a4,t=elltors(e),G,S=[1],ck,dd,want=sqclass(if(i==3,(q+4)/5,q)));
 if(r[1]!=r[2] || #V!=r[2],return([0]));
 if(#V,V=ellsaturation(e,V,3));
 G=V;
 for(j=1,#t[2],if(t[2][j]%2==0,G=concat(G,[t[3][j]])));
 dd=e.a2^2-4*B;
 if(#G!=r[1]+1+issquare(dd),error("torsion dimension mismatch"));
 for(j=1,#G,my(a=alpha(G[j],B));if(!setsearch(S,a),S=Set(concat(S,apply(x->mul(x,a),S)))));
 if(setsearch(S,want),return([0]));
 ck=modcert(e,G);
 [ck[1],r[1],want,S,ck[2],G]
};
noaxes(q)={
 if(ispower(q,4),return(0));
 my(a=(q+4)/5);
 if(!issquare(a),return(1));
 !issquare(sqrtint(numerator(a))/sqrtint(denominator(a))-1)
};
quotients(m,n)={
 my(q=(m/n)^5,L=eqs(m,n),sc=5*n^5,J=[]);
 for(i=1,3,
  my(e=ellinit([0,L[i].a2*sc^2,0,L[i].a4*sc^4,0]),r=ellrank(e,0),t=elltors(e),G=r[4],ck);
  if(r[1]!=r[2] || #G!=r[2],next);
  if(#G,G=ellsaturation(e,G,3));
  for(j=1,#t[2],if(t[2][j]%2==0,G=concat(G,[t[3][j]])));
  if(#G!=r[1]+1+issquare(e.a2^2-4*e.a4),error("dimension mismatch"));
  ck=modcert(e,G); if(!ck[1],next);
  J=concat(J,[[i,e.a2,e.a4,G,ck[2],r[1]]])
 );
 J
};
prodvec(v,w,b)={
 my(U=[]);
 for(i=1,#v,for(j=1,#w,U=concat(U,[v[i]+b*w[j]])));U
};
atprime(m,n,J,p,K)={
 my(q=Mod(m,p)^5/Mod(n,p)^5,s=Mod(5*n^5,p),arr=[],base=1,live=[],sols=[],tab=vector(p,i,[]),Sq=Mod(1,p),AA=(1-q)/5);
 for(j=1,#J,
  my(A=J[j][2],B=J[j][3],G=J[j][4],F=ellinit([0,A,0,B,0],p),D=[],rep=[],R=[0],idx=Set(apply(k->(k\base)%(1<<#G),K)));
  G=apply(P->if(denominator(P[1])%p==0,[0],lift(Mod(P,p))),G);
  D=[[0]];
  for(x=0,p-1,my(w=Mod(x*(x^2+A*x+B),p));if(issquare(w),my(Q=elladd(F,[x,sqrt(w)],[x,sqrt(w)]));D=concat(D,[lift(Q),lift(ellneg(F,Q))])));
  D=Set(D);
  for(ii=1,#idx,my(i=idx[ii]);
   R=[0];for(k=1,#G,if(bittest(i,k-1),R=lift(elladd(F,R,G[k]))));
   rep=concat(rep,[[i,Set(apply(Q->lift(elladd(F,R,Q)),D))]])
  );
  arr=concat(arr,[[rep,base]]);base*=1<<#G
 );
 for(z=0,1,tab=vector(p,i,[]);for(y=0,p-1,my(t=1+(5*y^4+10*y^2*z^2+z^4)%p);tab[t]=concat(tab[t],[y]));for(x=0,p-1,
  if(z==0 && x!=1,next);my(ys=tab[1+lift(q*(5*x^4+10*x^2*z^2+z^4))]);for(k=1,#ys,my(y=ys[k]);
  my(U=[0]);
  for(j=1,#J,my(i=J[j][1],D=arr[j][1],t,V,aa,Q,ls=[]);
   if(i==1,
    if(!z,Q=[0],t=Mod(y,p)/z;aa=q;V=q*((Mod(x,p)/z)^2+1);Q=lift([s^2*aa*t^2,s^3*aa*t*V])),
    if(i==2,
     if(!z,Q=[0],t=Mod(x,p)/z;aa=q;V=(Mod(y,p)/z)^2+1;Q=lift([s^2*aa*t^2,s^3*aa*t*V])),
     if(!x,Q=[0],t=Mod(y,p)/x;aa=(q+4)/5;V=AA*(Mod(z,p)/x)^2+t^2-q;Q=lift([s^2*aa*t^2,s^3*aa*t*V]))
    )
   );
   if(!ellisoncurve(ellinit([0,J[j][2],0,J[j][3],0],p),Q),error("map failure"));
   for(k=1,#D,if(setsearch(D[k][2],Q),ls=concat(ls,[D[k][1]])));
   U=prodvec(U,ls,arr[j][2])
  );
  live=concat(live,U)
 )));
 setintersect(K,Set(live))
};
glue(m,n,J)={
 my(K=[0],used=[],q=(m/n)^5,base=1);
 for(j=1,#J,base*=1<<#J[j][4]);K=vector(base,i,i-1);
 forprime(p=7,113,
  if((m*n)%p==0 || numerator((q-1)*(q+4)*(4*q+1))%p==0,next);
  if(sum(j=1,#J,J[j][3]*(J[j][2]^2-4*J[j][3])%p==0),next);
  my(L=atprime(m,n,J,p,K));if(#L<#K,used=concat(used,[[p,#L]]));K=L;
  if(!#K,break)
 );
 [K,used]
};
squarein(nf,z)=#nfroots(nf,'x^2-z)>0;
rep(j,k)={
 my(e=ellinit([0,j[2],0,j[3],0]),G=j[4],P=[0]);
 for(i=1,#G,if(bittest(k,i-1),P=elladd(e,P,G[i])));
 P
};
delta(P,e,s2,other)={
 if(#P==1,return(1));
 my(t=P[1]/s2);
 if(t==e,return(e*(e-other)));
 t-e
};
tangentcom(m,n,J,K)={
 my(q=(m/n)^5,d=4*(1-q)/5,h=-q,s2=(5*n^5)^2,D=sqclass(d),H=sqclass(h),nf,sd,sh);
 if(D==H, nf=nfinit('y^2-D);sd=Mod('y,nf.pol)*sqrtint(numerator(d/D))/sqrtint(denominator(d/D));sh=sd*sqrtint(numerator(h/d))/sqrtint(denominator(h/d)), 
  nf=nfinit('y^4-2*(D+H)*'y^2+(D-H)^2);
  my(z=Mod('y,nf.pol),sd0=(z+(D-H)/z)/2,sh0=(z-(D-H)/z)/2);
  sd=sd0*sqrtint(numerator(d/D))/sqrtint(denominator(d/D));sh=sh0*sqrtint(numerator(h/H))/sqrtint(denominator(h/H))
 );
 if(sd^2!=d || sh^2!=h,error("wrong roots"));
 my(rd=[q*sd,sd*sh,2*(q-1)*sh/5],offset=[-q,-q,q],e=offset+rd,other=offset-rd,C=[-2*q*sd,-sd*sh,e[3]-(q+4)*(1+sd)/5],surv=[]);
 for(z=1,#K,my(k=K[z],vals=[]);
  for(j=1,#J,my(N=1<<#J[j][4],i=J[j][1],P=rep(J[j],k%N)); k=k\N; vals=concat(vals,[delta(P,e[i],s2,other[i])/C[i]]));
  if(sum(j=2,#vals,!squarein(nf,vals[j]/vals[1]))==0,surv=concat(surv,[K[z]]))
 );
 [#K,#surv,surv]
};

bigglue(m,n,J,K,lo,hi)={
 my(used=[],q=(m/n)^5);
 forprime(p=lo,hi,
  if((m*n)%p==0 || numerator((q-1)*(q+4)*(4*q+1))%p==0,next);
  if(sum(j=1,#J,J[j][3]*(J[j][2]^2-4*J[j][3])%p==0),next);
  my(L=atprime(m,n,J,p,K));if(#L<#K,used=concat(used,[[p,L]]));K=L;
  if(!#K,break)
 );
 [K,used]
};
for(i=1,2,m=81;n=if(i==1,41,11);J=quotients(m,n);R=glue(m,n,J);T=tangentcom(m,n,J,R[1]);print([m,n,T]);print(bigglue(m,n,J,T[3],127,1009)));
checkzero(m,n,J,K)={
 my(q=(m/n)^5,A=apply(j->apply(P->alpha(P,j[3]),j[4]),J),res=[]);
 for(z=1,#K,
  my(k=K[z],ok=1);for(j=1,#J,my(a=A[j],N=1<<#a,x=1);
   for(i=1,#a,if(bittest(k%N,i-1),x=mul(x,a[i])));
   k=k\N;if(x!=sqclass(if(J[j][1]==3,(q+4)/5,q)),ok=0;break)
  );if(ok,res=concat(res,[K[z]]))
 );res
};
for(i=1,2,m=81;n=if(i==1,41,11);J=quotients(m,n);R=glue(m,n,J);T=tangentcom(m,n,J,R[1]);print([m,n,T[2],checkzero(m,n,J,T[3])]));
