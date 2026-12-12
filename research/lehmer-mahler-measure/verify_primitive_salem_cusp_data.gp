\\ Exact traces in the Salem factor, with the optional sign factor kept separately.
check(ok,msg)=if(!ok,error(msg));
S=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1;
X=Mod(x,S);
T=X+1/X;
delta=7;
mass=2/7;
v=1/7;
n=poldegree(S);
moment(j)=v*trace(X^j)+2*mass*(-1)^j;
H=matrix(n+1,n+1,i,j,delta*moment(j-i));
check(poldisc(S)==1332031009 && subst(S,x,-1)==1, "local discriminants");
check(moment(0)==2 && moment(1)==-5/7, "normalization and actual denominator");
check(denominator(H)==1 && gcd(matdet(H),7)==1, "scaled Gram is unimodular at seven");

conjelt(s)=subst(lift(s),x,1/X);
src0=delta/(1-X);
sgn=delta/2;
base=vector(n+1,j,v*trace(src0*X^(j-1))+2*mass*sgn*(-1)^(j-1));
check(denominator(base)==1 && content(base)==1, "primitive cross row");
{
for(power=1,150,
  dir=delta*(1+X)*(T+2)^power;
  slopes=vector(n+1,j,v*trace(dir*X^(j-1)));
  idx=0;
  for(j=2,n+1, if(base[1]*slopes[j]!=base[j]*slopes[1],idx=j;break));
  if(idx==0,next);
  m=2*abs(base[1]*slopes[idx]-base[idx]*slopes[1]);
  z=src0+m*dir;
  fvals=vector(2*n+5,j,v*trace(z*conjelt(z)*X^(j-1))+2*mass*sgn^2*(-1)^(j-1));
  if(fvals[1]<=0 || fvals[2]<=fvals[1] || fvals[3]<=fvals[1],next);
  cross=base+m*slopes;
  check(denominator(cross)==1 && content(cross)==1, "primitive marked normal");
  diff=fvals-vector(#fvals,j,fvals[1]);
  check(denominator(diff/delta)==1, "all displacement differences divisible");
  signnorm=(1+fvals[2]-fvals[1])/2;
  fixednorm=-fvals[1]-signnorm;
  eGram=vector(#fvals,j,fvals[j]+(-1)^(j-1)*signnorm+fixednorm);
  check(denominator(eGram)==1 && eGram[1]==0 && eGram[2]==-1 && eGram[3]>0, "completed cusp Gram");
  check(power<150, "found verified boost direction");
  print("Prime-seven obstruction and its primitive stabilized lift checked at direction power ",power,".");
  break;
);
}
check(type(eGram)=="t_VEC", "completed Gram exists");
