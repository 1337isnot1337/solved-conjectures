\\ Directed outward rounding is unnecessary here: every interval endpoint is rational.
require(ok,msg)=if(!ok,error(msg));
negint(v)=[-v[2],-v[1]];
addint(v,w)=v+w;
mulint(v,w)={
  my(z=[v[1]*w[1],v[1]*w[2],v[2]*w[1],v[2]*w[2]]);
  [vecmin(z),vecmax(z)]
};
power_trace(z,k) = {
  my(a=[2,2],b=z,c);
  for(i=2,k,c=addint(mulint(z,b),negint(a));a=b;b=c); b
};

check_family(b,prime,tests) = {
  my(C=2*polchebyshev(b,1,x/2), D=2*polchebyshev(b-1,1,x/2));
  my(q=C^2-C*D-D^2, n=2*b, f=factormod(q,prime)[,1]);
  require(polisirreducible(q) && polsturm(q,[-2,2])==n-1 &&
          polsturm(q,[2,+oo])==1,"trace field and Salem signature");
  my(t=Mod(x,q), phi=subst(C,x,t)/subst(D,x,t));
  require(phi^2-phi-1==0 && poldisc(q)%prime,"quadratic block subfield");
  require(vecsort(vector(#f,i,poldegree(f[i])))==concat(vector(n-3,i,1),[3]),
          "single supported Frobenius three-cycle");
  \\ Transitivity on b=4 or 5 sites makes the hypergraph of conjugate triples
  \\ connected: its equal-sized components have size >=3. At either size
  \\ the cycles of connected triples generate the alternating group.
  my(roots=polrootsreal(q), boxes=vector(n), plus=vector(n), scale=10^24);
  for(j=1,n,
    my(h=floor(roots[j]*scale), z=[(h-1)/scale,(h+2)/scale]);
    require(polsturm(q,z)==1 && (j==1 || boxes[j-1][2]<z[1]),
            "distinct Sturm-certified source intervals");
    my(v=mulint(power_trace(z,b),power_trace(z,b-1)));
    require(v[1]*v[2]>0,"sign determines embedding of phi");
    plus[j]=(v[1]>0); boxes[j]=z;
  );
  require(vecsum(plus)==b && plus[n],"native block label");
  for(i=1,#tests,
    my(k=tests[i][1],m=tests[i][2], ys=vector(n,j,power_trace(boxes[j],k)));
    my(lo=vector(2,d,100),hi=vector(2,d,-100),exterior=ys[n][1], near=0);
    for(j=1,n,
      my(d=1+plus[j],v=ys[j]);
      hi[d]=max(hi[d],v[1]);
      if(j<n,
        lo[d]=min(lo[d],v[2]);
        if(plus[j] && v[2]<-2+min(1/4,(exterior-2)/4),near++);
      );
    );
    require(vecmax(lo)<0 && vecmin(hi)>0,"proper bottom set splits a block");
    require(m*(4+vecsum(lo))<1,"twice the averaged scaled lower deficit");
    require(near>=2,"two compact witnesses exclude the negative shift");
    print("b=",b,", power ",k,", dilations 1 through ",m,": unique integral boundary");
  );
};

run() = {
  check_family(4,101,[[13,2],[20,1],[27,5]]);
  check_family(5,6481,[[17,4],[26,2],[29,5]]);
};
iferr(run(),err,print(err);quit(1));
quit(0);
