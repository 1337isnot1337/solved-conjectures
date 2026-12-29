\\ Test the section identities over Q and in finite characteristic.
check(ok,msg)=if(!ok,error(msg));
tracepower(n,t)={my(a=2,b=t,c);if(n==0,return(a));for(i=2,n,c=t*b-a;a=b;b=c);b;}
{
my(traces=[y^2-2*y-1,y^3-3*y+3,(y^2+1)^2,y^5+y^4-5*y^3-5*y^2+4*y+3]);
for(i=1,#traces,
  my(Q=traces[i],d=poldegree(Q),P=Pol(x^d*subst(Q,y,x+1/x)),m=2*d+2);
  my(D=vector(64,i,tracepower(i-1,y)),C=vector(64,i,D[i]%Q),G=(D-C)/Q);
  forprime(p=2,7,for(b=0,p-1,
    my(f=Mod(1,p)*P*(x^2-b*x+1),z=Mod(x,f),red=f/gcd(f,x^2-1));
    my(g=vector(64,i,Mod(subst(G[i],y,b),p)));
    for(n=d,40,
      my(W=z^(n+d-1)*(z^2-1));
      check(polcoef(lift(W),m-1)==g[n+1],"leading-coefficient evaluation");
      check(W*z^(-n-d+1)*(z^-2-1)==4-(z+1/z)^2,"quotient norm");
      for(s=d+1,2*d,
        my(zeros=sum(j=0,s-1,g[n+j+1]!=0)==0,period=0);
        for(j=0,2*d-1-s,
          my(pow=Mod(x,red)^(n+d-1-j));
          if(pow==1 || pow==-1,period=1;break);
        );
        check(zeros==period,"period criterion in all characteristics");
      );
    );
    if(b==0,
      my(w=z,h=1);while(w!=1,w*=z;h++;if(h>250000,error("finite test period exceeded")));
      my(n=h*ceil(2*d/h)-d+1);
      check(z^(n+d-1)==1 && poldegree(lift(z^(n+d-1)*(z^2-1)))==2,"sharp window");
    );
  ));
  if(polisirreducible(P) && !poliscyclo(P),
    for(n=d,40,
      my(c=C[n+1],e=C[n+2],K=e^2+c^2-y*c*e+y^2-4,H=gcd(G[n+1],G[n+2]));
      check(K!=0 && K%Q==0 && (K/Q)%H==0 && poldegree(H)<d,"two-section excess degree");
      for(j=2,d,H=gcd(H,G[n+j+1]));
      check(poldegree(H)==0,"rational window isolates target");
    );
  );
);
}
{
for(d=2,6,for(a=1,3,for(b=-3,3,if(b,
  for(k=1,d-1,for(v=-2,2,
    my(A=a+v*x^k+b*x^d,F=Pol(x^d*(A*subst(A,x,1/x)-1)/(a*b)));
    if(denominator(content(F))==1 && abs(polcoef(F,d))<=2,
      check(!polisirreducible(F) || poliscyclo(F),"critical width and central coefficient");
    );
  ));
))));
}
{
my(Q=y^2-12,P=x^4-10*x^2+1,D=tracepower(3,y),E=tracepower(4,y));
check((D-D%Q)/Q==y && (E-E%Q)/Q==y^2+8,"first two quotients present Z/8");
my(z=Mod(x,Mod(1,8)*P*(x^2+1)),w=z,h=1);
while(w!=1,w*=z;h++;if(h>10000,error("composite period exceeded")));
for(j=1,3,
  my(T=tracepower(2+j*h,y),G=(T-T%Q)/Q);
  check(Mod(subst(G,y,0),8)==1,"third quotient equals one over the nonreduced finite ring");
);
}
print("Verified section windows, characteristic-dependent periods, excess degree and critical-width exclusions.");
