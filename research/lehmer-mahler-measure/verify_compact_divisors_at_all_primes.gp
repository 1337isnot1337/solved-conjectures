\\ Exact checks for compact-divisors-at-every-prime-on-a-subplastic-reciprocal-family.md.
check(b,msg)=if(!b,error(msg));
family(d)=x^(2*d)-x^(d+1)-x^d-x^(d-1)+1;
native_gcd(d,C,p)=poldegree(gcd(Mod(1,p)*family(d),Mod(1,p)*C));

{
  my(hits=List(), Z, rem, c);
  foreach(divisors(30),m,
    Z=Mod(x,polcyclo(m));
    for(r=0,m-1,if(gcd(r,m)==1,
      rem=lift(Z^r+Z^(-r)-Z-Z^(-1)-1);
      c=abs(content(rem));
      if(c!=1,listput(hits,[m,r,c]))
    ))
  );
  check(Vec(hits)==[[5,2,2],[5,3,2],[10,3,2],[10,7,2]],"primitive-order table");
  print("All eight conductor tables passed.");
}

{
  my(tests=0, P, desired, C);
  forprime(d=7,47,
    forprime(p=2,41,
      P=Mod(1,p)*family(d);
      check(poldegree(gcd(P,deriv(P)))<=9,"squarefree defect");
      for(q=1,140,
        C=polcyclo(q);
        desired=(p==2 && (q==5 || q==10) && (d%5==2 || d%5==3));
        check((native_gcd(d,C,p)==eulerphi(q))==desired,"complete compact divisor");
        check(poldegree(gcd(P,x^q-1))<=6*sqrtint(q),"scheme-theoretic short binomial");
        if(desired,check(native_gcd(d,C^2,p)==4,"no repeated exceptional factor"));
        tests++
      )
    )
  );
  print("Complete divisors and binomial bounds passed for ",tests," prime/order inputs.");
}

\\ Exact finite integer optimization to test partial gcds, with all real orders also available.
\\ A prime-to-p order m is one item class; adding t copies of Phi_m costs t*phi(m).
\\ All other orders reduce to a corresponding number of such copies at the same cost.
budget_gcd(d,p,T)={
  my(dp=vector(T+1),old,ph,G,P=Mod(1,p)*family(d),v);
  for(m=1,2*T^2,
    ph=eulerphi(m);
    if(m%p==0 || ph>T,next);
    G=Mod(1,p)*polcyclo(m);
    v=vector(T\ph,t,poldegree(gcd(P,G^t)));
    if(v[1]==0,next);
    old=dp;
    for(t=1,#v,for(j=t*ph,T,
      dp[j+1]=max(dp[j+1],old[j-t*ph+1]+v[t])
    ))
  );
  return(dp[T+1])
};

visit_products(d,p,ord,i,left,C)={
  if(i>#ord,return(native_gcd(d,C,p)));
  my(q=ord[i],ph=eulerphi(q),F=polcyclo(q),prod=C,best=0);
  for(j=0,left\ph,
    best=max(best,visit_products(d,p,ord,i+1,left-j*ph,prod));
    prod*=F
  );
  return(best)
};
all_products(d,p,T)=visit_products(d,p,select(q->eulerphi(q)<=T,vector(2*T^2,j,j)),1,T,1);

{
  forprime(d=7,13,forprime(p=2,7,for(T=1,7,
    check(budget_gcd(d,p,T)==all_products(d,p,T),"native-budget optimization")
  )));
  print("Integer optimization agrees with enumeration of every small-budget product.");
}
