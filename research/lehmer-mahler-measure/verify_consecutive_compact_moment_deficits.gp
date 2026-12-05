\\ Exact checks for consecutive-large-power-sums-in-the-real-polytope-of-compact-moments.md.
ramanujan(q,j) = sumdiv(gcd(q,j),e,e*moebius(q/e));
orbitmean(q,j) = ramanujan(q,j)/eulerphi(q);
gap(q,n) = 1 + orbitmean(q,1) - orbitmean(q,n) - orbitmean(q,n+1);
fejer(q,n) = (eulerphi(q)*n + 2*sum(j=1,n-1,(n-j)*ramanujan(q,j)))/(eulerphi(q)*n^2);
moments(P,k) = vector(k,j,-j*polcoef(log(Polrev(Vec(P)) + O(x^(k+1))),j));
check(b,msg) = if(!b,error(msg));

{
  my(minimum=1, value);
  for(q=3,128,
    for(n=1,q,
      value=gap(q,n);
      if(n%q==0 || (n+1)%q==0,
        check(value==0,"on-divisor gap"),
        check(value>=1/4,"off-divisor gap");
        minimum=min(minimum,value)
      )
    )
  );
  check(minimum==1/4 && gap(30,4)==1/4,"sharpness");
  for(m=1,8,for(q=3,50,for(n=1,12,
    check(1+orbitmean(q,m)-orbitmean(q,m*n)-orbitmean(q,m*(n+1))
       ==gap(q/gcd(q,m),n),"dilation")
  )));
  print("Sharp orbit coefficient and dilations passed.");
}

{
  my(expected=[1/4,9/50,85/576,79/768,61/648,79/968,97/1568,3/50],i=0);
  forprime(d=7,61,
    my(n=d-1,D=2*d,s=2^(logint(n,2)+1),top=0,mask,model,
       P=x^(2*d)-x^(d+1)-x^d-x^(d-1)+1);
    mask=vector(d,j,if(j<n,0,j));
    check(moments(P,d)==mask,"native Newton moments");
    check(moments(x^D+1,n-1)==vector(n-1),"zero prefix");
    model=subst(polcyclo(6),x,x^n);
    check(poldegree(model)+2/s*s==D && poldegree(gcd(model,x^s+1))==0,
          "disjoint fractional padding");
    check(moments(model,n)+2/s*moments(x^s+1,n)==vector(n,j,mask[j]),
          "fractional boundary moments");
    if(d<32,
      for(q=3,2*D^2,
        if(eulerphi(q)<=D && n%q && d%q,top=max(top,fejer(q,n)))
      );
      i++;
      check(top==expected[i],"finite orbit maximum");
      check(D/n^2+4*top<D/n,"finite Fejer contradiction")
    )
  );
  print("Fractional real model and all eight finite Fejer bounds passed.");
}

{
  my(attempts=0);
  for(w=0,2,
    my(d=5*w+7);
    for(code=0,5^(w+1)-1,
      my(v=digits(code,5),a=vector(w+1,i,if(i<=#v,v[#v+1-i],0)-2),
         A=a[1]+sum(j=1,w,a[j+1]*(x^j+x^(-j))), P=Pol(x^(2*d)+x^d*A+1),
         S=log(Polrev(Vec(P))+O(x^(4*d+1))),
         s2=-2*d*polcoef(S,2*d),s4=-4*d*polcoef(S,4*d),
         h1, h2, compact);
      \\ Shift negative Laurent exponents before requesting a coefficient.
      h1=polcoef(Pol(x^(2*w)*A^2),2*w);
      h2=polcoef(Pol(x^(4*w)*A^4),4*w);
      check(s2==d*(h1-2) && s4==d*(h2-4*h1+2),"separated moments");
      compact=poliscycloprod(P);
      check(compact==(abs(s2)<=2*d && abs(s4)<=2*d),"two-moment recognition");
      attempts++
    )
  );
  forstep(d=7,33,2,
    for(w=0,(d-1)\5,
      my(cnt=0);
      for(b=-2,2,
        my(P=x^(2*d)+b*x^d+1);
        if(subst(P,x,1)*subst(P,x,-1),cnt++;check(issquarefree(P),"constant model"))
      );
      for(j=1,w,forstep(e=-1,1,2,
        my(P=(x^(d-j)+e)*(x^(d+j)+e));
        if(subst(P,x,1)*subst(P,x,-1),cnt++;check(issquarefree(P),"paired model"))
      ));
      check(cnt==3+(w+1)\2,"late count")
    )
  );
  print("Two-moment recognition and late counts passed on ",attempts," inputs.");
}
