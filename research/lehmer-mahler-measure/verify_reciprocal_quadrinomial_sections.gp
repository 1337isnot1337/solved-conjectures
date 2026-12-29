\\ Exact Smith and primitive-quotient checks for nondegenerate reciprocal rectangles.
require(test, message) = if(!test, error(message));
host(A,B,a,b,eps) = A*(1+eps*x^(a+b))+B*(x^a+eps*x^b);

trace_poly(f) = {
  my(d=poldegree(f)/2, a=2, b=x, ret=polcoef(f,d), c);
  for(j=1,d,
    ret+=polcoef(f,d+j)*b;
    c=x*b-a; a=b; b=c
  );
  ret
};

mult_matrix(f, value) = {
  my(d=poldegree(f), z=Mod(x,f), cols=vector(d,j,lift(value*z^(j-1))));
  matrix(d,d,i,j,polcoef(cols[j],i-1))
};

power_index(f, exponent) = {
  my(d=poldegree(f), v=Mod(x,f)^exponent, cols=vector(d,j,lift(v^(j-1))));
  abs(matdet(matrix(d,d,i,j,polcoef(cols[j],i-1))))
};

outside(k,s) = {
  my(common=gcd(k,s));
  require(k>0,"power order lost rank");
  while(common>1,k/=common; common=gcd(k,s));
  k
};

{
  my(specs=[[1,2,1,6,1],[1,3,3,5,1],[1,2,3,5,-1],[1,3,3,10,1],[1,2,3,7,1],[1,3,4,7,1],[1,-2,3,8,-1],[1,-3,4,9,1]]);
  my(smith=0, powers=0, banks=0, local=0);
  for(i=1,#specs,
    my(A=specs[i][1], B=specs[i][2], a=specs[i][3], b=specs[i][4], eps=specs[i][5]);
    my(delta=abs(A^2-B^2), N=a+b, M=b-a, g=gcd(N,M), fac=factor(host(A,B,a,b,eps))[,1]);
    for(j=1,#fac,
      my(H=fac[j], d=poldegree(H));
      if(poliscyclo(H) || d%2 || polrecip(H)!=H,next);
      my(Q=trace_poly(H), z=Mod(x,H), U=1+eps*z^N, V=1+eps*z^M,T=U/B);
      require(denominator(lift(T))==1 && V==-A*T/z^a,"common integral generator");
      my(common=matsnf(mult_matrix(H,T)));
      require(matsnf(mult_matrix(H,U))==abs(B)*common && matsnf(mult_matrix(H,V))==abs(A)*common,"scaled Smith forms");
      if(eps==-1 || ((N/g)%2 && (M/g)%2),
        require(matsnf(mult_matrix(H,z^g+eps))==common,"signed gcd ideal"),
        my(k=poldegree(gcd(H*Mod(1,2),(x^g-1)*Mod(1,2))));
        require(Vec(common)==vector(d,l,if(l<=k,2,1)),"mixed elementary defect")
      );
      smith++;
      for(ii=1,2,
        my(k=if(ii==1,a,b));require(outside(power_index(H,k),delta)==1,"power index outside determinant");powers++
      );
      for(ii=1,2,forstep(sgn=-1,1,2,
        my(k=if(ii==1,a,b), cap=abs(A+sgn*B*if(ii==1,1,eps)), K=1);
        fordiv(2*k,n,if(n>2 && ((x^k-sgn)%polcyclo(n)==0),K*=polcyclo(n)));
        if(poldegree(K)>0,
          my(D=matsnf(mult_matrix(H,Mod(K,H))));require(cap%D[1]==0,"combined signed-bank annihilator");banks++
        )
      ));
      for(n=3,60,
        my(ra=n/gcd(a,n), rb=n/gcd(b,n), r=if(setsearch([3,4,6],ra),ra,rb));
        if(!setsearch([3,4,6],r),next);
        my(psi=trace_poly(polcyclo(n)), D=matsnf(mult_matrix(Q,Mod(psi,Q))), bad=if(r==4,2,3));
        if(delta%bad,bad=1);
        for(k=2,#D,require(bad%D[k]==0,"more than one high primary invariant"));
        local++
      )
    )
  );
  print(smith," Smith pairs, ",powers," power-order indices, ",banks," combined annihilators and ",local," projected real Smith forms passed.")
}

{
  my(count=0);
  forprime(p=7,101,
    if(p%12!=5,next);
    my(n=3*p, f=host(1,2,3,p,1), phi=polcyclo(n), psi=trace_poly(phi), fac=factor(f));
    require(abs(polresultant(f,phi))==3^(p-1),"exceptional full norm");
    require(poldegree(gcd(psi*Mod(1,3),(x^3-x)*Mod(1,3)))==0,"unexpected scalar at 3");
    my(total=0,largest=0);
    for(i=1,matsize(fac)[1],
      my(H=fac[i,1]);
      if(polresultant(H,phi)%3,next);
      require(polrecip(H)==H && !poliscyclo(H) && fac[i,2]==1,"contributing factor is not simple reciprocal nontorsion");
      my(Q=trace_poly(H), D=matsnf(mult_matrix(Q,Mod(psi,Q))), k=sum(j=1,#D,D[j]==3));
      require(vecprod(D)==3^k,"real group is not elementary at 3");
      total+=k;largest=max(largest,k)
    );
    require(2*total==p-1 && 6*largest>=p-1,"missing exceptional rank");
    count++
  );
  print(count," fully factored exceptional period families passed.")
}
