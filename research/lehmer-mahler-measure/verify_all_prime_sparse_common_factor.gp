\\ Finite checks for all-prime sparse common factors of the Salem sections.
check(ok,label)=if(!ok,error(label));
vpoly(t)=t^2*(t-1)*(t^2+2*t+2);

{
  my(A=27,M=A-10,N=M^2+1,cap=4^N+120+28800*M);
  my(c=1,D=6); while(D<=2*cap+2,c++;D*=6);
  my(W=simplify(y^5*vpoly(y+1/y)),W2=W^2);
  my(torsion_bound=2*N*eulerphi(4*A),dyadic_part=2^logint(torsion_bound,2)*2);
  check(dyadic_part>torsion_bound && dyadic_part%2==0,"dyadic exclusion");
  check(poldegree(W)==10 && poldegree(W2)==20 && pollead(W2)==1,"top Laurent coefficients");

  forprime(p=2,31,
    my(one=Mod(1,p));
    \\ The quotient represents all nonzero roots of the prescribed Y-fiber.
    my(fiber=if(p==2,y^2+y+1,if(p==3,y^4+2*y^3+4*y^2+2*y+1,y^2+1))*one);
    my(v=Mod(y,fiber),T=v+1/v,weight=vpoly(T));
    check(weight==0 && D*(v^A+v^(-A))==0,"specialization at Y0");
    my(dv=subst(deriv(vpoly(y)),y,T)*(1-1/v^2)-D*A*(v^(A-1)-v^(-A-1)));
    check(poldegree(gcd(lift(dv),fiber))==0,"simple Eisenstein fiber over the algebraic closure");
    for(i=1,M,
      my(peak=N-i^2+2*i*(i+10));
      for(k=1,M,
        check(peak-(N-k^2+2*i*(k+10))==(k-i)^2,"exposed coefficient margin");
        check(peak>-(N-k^2)+2*i*(10-k),"opposite coefficient margin");
      );
      check(peak-2*i*A==(M-i)^2+1 && peak>N && peak>10*i,"pure coefficient margins");
    );
    forstep(j=64,128,32,
      my(m=A*j+1,S=one*x^(m-N)*(x-1)^(2*N));
      for(u=-5,5,S+=one*polcoef(W,u+5)*x^(m+j*u));
      for(i=1,M,for(u=-10,10,
        my(e=N-i^2,val=one*polcoef(W2,u+10));
        S+=val*(x^(m+e+(i+u)*j)+x^(m-e+(u-i)*j));
      ));
      S-=one*D*(x^(m+A*j)+x^(m-A*j));
      check(poldegree(S)==2*m && pollead(S)==1 && polcoef(S,0)==1,"native unit polynomial");
      my(weights=Set(vector(M,i,lift(Mod(N-i^2+j*(i+10),p)))));
      check(#weights>1,"logarithmic derivative not scalar");
      my(repeated=poldegree(gcd(S,deriv(S))));
      check(repeated<=8*N*A,"specialized derivative-resultant bound");
    );
  );

  \\ The leading Y face is X-D. Here the test at X=2 is an exact sign.
  my(j=64,Y=2^j,evaluated=1/2^N+vpoly(Y+1/Y));
  for(i=1,M,my(z=2^(N-i^2)*Y^i);evaluated+=vpoly(Y+1/Y)^2*(z+1/z));
  evaluated-=D*(Y^A+1/Y^A);
  check(evaluated<0,"native exterior beyond two");

  \\ The triangle curve 1+X+Y has more vertices than a binomial test.
  \\ The first case has p|k and a positive gcd, testing multiplicity transfer.
  my(cases=[[2,2,3,2],[3,7,15,3],[5,19,47,2],[7,23,80,4]]);
  for(i=1,#cases,
    my(p=cases[i][1],j=cases[i][2],b=cases[i][3],k=cases[i][4]);
    my(v=round(k*b/j),t=k*b-j*v,shift=max(0,-t),one=Mod(1,p));
    my(F=one*(1+x+y),U=one*(1+x^b));
    my(R=one*(x^shift+x^(t+shift)*y^v));
    my(res=polresultant(one*(1+x^k+y^k),R,y));
    my(S=subst(F,y,x^j),computed=gcd(subst(S,x,x^k),subst(U,x,x^k)));
    check(subst(R,y,x^j)==x^shift*subst(U,x,x^k),"lifted exponents");
    check(res!=0 && res%computed==0,"specialized resultant with multiplicity");
    check(poldegree(computed)==k*poldegree(gcd(S,U)),"degree under power substitution");
    if(i==1,check(poldegree(computed)==4,"inseparable multiplicity fixture"));
  );
  print("All 11 primes through 31 pass the special-fiber and exposed-corner checks.");
  print("33 native derivative checks; 4 resultant fixtures, including an inseparable positive gcd.");
  print("A=",A,", M=",M,", N=",N,", D=6^",c,", torsion-free stride ",dyadic_part,".");
}
