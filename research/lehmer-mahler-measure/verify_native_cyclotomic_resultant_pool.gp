\\ Native-degree primitive norms and compact reductions, using exact integers.
require(test, message) = if(!test,error(message));
orders(T) = select(q->eulerphi(q)<=T,[1..2*T^2]);

\\ Compare log(R)/phi(q) without real logarithms or rounding.
cmpnorm(a,b) = sign(a[1]^b[2]-b[1]^a[2]);

checkpool(P,T) = {
  my(d=poldegree(P), pool=orders(T), deg=0, layerdeg=0, normprod=1);
  my(rempol=Mod(1,P), samples=List());
  require(polisirreducible(P),"irreducible input");
  for(i=1,#pool,
    my(q=pool[i], phi=eulerphi(q), factor=polcyclo(q), copies=T\phi);
    my(R=abs(polresultant(P,factor)));
    require(R>0,"nonzero integer norm");
    normprod *= R^copies;
    rempol *= Mod(factor,P)^copies;
    deg += phi*copies;
    if(4*phi>=T,listput(samples,[R,phi,q]));
  );
  for(j=1,T,
    layerdeg += sum(i=1,#pool,if(eulerphi(pool[i])<=T/j,eulerphi(pool[i]),0));
  );
  require(layerdeg==deg,"degree by squarefree layers");
  my(remainder=lift(rempol), g=content(remainder));
  require(normprod==abs(polresultant(P,remainder)) && normprod%(g^d)==0,"norm and content");
  my(sorted=vecsort(Vec(samples),cmpnorm), mid=sorted[(#sorted+1)\2]);
  for(i=1,#sorted-1,require(cmpnorm(sorted[i],sorted[i+1])<=0,"exact median order"));
  print("degree ",d,", cutoff ",T,", envelope degree ",deg,", sample size ",#sorted,", median order ",mid[3],", integer content ",g);
  [g,mid,deg]
};

P=x^4-2*x^3-2*x^2-2*x+1;
small=checkpool(P,4);
require(lift(Mod(1,2)*(P-polcyclo(8)))==0 && lift(Mod(1,3)*(P-polcyclo(5)))==0,"different compact reductions");
require(small[1]%6==0,"both primes in the content");
require(polresultant(P,polcyclo(8))==2^4 && polresultant(P,polcyclo(5))==3^4,"native congruence norms");

checkpool(x^15-2,15);
checkpool(x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1,10);
checkcox(q) = {
  my(P=(x^(q+1)*(x^3-x-1)-(1-x^2-x^3))/(x-1));
  require(isprime(q) && q%30==29 && polisirreducible(P),"Coxeter class");
  require(poldegree(P)==eulerphi(q)+4 && polresultant(P,polcyclo(q))==1,"exceptional large order");
  require(Mod(P-(x+1)*polcyclo(3),polcyclo(q))==0,"evaluation at primitive roots");
  print("irreducible Salem degree ",poldegree(P),", primitive norm one at order ",q);
};
checkcox(29);
checkcox(59);

checklocal(P,T,smallprimes) = {
  my(pool=orders(T), d=poldegree(P), stripped=List(), collisions=0, residuehits=0, reduced=0);
  for(i=1,#pool,
    my(q=pool[i], phi=eulerphi(q), R=abs(polresultant(P,polcyclo(q))), native=R);
    if(4*phi<T,next);
    my(powers=factor(q), ff=factor(R));
    for(j=1,matsize(powers)[1],
      my(p=powers[j,1], m=q/p^powers[j,2], red=Mod(1,p)*P);
      my(h=poldegree(gcd(red,Mod(1,p)*polcyclo(m))));
      require((R%p==0)==(h>0),"ramified part and residual order");
      if(h>0,collisions++; require(polresultant(P,polcyclo(m))%p==0,"imprimitive divisor descends"));
      native /= p^valuation(native,p);
    );
    for(j=1,matsize(ff)[1],
      my(p=ff[j,1]);
      if(q%p,
        my(h=poldegree(gcd(Mod(1,p)*P,Mod(1,p)*polcyclo(q))), f=if(q==1,1,znorder(Mod(p,q))));
        require(h>0 && h%f==0 && ff[j,2]%f==0,"residual order and norm of the prime ideal");
        residuehits++;
      );
    );
    for(j=1,#smallprimes,my(p=smallprimes[j]); native /= p^valuation(native,p));
    if(native!=R,reduced++);
    listput(stripped,[native,phi,q]);
  );
  my(sorted=vecsort(Vec(stripped),cmpnorm));
  print("degree ",d,", ramified hits ",collisions,", exact-order hits ",residuehits,", stripped samples ",reduced,", stripped median order ",sorted[(#sorted+1)\2][3]);
};

checklocal(x^4-2*x^3-2*x^2-2*x+1,4,[2,3]);
checklocal(x^15-2,15,[2,3]);
checklocal(x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1,10,[2,5]);

checkpoints(P,D,T) = {
  my(pool=orders(D), ways=vector(D+1,i,0), marked=List(), z='z);
  ways[1]=1;
  for(i=1,#pool,
    my(q=pool[i],w=eulerphi(q),good=0);
    if(w<=T && 4*w>=T,
      my(R=abs(polresultant(P,polcyclo(q))), primes=factor(q));
      for(j=1,matsize(primes)[1],my(p=primes[j,1]); R /= p^valuation(R,p));
      good=R>1;
    );
    my(old=ways);
    for(k=w,D,ways[k+1] += ways[k-w+1]+if(good,(z-1)*old[k-w+1],0));
    if(good,listput(marked,w));
  );
  my(num=vector(D+1,i,subst(ways[i],z,1)), poly=ways[D+1]);
  my(first=sum(i=1,#marked,num[D-marked[i]+1]), second=0);
  for(i=1,#marked,for(j=1,i-1,my(w=marked[i]+marked[j]); if(w<=D,second+=2*num[D-w+1])));
  require(subst(deriv(poly,z),z,1)==first && subst(deriv(deriv(poly,z),z),z,1)==second,"degree slices and factor inclusion moments");
  print("exact degree ",D,", ",num[D+1]," lattice points, ",#marked," marked orders, moments ",first,", ",second);
};
checkpoints(x^4-2*x^3-2*x^2-2*x+1,16,4);
checkpoints(x^5-2,25,5);
