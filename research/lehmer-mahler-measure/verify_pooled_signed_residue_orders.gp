\\ Exact local field data and integer inequalities for the signed order bound.
check(condition,message) = if(!condition,error(message));
degreecounts(field,p) = {
  my(data=idealprimedec(field,p), counts=vector(poldegree(field.pol)));
  for(i=1,#data,counts[data[i].f]++);
  counts;
};
paircount(A,m) = sum(i=1,#A,sum(j=i+1,#A,(A[j]-A[i])%m==0));
stepcount(J,m) = {my(u=(J-1)\m);u*J-m*u*(u+1)/2};
difference_degree(A) = sum(i=1,#A,sum(j=i+1,#A,abs(A[j]-A[i])));
local_exponent(A,p,s,e) = {
  my(span=vecmax(A)-vecmin(A), exponent=0, old=0, level=1);
  while(s<=span,
    exponent+=(level-old)*paircount(A,s);
    old=level;level=min(p*old,old+e);s*=p;
  );
  exponent;
};
run() = {
  my(P=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1);
  my(Q=x^5+x^4-5*x^3-5*x^2+4*x+3);
  my(E=nfinit(P),F=nfinit(Q),J=43,h=2,A=vector(J,i,h*(i-1)));
  my(splitnorms=List(),inertnorms=List(),budget=1,budget37=1,D=difference_degree(A));
  check(abs(subst(P,x,1)*subst(P,x,-1))==1,"relative unramifiedness");
  forprime(p=2,A[#A]+1,
    my(base=degreecounts(F,p),ext=degreecounts(E,p),split=vector(5));
    for(f=1,5,
      my(q=p^f, inherited=if(f%2,0,base[f/2]-split[f/2]));
      \\ At relative split/inert primes the upstairs residue contributions are
      \\ respectively two degree-f primes or one degree-2f prime.
      split[f]=(ext[f]-inherited)/2;
      check(denominator(split[f])==1 && split[f]>=0 && split[f]<=base[f],"residue-degree reconstruction");
      if(q<=A[#A]+1,
        forstep(chi=-1,1,2,
          my(c=if(chi==1,split[f],base[f]-split[f]),s=q-chi,exponent=0,exp37=0);
          if(c,
            for(i=1,c,if(chi==1,listput(splitnorms,q),listput(inertnorms,q)));
            while(s<=A[#A],
              my(m=s/gcd(s,h),np=stepcount(J,m));
              check(np==paircount(A,s),"progression collisions");
              exponent+=np;exp37+=stepcount(37,m);s*=p;
            );
            budget*=q^(2*c*exponent);
            budget37*=q^(2*c*exp37);
          );
        );
      );
    );
  );
  check(Vec(splitnorms)==[32,23,47,59,67,71,79,83],"split norms");
  check(Vec(inertnorms)==[3,81,25,49,13,29,31,37,47,53,67,71],"inert norms");
  check(D==26488 && #digits(budget)==1988,"certificate sizes");
  check(budget*20^D>J^(5*J)*23^D,"positive field bound");
  my(cutoff=101/86);
  my(realupper=37^148*prod(k=1,36,(cutoff^(2*k)+cutoff^(-2*k)-2)^(37-k)));
  check(#digits(budget37)==1304 && realupper<budget37,"one real inverse pair");
  check(subst(P,x,1)<0 && subst(P,x,(23/20)^2)>0,"primitive positive unit");
  \\ A ramified quadratic example with irregular exponents and exact root norms.
  P=x^2-3*x+1;A=[-5,-1,2,4,9];budget=1;
  forprime(p=2,13,
    my(chi=kronecker(5,p),s,rel=1);
    if(chi,s=p-chi,s=gcd(2,p-1);rel=2);
    budget*=p^((2/rel)*local_exponent(A,p,s,rel));
  );
  my(actual=prod(i=1,#A,prod(j=i+1,#A,abs(polresultant(P,x^(A[j]-A[i])-1)))));
  check(actual%budget==0,"ramified and inert higher depths");
  D=difference_degree(A);
  check(actual<=#A^#A*3^D,"independent archimedean degree bound");
  my(Y=9,c=lcm(360,lcm(vector(Y+1,j,j))),seed=x^3-x-1,spherical=polcyclo(30));
  my(G=1+x^6*seed*((x^c-1)\((x-1)*spherical)));
  check(poldegree(G)==c && abs(subst(G,x,1)*subst(G,x,-1))==c-1,"delayed trace field endpoints");
  forprime(p=2,Y,
    my(q=p);
    while(q<=Y,
      forstep(eps=-1,1,2,
        check((Mod(1,p)*(G-1))%(x^(q+eps)-1)==0,"all residue traces absent");
      );
      q*=p;
    );
  );
  print("17 local norm rows, 1988- and 1304-digit certificates, 23/20 and 101/86 height bounds, ramified depths and delayed trace norms passed.");
};
iferr(run(),err,print(err);quit(1));
