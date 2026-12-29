\\ Exact regression for the toral square-root classification and delayed tests.
must(test, message) = if(!test, error(message));
lifttrace(Q) = simplify(x^poldegree(Q)*subst(Q,x,x+1/x));
fixedcount(P,n) = abs(polresultant(P,x^n-1));
rootcount(P,n) = {
  my(v=fixedcount(P,n), r);
  must(issquare(v,&r),"fixed count is not a square");
  r;
};
cosinepoly(n) = {
  my(a=2,b=x,tmp);
  for(i=1,n,tmp=x*b-a;a=b;b=tmp);
  a;
};
oddpoly(n) = 1+sum(j=1,(n-1)/2,cosinepoly(j));
orbitnumer(v,n) = sumdiv(n,r,moebius(n/r)*v[r]);

run() = {
  my(leh=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1);
  my(traceleh=x^5+x^4-5*x^3-5*x^2+4*x+3);
  my(tracepolys=[traceleh,x^2+2*x-9,x^2+5,x-4]);
  my(P,Q,B,Dminus,checks=0,bad=List(),counts,evenCounts,overlap);
  my(f=x^3-x-1, reciprocalF=1-x^2-x^3, h, G, quot, m, S);
  must(lifttrace(traceleh)==leh,"Lehmer trace");
  for(k=1,#tracepolys,
    Q=tracepolys[k]; P=lifttrace(Q);
    must(polisirreducible(P),"example irreducibility");
    Dminus=(-1)^poldegree(Q)*subst(P,x,1);
    forprime(p=3,101,
      B=polresultant(Q,oddpoly(p));
      must(fixedcount(P,p)==B^2*fixedcount(P,1),"odd integral norm");
      must((B-kronecker(Dminus,p))%p==0,"Frobenius norm residue");
      if(k==1 && abs(B)%p!=1,listput(bad,p));
      checks++;
    );
  );
  must(Vec(bad)==[19,53,59,71,79,89,97],"Lehmer prime failures through 101");
  for(k=2,3,
    P=lifttrace(tracepolys[k]);
    counts=vector(48,j,rootcount(P,j));
    for(n=1,#counts,must(orbitnumer(counts,n)%n==0,"signed Galois trace Dold test"));
  );
  P=subst(leh,x,x^2);
  must(polisirreducible(P),"compact example with even degree drop");
  forprime(p=3,101,must(fixedcount(P,p)==fixedcount(leh,p),"nonreduced prime test"));
  evenCounts=vector(30,n,rootcount(P,2*n));
  for(n=1,#evenCounts,
    must(evenCounts[n]==fixedcount(leh,n),"iterated companion realization");
    must(orbitnumer(evenCounts,n)>=0 && orbitnumer(evenCounts,n)%n==0,"positive cycle count");
  );
  h=839; G=x^h*f+reciprocalF;
  must(G%polcyclo(8)==0,"prescribed torsion factor");
  quot=G\polcyclo(8);
  for(n=1,8,if(n%8,must((x*quot+1)%(x^n-1)==0,"unit at torsion input")));
  h=56; P=(x^h*f-reciprocalF)\(x-1);
  must(polisirreducible(P) && subst(P,x,1)==-49 && subst(P,x,-1)==1,"unramified endpoint example");
  must((binomial(-(h+2)/2,2)*(7-h)-(h+2)/2*(-binomial(h,2)+2*h+7)-binomial(h,3)+2*binomial(h,2)+3*h+2)%7==30%7,"simple trace root at two");
  for(n=1,24,must(rootcount(P,n)%7==0,"initial prime dividing both counts"));
  h=8; P=(x^h*f-reciprocalF)\(x-1);
  must(P==leh,"small Coxeter normalization");
  forprime(p=2,5,must(abs(polresultant(P,polcyclo(p)))==1,"small Coxeter period"));
  must((x^6*f-reciprocalF)\(x-1)==polcyclo(30),"spherical Coxeter reference");
  h=6+2520; P=(x^h*f-reciprocalF)\(x-1);
  forprime(p=2,7,
    must((P-polcyclo(30))%polcyclo(p)==0,"equality at selected primitive orders");
    must(abs(polresultant(polcyclo(30),polcyclo(p)))==1,"subplastic normalized delay");
  );
  m=60; Q=(x-3)*(cosinepoly(m)^2-4)-1;
  must(polsturm(Q,[-2,2])==2*m && polsturm(Q,[3,4])==1,"all-period family trace chambers");
  S=lifttrace(Q);
  for(n=1,6,must((S+x^(2*m+1))%(x^n-1)==0,"all-period family fixed count"));
  for(r=2,45,for(k=1,r\2,
    overlap=sum(a=1,r-1,if(gcd(a,r)==1,max(0,k-a)+max(0,k-r+a),0));
    must(overlap<=2*k^2,"overlap of two parallel flips averaged over primitive offsets");
  ));
  print(checks," odd-prime norm and Frobenius comparisons; 96 Dold tests; 30 realized iterates; all delay constructions passed.");
};
iferr(run(),err,print(err);quit(1));
