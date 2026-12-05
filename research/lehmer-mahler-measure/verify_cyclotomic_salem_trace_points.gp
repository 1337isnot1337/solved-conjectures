\\ All interval endpoints come from rational isolations certified by Sturm counts.
require(ok,msg)=if(!ok,error(msg));

bounds(z,n) = {
  my(q=minpoly(z), roots=polrootsreal(q), d=poldegree(q), scale=10^9);
  require(#roots==d && n%d==0,"totally real conjugate list");
  my(boxes=vector(n));
  for(i=1,d,
    my(h=floor(scale*roots[i]), lo=(h-1)/scale, hi=(h+2)/scale);
    require(polsturm(q,[lo,hi])==1,"Sturm isolation");
    for(j=1,n/d,boxes[(i-1)*(n/d)+j]=[lo,hi]);
    if(i>1,require(boxes[(i-1)*(n/d)][2]<lo,"disjoint rational root boxes"));
  );
  boxes
};

strict_bottoms(y,z,n) = {
  my(a=bounds(y,n), b=bounds(z,n), lo=0, hi=0);
  require(trace(y)==trace(z),"ordinary traces");
  for(i=1,n-1,lo+=a[i][1];hi+=b[i][2];if(lo<=hi,return(0)));
  1
};

main() = {
  my(q=x^5+x^4-5*x^3-5*x^2+4*x+3, t=Mod(x,q), y=vector(12));
  for(i=1,12,y[i]=2*polchebyshev(i,1,t/2));
  require(trace(y[3])==2 && trace(y[9])==2 &&
          norm(2+y[3])==1 && norm(2+y[9])==1,"odd norm obstruction");
  require(trace(y[6])==4 && norm(2+y[6])==81 && norm(2+y[12])==1 &&
          strict_bottoms(y[6],y[12],5),"true doubling transfer");
  q=x^4-2*x^3-2*x^2+3*x+1; t=Mod(x,q);
  my(phi=t^2-t-1, target=1-phi);
  require(polisirreducible(q) && polsturm(q,[-2,2])==3 &&
          polsturm(q,[2,+oo])==1 && phi^2-phi-1==0,"Salem trace data");
  require(minpoly(target)==x^2-x-1,"primitive order-ten trace");
  require(strict_bottoms(target,t,4),"order-ten interior");
  forprime(p=5,127,
    my(m=(p-1)/2,Q=polcyclo(2*p),z=Mod(x,Q), W=z+z^-1, r=minpoly(W));
    require(poldegree(r)==m && -polcoef(r,m-1)==1,"prime-conductor trace");
  );
  print("Verified the odd obstruction, the strict doubling transfer, ",
        "the degree-eight order-ten interior and the prime-conductor traces.");
};
iferr(main(),err,print(err);quit(1));
quit(0);
