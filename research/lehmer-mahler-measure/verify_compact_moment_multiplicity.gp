\\ Exact checks of the bounded-multiplicity cyclotomic construction.
require(test, message) = if(!test, error(message));

ramanujan(order, j) = {
  my(r = order/gcd(order,j));
  moebius(r)*eulerphi(order)/eulerphi(r)
};

fitprefix(native, K, cap) = {
  my(degree = poldegree(native), moments = polsym(native,K));
  my(q = nextprime(K+2), p = q, factors = Map(), counts = [0,0]);
  for(d=1,K,
    my(a = sumdiv(d,j,moebius(d/j)*moments[j+1])/d);
    require(denominator(a)==1,"integral cycle count");
    my(left = abs(a));
    while(left,
      my(copies = min(cap,left));
      p = nextprime(p+1);
      fordiv(d,e,
        my(order = e*p*if(a>0,q,1));
        require(!mapisdefined(factors,order),"private prime collision");
        mapput(factors,order,copies);
      );
      counts[if(a>0,1,2)]++;
      left -= copies;
    );
  );
  my(orders = Vec(factors));
  my(used = sum(i=1,#orders,eulerphi(orders[i])*mapget(factors,orders[i])));
  my(room = degree-used);
  require(room>K && room%2==0,"exact-degree padding space");
  fordiv(2*room,e,if(room%e,
    my(old = 0);
    if(mapisdefined(factors,e),old=mapget(factors,e));
    mapput(factors,e,old+1);
  ));
  orders = Vec(factors);
  require(vecmin(orders)>2 && mapisdefined(factors,2*room),"nonreal padding orbit");
  require(vecmax(vector(#orders,i,mapget(factors,orders[i])))<=cap+1,"multiplicity cap");
  my(model = prod(i=1,#orders,polcyclo(orders[i])^mapget(factors,orders[i])));
  require(poldegree(model)==degree && polsym(model,K)==moments,"native moment match");
  for(j=1,K,
    my(s = sum(i=1,#orders,mapget(factors,orders[i])*ramanujan(orders[i],j)));
    require(s==moments[j+1] && polcoef(model,degree-j)==polcoef(native,degree-j),"Newton coefficient match");
  );
  print("degree ",degree,", K=",K,", group cap ",cap,", preliminary degree ",used,", signed group counts ",counts);
  counts
};

\\ Enumerate products directly and compare with the coefficient count below.
enumerate(orders,index,room,cap,product,target,{visit=(p)->1}) = {
  if(room==0,return(if(polsym(product,2)==target,visit(product),0)));
  if(index>#orders,return(0));
  my(q=orders[index], factor=polcyclo(q), d=poldegree(factor), result=0);
  for(v=0,min(cap,room\d),
    result += enumerate(orders,index+1,room-v*d,cap,product*factor^v,target,visit);
  );
  result
};

countfiber(native,cap) = {
  my(target=polsym(native,2), d=target[1], base=2*d+1);
  my(orders=select(q->eulerphi(q)<=d,[3..2*d^2]));
  \\ Encode (degree, degree+s1, degree+s2) in base 2d+1. All digits fit for degree <= d.
  my(last=d*base^2+(d+target[2])*base+(d+target[3]), series=1+O('z^(last+1)));
  for(i=1,#orders,
    my(q=orders[i], w=eulerphi(q));
    my(index=w*base^2+(w+ramanujan(q,1))*base+w+ramanujan(q,2));
    series *= sum(v=0,cap,'z^(v*index));
  );
  my(coefficient=polcoef(series,last));
  require(coefficient==enumerate(orders,1,d,cap,1,target),"integer-point coefficient");
  print("degree ",d,", moments ",target[2],", ",target[3],", cap ",cap,", products ",coefficient);
  coefficient
};

native = (x^360*(x^3-x-1)-(1-x^2-x^3))/(x-1);
require(polisirreducible(native),"irreducible Coxeter fixture");
both = fitprefix(native,3,1);
require(vecmin(both)>0,"both signs of the construction");
fitprefix((x-1)^6*(x^1800+1),5,2);
require(countfiber(polcyclo(5)*polcyclo(15),1)>0,"nonempty binary fiber");
require(countfiber(polcyclo(5)^2,2)>0,"nonempty multiplicity-two fiber");
require(countfiber((x-3)^6,2)==0,"empty fiber");

\\ Send an entire cell to the first two moments of the actual degree-362 Salem fixture.
checkimage(p) = {
  my(corrector=polcyclo(11)*polcyclo(35)*polcyclo(70), degree=poldegree(native));
  my(room=degree-poldegree(p)-poldegree(corrector), model=p*corrector*(x^room+1));
  require(room>2 && room%2==0 && polsym(model,2)==polsym(native,2),"common correction");
  require(vecmax(factor(model)[,2])<=3,"combined multiplicity budget");
  1
};
cellorders=select(q->eulerphi(q)<=12,[3..288]);
require(enumerate(cellorders,1,12,1,1,[12,0,0]~,checkimage)==13,"all members of the cell retained");
print("All 13 distinct products injected into the same native degree-362 moment slice.");
