\\ Exact rational face, integral prefix, squarefree orbit correction, and padding.
require(ok, message) = if(!ok, error(message));
ram(q,j) = { my(r=q/gcd(q,j)); moebius(r)*eulerphi(q)/eulerphi(r) };

fractional_example() = {
  my(a=polcyclo(4)*polcyclo(6)*polcyclo(10), b=polcyclo(3)*polcyclo(4)*polcyclo(5));
  my(target=polsym(polcyclo(3)^2*polcyclo(6)^2,3));
  require((polsym(a,3)+polsym(b,3))/2==target,"exact fractional moment midpoint");
  my(orders=select(q->eulerphi(q)<=8,[3..128]), candidates=List());
  \\ phi(q) >= sqrt(q/2), so the box lists all possible orders.
  for(mask=0,2^#orders-1,
    my(selected=select(i->bittest(mask,i-1),[1..#orders]));
    if(sum(i=1,#selected,eulerphi(orders[selected[i]]))!=8,next);
    my(m=polsym(prod(i=1,#selected,polcyclo(orders[selected[i]])),3));
    if(m[2]==0 && m[3]==-4,listput(candidates,m[4]));
  );
  require(vecsort(Vec(candidates))==[-3,3],"all squarefree third moments");
  print("Degree-eight slice: two squarefree candidates after the first two tests, third moments -3 and 3.");
};

padding_orders(K,room) = {
  my(r=2,s=3);
  while(r<=K,r*=2); while(s<=K,s*=3);
  my(t=lift(Mod(room/2,s)/Mod(r/2,s))); if(!t,t=s);
  my(u=(room-r*t)/(2*s));
  require(denominator(u)==1 && u>=1,"padding split");
  my(first=select(q->(r*t)%q!=0,divisors(2*r*t)));
  my(second=select(q->(s*u)%q!=0,divisors(3*s*u)));
  for(i=1,#first,
    require(valuation(first[i],2)>valuation(r,2) && valuation(first[i],3)<=valuation(s,3),"first block"));
  for(i=1,#second,require(valuation(second[i],3)>valuation(s,3),"second block"));
  my(v=concat(first,second));
  require(#Set(v)==#v && vecmin(v)>2,"squarefree nonreal padding");
  require(sum(i=1,#v,eulerphi(v[i]))==room,"padding degree");
  for(j=1,K,require(sum(i=1,#v,ram(v[i],j))==0,"padding moment"));
  v
};

rounding_example() = {
  my(K=2, native=polcyclo(6)^3*polcyclo(1024)^3, bulk=polcyclo(6)*polcyclo(1024));
  \\ Half-scaled feasible vertex has nonzero entries 3/2 and 3/2.
  my(columns=matrix(3,2,i,j,if(i==1,eulerphi([6,1024][j]),ram([6,1024][j],i-1))));
  require(matrank(columns)==2 && columns*[3/2,3/2]~==polsym(native,K)/2,"scaled vertex");
  my(target=polsym(native,K)-polsym(bulk,K), units=List(), q=5, p=q);
  for(d=1,K,
    my(a=sumdiv(d,j,moebius(d/j)*target[j+1])/d);
    require(denominator(a)==1,"residual integral Euler coordinate");
    for(copy=1,abs(a),
      p=nextprime(p+1);
      fordiv(d,e,listput(units,e*p*if(a>0,q,1)));
    );
  );
  my(v=Vec(units), room=target[1]-sum(i=1,#v,eulerphi(v[i])));
  require(#v>0 && room>6*K^2,"live residual with room");
  v=concat(v,padding_orders(K,room));
  require(#Set(v)==#v,"private and padding orders disjoint");
  my(result=bulk*prod(i=1,#v,polcyclo(v[i])));
  require(polsym(result,K)==polsym(native,K),"exact native degree and moments");
  my(repeat=gcd(result,deriv(result)));
  require(poldegree(gcd(repeat,deriv(repeat)))==0,"no triple roots");
  print("Rounded a two-coordinate fractional vertex to a nonempty bulk, with separate correction and padding.");
};

fractional_example();
rounding_example();
for(K=1,15,for(j=1,20,padding_orders(K,6*K^2+2*j)));
print("Verified 300 disjoint exact-degree padding blocks.");
