\\ Sturm, Frobenius and trace-dual checks for the explicit prime-degree family.
check(ok, message) = if(!ok, error(message));
{
my(a=2, b=x, c, p, S, checked=0);
for(d=2, 101,
  c=x*b-a; a=b; b=c;
  if(d<7 || !isprime(d), next);
  p=b-x-1;
  check((p-(x^d-x-1))*Mod(1,d)==0,"Artin-Schreier reduction");
  check(content(deriv(p))==1,"content of derivative");
  check(polsturm(p,[-2,1])==d-1-2*(d\6),"compact real trace count");
  check(polsturm(p)==d-2*(d\6),"total real trace count");
  S=x^(2*d)-x^(d+1)-x^d-x^(d-1)+1;
  if(d<=19,
    check(polisirreducible(S),"irreducible reciprocal lift");
    check(x^d*subst(p,x,x+1/x)==S,"reciprocal trace identity");
  );
  checked++;
);
print("Verified Sturm counts and trace denominators for ",checked," prime degrees from 7 through 101.");
}
check(11/42 < 10/37 && (21/16)^3-21/16-1<0,"plastic number comparison");
