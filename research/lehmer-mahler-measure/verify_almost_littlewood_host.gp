\\ Run with gp -fq verify_almost_littlewood_host.gp
\\ Exact checks for the block construction and two fixed specializations.
check(condition, message) = if (!condition, error(message));
height_of(f) = vecmax(abs(Vec(f)));
width_of(f) = poldegree(f)-valuation(f, x);
number_of_signs(f, len) = sum(i=0, len-1, abs(polcoef(f, i))==1);

\\ Strip cyclotomic factors but preserve all other multiplicities.
noncyclotomic_part(f) = {
  my(parts=factor(f));
  prod(i=1, matsize(parts)[1],
    if(poliscyclo(parts[i,1]), 1, parts[i,1]^parts[i,2])
  );
}

verify_host(label, h, v, word, n, expected_signs, copies, symmetric=0) = {
  v=v/x^valuation(v,x);
  my(u=h, j=1-x^n+x^(2*n), block=word*j, span=3*n);
  my(mark=polcyclo(6*n), right=v*j*subst(j,x,x^5));
  my(c=2, a=if(symmetric,c+poldegree(right)+1,poldegree(u)+1));
  my(left_cleared=(1-x^span)*u+x^a*block);
  my(right_cleared=(1-x^span)*x^c*right-block);
  my(g=gcd(left_cleared,right_cleared), left_primitive=left_cleared/g);
  my(shift=valuation(right_cleared/g,x), right_primitive=right_cleared/g/x^shift);

  check(polisirreducible(h) && !poliscyclo(h) && polrecip(h)==h, "reciprocal input");
  check(height_of(u)==1 && height_of(v)<=2 && gcd(u,v)==h, "initial pair");
  check(n>max(poldegree(u),poldegree(v)) && poldegree(word)==n-1, "seed lengths");
  check(word%h==0 && height_of(word)==1, "signed seed multiple");
  check(number_of_signs(word,n)==expected_signs, "nonzero digits in the seed");
  check(poldegree(block)==span-1 && height_of(block)==1, "three signed blocks");
  check(poldegree(right)==poldegree(v)+12*n && height_of(right)==height_of(v), "nine end blocks");

  check(valuation(1-x^span,mark)==0 && (1-x^span)%mark==2, "marker has nonzero denominator");
  check(valuation(word,mark)==0 && valuation(u,mark)==0, "marker avoids both seeds");
  check(valuation(j,mark)==1 && valuation(subst(j,x,x^5),mark)==1, "simple marker roots");
  check(valuation(block,mark)==1 && valuation(right,mark)==2, "marker multiplicities");
  check(valuation(left_cleared,mark)==0 && valuation(right_cleared,mark)==1, "simple marked pole");
  check(noncyclotomic_part(g)==h && valuation(g,h)==1, "single marked gcd factor");
  check(gcd(left_primitive,right_primitive)==1 && polcoef(left_primitive*right_primitive,0)!=0, "coprime end polynomials");
  if(symmetric,
    check(polrecip(word)==word && polrecip(block)==block, "palindromic repeated block");
    check(width_of(right_cleared)==width_of(left_cleared), "symmetric example has equal cleared widths");
    check(poldegree(right_primitive)==poldegree(left_primitive), "equal primitive degrees");
    check(poldegree(u)<poldegree(right) && polcoef(right,0)!=0, "asymmetric cap degrees"),
    check(width_of(right_cleared)>width_of(left_cleared), "unequal exponent widths");
    check(poldegree(right_primitive)>poldegree(left_primitive), "unequal primitive degrees")
  );
  check(left_primitive!=polrecip(right_primitive) && left_primitive!=-polrecip(right_primitive), "primitive gap polynomials distinct up to sign");
  check(valuation(-left_primitive/subst(polrecip(right_primitive),x,1/x),mark)==-1, "simple pole of the Capelli rational function");

  for(k=1,#copies,
    my(t=copies[k], middle=sum(i=0,t-1,x^(i*span))*block);
    my(host=u+x^a*middle+x^(a+t*span+c)*right);
    my(edge=x^(a+t*span+shift), complement=noncyclotomic_part(host)/h);
    if(symmetric,
      my(cap_difference=u-polrecip(right), deg=poldegree(host));
      check(deg==2*a+t*span-1, "middle blocks centered in the host");
      check(polrecip(middle)==middle, "palindromic middle at full length");
      check(poldegree(cap_difference)==poldegree(right), "nonzero asymmetric cap difference");
      check(host-polrecip(host)==cap_difference-x^deg*subst(cap_difference,x,1/x), "full reversal difference supported on the caps")
    );
    check((1-x^span)*host==left_cleared+x^(a+t*span)*right_cleared, "geometric sum identity");
    check((1-x^span)*host==g*(left_primitive+edge*right_primitive), "normalized clearing identity");
    check(pollead(host)==1 && abs(polcoef(host,0))==1, "monic unit host");
    check(height_of(host)==height_of(v), "host height");
    for(i=0,t*span-1,
      check(polcoef(host,a+i)==polcoef(block,i%span), "identical middle copies")
    );
    check(number_of_signs(middle,t*span)==3*t*expected_signs, "exact fraction of signs in middle");
    check(sum(i=0,poldegree(host),abs(polcoef(host,i))==2)==9*sum(i=0,poldegree(v),abs(polcoef(v,i))==2), "fixed number of height-two digits");
    check(valuation(host,h)==1 && denominator(complement)==1, "isolated input is simple");
    check(polisirreducible(complement) && !poliscyclo(complement), "unique simple noncyclotomic complement");
    check(polrecip(complement)!=complement && polrecip(complement)!=-complement, "nonreciprocal complement");
    print(label, ", copies=",t,", degree=",poldegree(host),", complement degree=",poldegree(complement),", middle signs=",3*t*expected_signs,"/",t*span);
  );
}

{
  \\ This quartic illustrates the construction after its seeds are supplied,
  \\ outside the small-measure hypothesis guaranteeing such seeds in general.
  \\ A Littlewood multiple gives a completely signed middle. The height-two
  \\ right seed exercises the separate uniform bound on exceptional digits.
  my(h=x^4-x^3-x^2-x+1);
  verify_host("Littlewood quartic",h,(1+x)*h,(1+x^5)*h,10,10,[3,6,9]);

  \\ The signed dyadic word deliberately retains four holes out of 16.
  \\ Its middle and both ends have height one.
  my(lehmer=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1);
  verify_host("Lehmer",lehmer,lehmer,lehmer*(1-x-x^4+x^5),16,12,[3,6,9]);

  \\ Reflect a nonsymmetric full word and use an initially shifted right seed.
  \\ The new length 20 is a multiple of the original Littlewood length 5.
  my(raw=h*(1-x^5), reflected=raw+x^10*polrecip(raw));
  check(poldegree(raw)==9 && polrecip(raw)!=raw, "genuinely nonsymmetric starting word");
  check(poldegree(reflected)==19 && polrecip(reflected)==reflected, "reflection creates a palindrome");
  verify_host("Symmetric Littlewood quartic",h,x^3*(1+x)*h,reflected,20,20,[3,6],1);
  verify_host("Symmetric Lehmer",lehmer,lehmer,lehmer*(1-x-x^4+x^5),16,12,[4],1);
}

\\ The sign strings are given constant coefficient first.
signed_polynomial(s) = {
  my(chars=Vecsmall(s));
  for(i=1,#chars,check(chars[i]==43 || chars[i]==45, "expected a sign character"));
  Polrev(vector(#chars,i,if(chars[i]==43,1,-1)));
}

{
  my(h=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1, n=31, span=3*n);
  my(u=signed_polynomial("++++-----------+-----------++++"));
  my(v=signed_polynomial("++++----------------+++-----+++"));
  check(poldegree(u)==n-1 && poldegree(v)==n-1 && pollead(u)==1 && pollead(v)==1, "monic length-31 words");
  check(polrecip(u)==u && gcd(u,v)==h, "palindromic first seed and exact Lehmer gcd");

  \\ Modulo two every Littlewood word is a geometric sum. Its length
  \\ must be a multiple of the order of any root of either quintic.
  my(h2=Mod(1,2)*h, factors=factor(h2));
  check(matsize(factors)[1]==2, "two factors modulo two");
  for(i=1,2,
    my(q=factors[i,1], z=Mod(x,q));
    check(factors[i,2]==1 && poldegree(q)==5 && polisirreducible(q), "simple irreducible binary quintic");
    check(z^31==1 && z!=1 && isprime(31), "binary root has exact multiplicative order 31");
  );
  check(sum(i=0,n-1,x^i)%h2==0, "binary geometric seed divisible at length 31");

  my(y=x^n, mark=polcyclo(6*n), d=u*(1-y+y^2), cap=v*(1+y+y^2));
  my(a=d, b=(1-x^span)*cap-d, g=gcd(a,b));
  my(a0=a/g, b0=b/g/x^valuation(b/g,x));
  check(polrecip(d)==d && poldegree(d)==span-1 && poldegree(cap)==span-1, "length-93 caps");
  check(number_of_signs(d,span)==span && number_of_signs(cap,span)==span, "all cap coefficients are signs");
  check(noncyclotomic_part(g)==h && valuation(g,h)==1, "one simple noncyclotomic gcd factor");
  check(valuation(a,mark)==1 && valuation(b,mark)==0, "simple zero on the left at a primitive 186th root");
  check(a0!=polrecip(b0) && a0!=-polrecip(b0), "primitive gap polynomials distinct up to sign");
  check(valuation(-a0/subst(polrecip(b0),x,1/x),mark)==1, "simple zero of the gap rational function");

  my(repeats=[3,6]);
  for(k=1,#repeats,
    my(t=repeats[k], endpos=(t+1)*span, middle=d*sum(i=0,t-1,x^(i*span)));
    my(host=d+x^span*middle+x^endpos*cap, deg=poldegree(host), capdiff=d-polrecip(cap));
    my(remainder=noncyclotomic_part(host)/h);
    check(deg==(t+2)*span-1 && pollead(host)==1 && number_of_signs(host,deg+1)==deg+1, "all coefficients of the monic host are signs");
    check(polrecip(middle)==middle && deg==2*span+poldegree(middle), "centered palindromic middle");
    check((1-x^span)*host==a+x^endpos*b, "Littlewood clearing identity");
    check(capdiff!=0 && host-polrecip(host)==capdiff-x^deg*subst(capdiff,x,1/x), "Littlewood cap reversal difference");
    check(valuation(host,h)==1 && denominator(remainder)==1, "simple Lehmer factor");
    check(polisirreducible(remainder) && !poliscyclo(remainder) && polrecip(remainder)!=remainder && polrecip(remainder)!=-remainder, "unique simple nonreciprocal complement");
    print("Exact Littlewood Lehmer, middle copies=",t,", length=",deg+1,", complement degree=",poldegree(remainder));
  );
}
