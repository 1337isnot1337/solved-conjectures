\\ Exact residue checks in quartic fields, using maximal orders at all primes.
require(test, message) = if(!test,error(message));
residue_count(primes,j) = sum(i=1,#primes,if(j%primes[i].f==0,primes[i].f,0));

\\ E_a = Q(sqrt(a sqrt(D))) contains the indicated real quadratic F.
{
  my(ell=[17,89,257], D=vecprod(ell), factors=[1,89,257,89*257]);
  for(i=1,3,for(k=1,3,if(i!=k,require(kronecker(ell[i],ell[k])==1,"residue condition"))));
  my(F=nfinit(x^2-D), fields=vector(4,i,nfinit(x^4-factors[i]^2*D)), checks=0, local=0);
  for(i=1,4,require(fields[i].sign==[2,1],"quartic Salem signature"));
  for(i=1,4,for(k=1,i-1,require(nfisisom(fields[i],fields[k])==0,"quartics should be distinct")));
  forprime(p=2,263,
    my(pf=idealprimedec(F,p), pe=vector(4,i,idealprimedec(fields[i],p)));
    for(j=1,8,
      my(rf=residue_count(pf,j), rbase=residue_count(pe[1],j)-rf);
      for(i=1,4,
        my(ri=residue_count(pe[i],j)-rf, a=factors[i]);
        require(ri^2==rbase^2,"positive spectrum");
        if(p==2 || p==11 || p==89 || p==257,
          require(ri==rbase,"marked or locally trivial twist");local++,
          require(ri==kronecker(a,p)^j*rbase,"signed twist at unramified character")
        );
        checks++
      )
    )
  );
  print("Four pairwise nonisomorphic quartics: ",checks," exact positive Frobenius comparisons, ",local," signed local comparisons.")
}

\\ Certify two explicit primitive logarithmic periods in a pair identical at all positive spectra.
{
  my(polys=[x^4-34,x^4-136]);
  my(units=[-116*x^3+280*x^2-676*x+1633,82*x^3+280*x^2+956*x+3265]);
  my(salem=[x^4-6532*x^3+4358*x^2-6532*x+1,x^4-13060*x^3-8698*x^2-13060*x+1]);
  for(i=1,2,
    my(P=polys[i],B=bnfinit(P,1),u=Mod(units[i],P),low=[6531,13060][i]);
    require(bnfcertify(B)==1,"quartic class and unit certification");
    my(v=bnfisunit(B,u));
    require(#v==3 && gcd(v[1],v[2])==1,"unit not primitive in free unit lattice");
    require(u*Mod(subst(units[i],x,-x),P)==1,"relative norm");
    require(charpoly(u)==salem[i] && polisirreducible(salem[i]),"primitive Salem polynomial");
    require(subst(salem[i],x,low)<0 && subst(salem[i],x,low+1)>0,"expanding-root interval")
  );
  print("Two primitive norm-one generators and their Salem polynomials certified.")
}

\\ A rational prime splitting completely in the baseline causes exactly the exceptional local scalar.
{
  my(D=17, F=nfinit(x^2-D), E=nfinit(x^4-D), ell=0);
  forprime(p=3,3000,if(p%8==1 && #idealprimedec(E,p)==4,ell=p;break));
  require(ell>0,"missing split test prime");
  my(twist=nfinit(x^4-ell^2*D),checks=0);
  forprime(p=2,max(ell,97),
    my(pf=idealprimedec(F,p), pa=idealprimedec(E,p), pb=idealprimedec(twist,p));
    for(j=1,8,
      my(rf=residue_count(pf,j),ra=residue_count(pa,j)-rf,rb=residue_count(pb,j)-rf);
      if(p==ell,require(ra==2 && rb==0,"exceptional prime"),require(rb==kronecker(ell,p)^j*ra,"regular prime"));
      checks++
    )
  );
  print(checks," one-exception twist comparisons passed, including all checked powers of ",ell,".")
}
