\\ Local pair-norms distinguish Frobenius images before multiplying the resultant.
require(test, message) = if(!test, error(message));

\\ C2 extension, including tame ramification at five and wild at two.
{
  my(checks=0);
  for(i=1,2,
    my(t=[3,6][i], fielddisc=[5,8][i], f=x^2-t*x+1, z=Mod(x,f));
    forprime(p=2,23,for(j=1,3,
      my(q=p^j, symbol=kronecker(fielddisc,p), same=(1+symbol^j)/2);
      my(fixed=abs(norm(z^q-z)), swapped=abs(norm(z^q-1/z)));
      require(valuation(fixed,p)>=2*same, "quadratic diagonal contribution");
      require(valuation(swapped,p)>=2*(1-same), "quadratic off-diagonal contribution");
      checks+=2
    ))
  );
  print(checks," quadratic Frobenius pair-norm checks passed.")
}

\\ S3 has two ordered-pair orbits. A diagonal pair occurs twice per group,
\\ while every ordered distinct pair occurs once. Each field is monogenic
\\ at all primes where the squarefree factorization is used below.
{
  my(checks=0, energies=0);
  for(example=1,2,
    my(f=[x^3-x-1,x^3-3*x^2+6*x-1][example], z=Mod(x,f));
    require(polisirreducible(f) && !issquare(poldisc(f)), "wrong splitting group");
    forprime(p=2,23,
      my(ram=poldisc(f)%p==0, mode);
      if(ram,
        \\ At 3 the shifted second polynomial is Eisenstein. The other
        \\ ramified discriminant exponents are one (a single transposition).
        mode=if(p==3,4,3),
        my(degs=apply(poldegree,vector(matsize(factormod(f,p))[1],i,factormod(f,p)[i,1])));
        mode=if(#degs==3,0,if(#degs==2,1,2))
      );
      my(atom=[1,2/3,2/3,1/2,1/3][mode+1], moments=vector(4));
      for(j=1,4,
        my(q=p^j, same);
        if(mode==0,same=1);
        if(mode==1,same=if(j%2,1/3,1));
        if(mode==2,same=if(j%3,0,1));
        if(mode==3,same=2/3);
        if(mode==4,same=1/3);
        my(other=(1-same)/2);
        moments[j]=same^2+2*other^2;
        require(moments[j]==(1+2*((3*same-1)/2)^2)/3, "normalized character trace");
        if(j<=2,
          my(b=z^q, fixed=norm(b-z)^2);
          my(off=norm(b^2+b*z+z^2+polcoef(f,2)*(b+z)+polcoef(f,1)));
          require(valuation(fixed,p)>=6*same, "S3 diagonal pair norm");
          require(valuation(off,p)>=6*other, "S3 off-diagonal pair norm");
          require(abs(norm(subst(f,x,b)))==abs(norm(b-z)*off), "orbit factors of full resultant");
          checks+=2
        );
        my(F=(1+2*sum(k=1,j,(1-k/(j+1))*moments[k]))/(j+1));
        require(atom<=F, "Fejer sum below spectral atoms");
        energies++
      )
    )
  );
  print(checks," S3 pair-norm checks and ",energies," finite spectral atom bounds passed.")
}

\\ For an inverse-paired quartic there are two different off-diagonal charges.
\\ Conductor-discriminant gives their rational exponents without logarithms.
{
  my(checks=0,wild=0,strict=0);
  for(t=-5,5,for(c=-7,3,
    my(q=x^2+t*x+c, f=x^2*subst(q,x,x+1/x));
    if(!polisirreducible(f) || polgalois(f)[1]!=8,next);
    my(z=Mod(x,f),discE=abs(nfdisc(f)),discF=abs(nfdisc(q)));
    my(rel=discE/discF^2, opp=abs(norm(z-1/z)), cross=poldisc(q)^2);
    require(denominator(rel)==1 && opp%rel==0, "relative quadratic conductor");
    require(cross%discF^2==0, "distinct trace pair conductor");
    forprime(p=2,19,
      my(dv=valuation(discE,p), fv=valuation(discF,p));
      my(row=[dv,2*fv-dv,-fv,-fv]/4);
      require(vecsum(row)==0, "row sum of local conductor");
      require(4*(-row[2])<=valuation(opp,p), "inverse-pair local charge");
      require(8*(-row[3])<=valuation(cross,p), "other-pair local charge")
    );
    if(valuation(discE,2)>3,wild++);
    if(opp>rel || cross>discF^2,strict++);
    checks++
  ));
  require(wild>0 && strict>0, "missing wild or nonmaximal quartic controls");
  print(checks," dihedral conductor rows passed, including ",wild," wild dyadic discriminants and ",strict," strict pair bounds.")
}
