\\ Exact local rank cutoffs, residue degrees and a reduced example attaining equality.
check(ok,description) = if(!ok,error(description));

primitive_trace(n) = {
  my(p=polcyclo(n),e=poldegree(p)/2,a=2,b=x,c=polcoef(p,poldegree(p)/2));
  for(j=1,e,c+=polcoef(p,e+j)*b;[a,b]=[b,x*b-a]);
  c
};

{
  my(checked=0,sharp=0);
  for(f=1,7,for(t=1,4,for(mask=0,4^t-1,
    my(w=vecsort(vector(t,i,(mask\4^(i-1))%4)), D=f*vecsum(w));
    my(E=binomial(f,2)*vecsum(w)+f^2*sum(i=1,t,sum(j=i+1,t,min(w[i],w[j]))));
    check(D^2<=vecmax(w)*(D+2*E),"weighted scalar maximum inequality");
    for(R=1,f*t+1,
      my(omitted=max(0,t-(R\f)),loss=f*sum(i=1,omitted,w[i]));
      check(R*loss<=2*E,"discarded orbit mass");
      if(loss>0 && R*loss==2*E,sharp++);
      checked++
    )
  )));
  print(checked," local rank cutoffs passed; ",sharp," nontrivial equalities.")
}

{
  my(count=0);
  forprime(ell=7,89,if(ell%4==3,
    my(least=factor((ell-1)/2)[1,1],pol=primitive_trace(ell));
    forprime(q=2,47,if(q!=ell,
      my(order=znorder(Mod(q,ell)),f=if(order%2,order,order/2));
      my(parts=factor(Mod(1,q)*pol));
      check(f==1 || f>=least,"least nontrivial trace degree");
      for(j=1,matsize(parts)[1],
        check(parts[j,2]==1 && poldegree(parts[j,1])==f,"trace orbit degree")
      );
      count++
    ))
  ));
  print(count," primitive trace factorizations passed.")
}

{
  my(pol=primitive_trace(7), Q=pol+5, H=x^3*subst(Q,x,x+1/x),q=5);
  check(H==x^6+x^5+x^4+6*x^3+x^2+x+1 && polisirreducible(H),"irreducible lift");
  my(ratios=factor(polresultant(subst(H,x,y),subst(H,x,x*y),y)));
  for(i=1,matsize(ratios)[1],
    check(!poliscyclo(ratios[i,1]) || ratios[i,1]==x-1,"no nonidentity torsion ratio")
  );
  check(polisirreducible(Mod(1,q)*pol) && Q-pol==q,"one cubic unramified orbit");
  my(t=Mod(x,pol),w=subst(Q,x,t),m=matrix(3,3,i,j,polcoef(lift(w*t^(j-1)),i-1)));
  check(matsnf(m)==[5,5,5] && matdet(m)==125,"quotient rank and index");
  check(2*binomial(3,2)/2==3 && abs(polresultant(H,polcyclo(7)))==125^2,"complete lost local norm");
  print("The reduced degree-six input has trace ring F125, attaining the rank-two loss bound.")
}
