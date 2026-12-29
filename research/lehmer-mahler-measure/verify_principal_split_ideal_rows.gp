\\ Exact finite checks for CU1--CU7. Run gp -fq on this file.

cu_check(condition, explanation) = if(!condition, error(explanation));

cu_green(r, parity, i, j) = (r^abs(i-j)-r^(i+j+1+parity))/(1-r);

cu_verify_green(q, parity) = {
  my(r=1/q^2, g, shifted, h, gram, tested=0);
  for(i=0,8,
    for(j=0,8,
      g=cu_green(r,parity,i,j);
      shifted=cu_green(r,parity,i+1,j);
      if(i, shifted+=cu_green(r,parity,i-1,j), shifted+=(parity-1)*g);
      cu_check(((1+r^2)*g-r*shifted)/(1+r)==(i==j), "Green recurrence");
      gram=g;
      if(i, gram-=r*cu_green(r,parity,i-1,j));
      if(j, gram-=r*cu_green(r,parity,i,j-1));
      if(i && j, gram+=r^2*cu_green(r,parity,i-1,j-1));
      h=if(i || parity,1+r,1);
      cu_check(gram==if(i==j,h,0), "orthogonal primitive rows");
      tested++
    )
  );
  tested
};

cu_verify_field() = {
  my(t=x^4-3*x^3-x^2+7*x-3, p=simplify(x^4*subst(t,x,x+1/x)));
  my(f=nfinit(t), e=nfinit(p), roots=[2-x,x^2-2*x+2], norms=[7,53]);
  my(z, ideal, decomp, plus, minus, sign, dyadic=idealprimedec(f,2));
  cu_check(polisirreducible(t) && polisirreducible(p), "field degrees");
  cu_check(polsturm(t,[-2,2])==3 && polsturm(t,[2,5/2])==1, "Salem trace signs");
  cu_check(f.disc==1957 && e.disc==-72767131 && e.sign==[2,3], "absolute fields");
  cu_check(subst(t,x,-2)==19 && subst(t,x,2)==-1 && abs(e.disc/f.disc^2)==19,
           "relative discriminant/Ramification");
  cu_check(#dyadic==1 && dyadic[1].e==1 && dyadic[1].f==4,"dyadic factor");
  for(i=1,2,
    z=Mod(roots[i],p); ideal=idealhnf(e,z);
    cu_check(polresultant(p,roots[i])==norms[i] && idealnorm(e,ideal)==norms[i],
             "principal primitive ideal with prime norm");
    cu_check(idealhnf(e,subst(roots[i],x,1/Mod(x,p)))!=ideal, "distinct conjugate orientation");
    decomp=idealprimedec(e,norms[i]);
    cu_check(vecsum(apply(v->v.e*v.f,decomp))==8,"prime decomposition degree");
    sign=kronecker(-1,norms[i]);
    plus=1+sign;
    cu_check(plus==2*(i==2) && norms[i]<4^4,"pure Fourier window and character");
    print("Norm ",norms[i],": signed multiplicity ",plus,", squared split weight ",
          plus^2/(norms[i]^2+1))
  );
};

cu_main() = {
  my(tested=0,primes=[5,7,13,53]);
  for(i=1,#primes,for(parity=0,1,tested+=cu_verify_green(primes[i],parity)));
  print("Verified ",tested," Green entries and the same number of primitive row pairings.");
  cu_verify_field()
};

iferr(cu_main(), err, print("FAIL: ",err); quit(1));
quit(0);
