\\ Compare integer evaluations, Smith invariants and periodic second-order words.
real_prime_polynomial(ell) = {
  my(previous = 2, current = x, result = 1);
  for(j = 1, (ell-1)/2,
    result += current;
    [previous,current] = [current, x*current-previous]
  );
  result
};

check_words(trace, ell, modulus, a, sign) = {
  my(words = vector(ell+2), h = x^poldegree(trace)*subst(trace,x,x+1/x));
  words[1] = if(sign==1,2,0) % modulus;
  words[2] = if(sign==1,a,1) % modulus;
  for(j=3,ell+2,words[j]=(a*words[j-1]-words[j-2])%modulus);
  if(words[ell+1]!=words[1] || words[ell+2]!=words[2], error("period"));
  if(sum(j=1,ell,words[j])%modulus,error("zero sum"));
  for(j=0,ell-1,
    if((words[1+j]-sign*words[1+(-j)%ell])%modulus,error("reflection"));
    if(sum(i=0,poldegree(h),polcoef(h,i)*words[1+(j+i)%ell])%modulus,error("filter"))
  );
};

check_trace(trace,ell) = {
  my(psi=real_prime_polynomial(ell), n=abs(polresultant(trace,psi)), deg=poldegree(trace));
  if(gcd(n,2*ell*poldisc(trace))!=1,return([0,0,0,0,0]));
  my(t=Mod(x,trace), w=subst(psi,x,t));
  my(smith=matsnf(matrix(deg,deg,i,j,polcoef(lift(w*t^(j-1)),i-1))));
  if(vecprod(smith)!=n,error("resultant"));
  my(primes=factor(n), b=1, witness=Mod(0,1), mean=1, moment=1);
  my(nonlin=0, powers=0, overlaps=0, direct=0);
  for(row=1,matsize(primes)[1],
    my(p=primes[row,1], v=primes[row,2], u=valuation(smith[1],p));
    my(roots=polrootsmod(trace,p), best=0, arg=0, counts=vector(v));
    for(i=1,#roots,
      my(r=lift(roots[i]), derivative=subst(deriv(trace),x,roots[i]));
      for(j=1,v,
        if(subst(psi,x,r)%p^j,break);
        counts[j]++;
        if(j>best,best=j;arg=r);
        r -= p^j*lift(Mod(subst(trace,x,r)/p^j,p)/derivative);
        r %= p^(j+1)
      )
    );
    if((p%ell)!=1 && (p%ell)!=ell-1,
      if(best || 2*u>v,error("nonlinear Frobenius tie"));
      nonlin++,
      if(best!=u,error("scalar precision"))
    );
    if(best,
      witness=chinese(witness,Mod(arg,p^best));
      b*=p^best;
      mean*=1+sum(j=1,best,eulerphi(p^j)*counts[j]/p^j);
      moment*=1+sum(j=1,best,(p^(2*j)-p^(2*j-2))*counts[j]/p^j)
    );
    if(best>1,powers++);
    if(v>u,overlaps++)
  );
  if(n%b || gcd(subst(trace,x,lift(witness)),subst(psi,x,lift(witness)))!=b,error("CRT maximum"));
  if(b>1,
    check_words(trace,ell,b,lift(witness),1);
    check_words(trace,ell,b,lift(witness),-1)
  );
  if(n<=5000,
    my(values=vector(n,j,gcd(subst(trace,x,j),subst(psi,x,j))));
    if(vecmax(values)!=b || vecsum(values)/n!=mean || vecsum(vector(n,j,values[j]^2))/n!=moment,error("direct moments"));
    direct++
  );
  if(moment<b || moment>b*mean,error("second moment bounds"));
  [1,nonlin,powers,overlaps,direct]
};

{
  my(total=vector(5), lehmer=x^5+x^4-5*x^3-5*x^2+4*x+3);
  my(traces=[x-3,x^2-x-3,x^3-x+1,lehmer,subst(lehmer,x,x^2-2)]);
  for(i=1,#traces,forprime(ell=3,67,total+=check_trace(traces[i],ell)));
  my(psi=real_prime_polynomial(7));
  for(i=1,3,total+=check_trace(psi+[5,13,29^2][i],7));
  if(vecmin(total)<1,error("missing coverage ",total));
  print("Exact trace moduli verified on ",total[1]," inputs, with ",total[2]," nonlinear prime parts, ",total[3]," lifted powers, ",total[4]," overlaps and ",total[5]," exhaustive moment comparisons.")
}

check_finite_bound(trace,ell) = {
  my(psi=real_prime_polynomial(ell), n=abs(polresultant(trace,psi)));
  if(!n || n>12000,return([0,0,0]));
  my(g=vector(n,i,gcd(subst(trace,x,i),subst(psi,x,i))), b=vecmax(g));
  my(r= sum(i=1,b,g[i]==b), second=vecsum(vector(n,i,g[i]^2))/n);
  my(top=b*r, overlap=0, ratio=1, charge=1, factors=factor(b));
  for(j=1,matsize(factors)[1],
    my(p=factors[j,1],u=factors[j,2]);
    my(r1=sum(i=1,p,(g[i]%p)==0));
    if(p==ell && (u!=1 || r1!=1),error("ramified precision"));
    if(p!=ell && p%ell!=1 && p%ell!=ell-1,error("prime progression"));
    overlap+=r1/p;
    ratio*=1+r1/(p-1);
    charge*=p^r1
  );
  if(n%charge || second<top || second>top*ratio,error("finite second moment mass"));
  if(sum(i=1,n,g[i]>1)/n>overlap,error("unweighted exceptional mass"));
  [1,(b%ell)==0,gcd(b,poldisc(trace))!=1]
};

{
  my(total=vector(3), traces=[x-2-5,x^2+5*x-4,(x-2)^2+7,x^2+13, x^2-2*x+14]);
  forprime(ell=5,31,
    for(i=1,#traces,total+=check_finite_bound(traces[i],ell));
    if(ell<=7,
      my(psi=real_prime_polynomial(ell));
      for(j=0,7,total+=check_finite_bound(psi+(x-j)^2,ell))
    )
  );
  if(vecmin(total)<1,error("missing finite-bound fixture ",total));
  print("Uniform second moment bound passed on ",total[1]," exhaustive inputs, including ",total[2]," ramified and ",total[3]," trace-discriminant cases.")
}

check_signed_filters(ell,a,trace,u,v,padding) = {
  my(psi=real_prime_polynomial(ell), phi=subst(psi,x,a), scalar=gcd(subst(trace,x,a),phi));
  my(z=Mod(x,x^2-a*x+1), left=lift(subst(u,x,z)), right=lift(subst(v,x,z)));
  my(direct=gcd([phi,polcoef(left,0),polcoef(left,1),polcoef(right,0),polcoef(right,1)]));
  my(expected=scalar*if(padding>=2 && (a-2)%ell==0,ell,1));
  if(direct!=expected,error("signed trace reduction ",[ell,a,padding,direct,expected]))
};

{
  my(trace=x^2-x-3,h=x^4-x^3-x^2-x+1);
  my(u=h*(1-x^4),v=h*(1+x^8),tests=0);
  for(padding=0,3,
    if(max(vecmax(abs(Vec(u))),vecmax(abs(Vec(v))))!=1,error("filter height"));
    forprime(ell=17,31,for(a=-ell,ell+3,check_signed_filters(ell,a,trace,u,v,padding);tests++));
    u*=1-x^(16*2^padding);
    v*=1-x^(16*2^padding)
  );
  print("Direct signed filters passed ",tests," scalar trace and ramified correction comparisons.")
}

check_sampling(trace,filter,lower) = {
  my(d=poldegree(filter), energy=sum(i=0,d,polcoef(filter,i)^2));
  my(samples=0, used=0, excluded=0);
  forprime(ell=lower,2*lower,
    my(folded=vector(ell), psi=real_prime_polynomial(ell));
    for(j=0,d,folded[j%ell+1]+=polcoef(filter,j));
    my(square_sum=ell*vecsum(vector(ell,i,folded[i]^2))-vecsum(folded)^2);
    samples+=square_sum;
    my(resultant=abs(polresultant(filter,polcyclo(ell))));
    if(!resultant,excluded++;next);
    my(n=abs(polresultant(trace,psi)));
    if(resultant%n^2 || resultant^2*(ell-1)^(ell-1)>square_sum^(ell-1),error("signed sampling"));
    used++
  );
  if(samples>(4*lower^2+13*d)*energy || excluded*(lower-1)>d,error("prime sampling budget"));
  [used,excluded]
};

{
  my(trace=x^2-x-3,h=x^4-x^3-x^2-x+1,total=[0,0]);
  for(i=1,3,
    my(filter=h*(1-x^([7,17,31][i]*5)));
    if(vecmax(abs(Vec(filter)))!=1,error("sampling height"));
    for(j=1,3,total+=check_sampling(trace,filter,[5,13,29][j]))
  );
  if(vecmin(total)<1,error("sampling coverage"));
  print("Prime sampling and resultant bounds passed on ",total[1]," contributing and ",total[2]," excluded lengths.")
}

check_dyadic_tower(trace,max_k) = {
  my(deg=poldegree(trace), budget=abs(polresultant(trace,subst(trace,x,-x))));
  if(!budget,error("remove the quadratic substitution first"));
  my(psi=x, odd_loss=1, totals=vector(4));
  for(k=3,max_k,
    my(length=2^k, full, primes, loss=1, b=1, witness=Mod(0,1));
    psi=psi^2-2;
    full=abs(polresultant(trace,psi));
    primes=factor(full);
    for(row=1,matsize(primes)[1],
      my(p=primes[row,1], v=primes[row,2], power=p^v);
      if(p==2 || (p%length!=1 && p%length!=length-1),
        loss*=power;
        if(p!=2,odd_loss*=power;totals[2]++);
        next
      );
      my(roots=polrootsmod(psi,p), best=0, arg=0, sum_v=0, positive=0);
      if(#roots!=length/4,error("primitive split traces"));
      for(i=1,#roots,
        my(r=lift(roots[i]), derivative=subst(deriv(psi),x,roots[i]), precision=1);
        for(j=1,v-1,
          precision*=p;
          r+=precision*lift(-Mod(subst(psi,x,r)/precision,p)/derivative)
        );
        my(depth=valuation(gcd(power,subst(trace,x,r)),p));
        if(depth>0,positive++);
        sum_v+=depth;
        if(depth>best,best=depth;arg=r)
      );
      if(sum_v!=v || positive>deg,error("split norm multiplicity"));
      if(positive>1,totals[3]++);
      witness=chinese(witness,Mod(arg,p^best));
      b*=p^best
    );
    if(budget%loss || budget%odd_loss || b^deg%(full/loss),error("dyadic loss budget"));
    my(a=lift(witness), record=gcd(subst(psi,x,a),subst(trace,x,a)));
    if(record/2^valuation(record,2)!=b,error("dyadic scalar maximum"));
    if(b>1,
      check_words(trace,length,b,a,1);
      check_words(trace,length,b,a,-1);
      totals[4]++
    );
    totals[1]++
  );
  totals
};

{
  my(lehmer=x^5+x^4-5*x^3-5*x^2+4*x+3, total=vector(4));
  my(traces=[lehmer,x-3,x^2-x-3,x^2+9*x-2,x^2+7*x-2,x^3-x+1]);
  for(i=1,#traces,total+=check_dyadic_tower(traces[i],6));
  if(vecmin(total)<1,error("dyadic coverage ",total));
  print("Dyadic loss and exact scalar recurrences verified on ",total[1]," levels, with ",total[2]," odd nonsplit factors, ",total[3]," split overlaps and ",total[4]," nontrivial scalar moduli.");
}

{
  my(f=x^3-x-1, reciprocal=1-x^2-x^3, tested=0);
  for(j=1,2,
    my(period=16^j, aug=(x^period-1)/(x-1));
    my(h=(x^(period+2)*f-reciprocal)/(x-1));
    if(h!=polcyclo(5)+x^2*f*aug || !polisirreducible(h),error("dyadic Coxeter input"));
    my(quartic=x^4-x^3-x^2-x+1, next_filter=x^period+1);
    if(((x-1)*h+(x+1)*quartic)%next_filter,error("first active dyadic section"));
    if(abs(polresultant(h,next_filter))!=abs(polresultant(quartic,next_filter)),error("quartic norm"));
    for(k=1,4*j,
      my(ann=(x^(2^k)-1)/(x-1));
      if(polresultant(ann,h)!=1 || (h-polcyclo(5))%ann,error("initial dyadic vanishing"));
      tested++
    )
  );
  print("Integral inverses at all ",tested," initial dyadic lengths for the degree-20 and degree-260 Salem inputs.");
}
