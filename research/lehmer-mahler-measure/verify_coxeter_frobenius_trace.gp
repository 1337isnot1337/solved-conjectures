\\ Check the residue-field point bound through the maximal order, including ramified primes.
require(test, message) = if(!test, error(message));
seed = x^3-x-1;
revseed = 1-x^2-x^3;
require(abs(polresultant(seed,revseed))==1,"seed resultant");

\\ A binary exponentiation in the quotient avoids constructing x^(q+1).
root_count(poly,m) = poldegree(gcd(poly, lift(Mod(x,poly)^m)-1));
point_bound(m) = 4*sqrtnint(m,2) + 4*(!issquare(m));

{
  my(tests=0, multiple=0);
  forprime(p=2,37,
    my(f=seed*Mod(1,p), g=revseed*Mod(1,p));
    for(h=8,90,
      my(B=x^h*f-g, J=(h*f+x*deriv(f))*g-x*f*deriv(g));
      require(J==x*f*deriv(B)-(h*f+x*deriv(f))*B && J!=0,"Wronskian identity");
      my(excess=poldegree(gcd(B,deriv(B))));
      require(excess<=6,"unbounded excess root multiplicities");
      if(excess>0,multiple++);
      for(j=1,5,
        forstep(delta=-1,1,2,
          my(m=p^j+delta);
          require(root_count(B,m)<=point_bound(m),"too many roots of unity in section");
          tests++
        )
      )
    )
  );
  require(multiple>0,"missing repeated-root cases");
  print(tests," distinct-root bounds passed, with ",multiple," non-squarefree reductions.")
}

\\ Each irreducible reciprocal factor is converted to its trace polynomial.
tracepoly(H) = {
  my(n=poldegree(H)/2, prev=2, curr=x, result=polcoef(H,n));
  for(k=1,n,
    result+=polcoef(H,n+k)*curr;
    my(tmp=x*curr-prev);
    prev=curr; curr=tmp
  );
  result
};
residue_count(primes,j) = sum(i=1,#primes,if(j%primes[i].f==0,primes[i].f,0));
{
  my(checks=0,ramified=0, normchecks=0);
  for(h=8,23,
    my(full=x^h*seed-revseed,fac=factor(full), H=0);
    for(i=1,matsize(fac)[1],
      if(!poliscyclo(fac[i,1]),require(H==0,"multiple noncyclotomic factors"); H=fac[i,1])
    );
    require(H!=0,"missing Salem factor");
    my(Q=tracepoly(H), n=poldegree(Q), E=nfinit(H), F=nfinit(Q), z=Mod(x,H));
    require(x^n*subst(Q,x,x+1/x)==H,"trace polynomial lift");
    forprime(p=2,19,
      my(pe=idealprimedec(E,p),pf=idealprimedec(F,p), polys=factormod(Q,p), B=full*Mod(1,p));
      if(valuation(F.disc,p)>0,ramified++);
      for(j=1,4,
        my(q=p^j, r=residue_count(pf,j), rE=residue_count(pe,j));
        my(nroots=sum(i=1,matsize(polys)[1],
          if(j%poldegree(polys[i,1])==0,poldegree(polys[i,1])*polys[i,2],0)));
        require(rE<=2*r && r<=nroots,"maximal order residue degrees");
        require(nroots<=root_count(B,q-1)+root_count(B,q+1)+6,"trace-root transfer");
        if(q<=100,
          require(valuation(norm(z^(q-1)-1),p)>=rE,"ordinary Frobenius images");
          require(valuation(norm(z^(q+1)-1),p)>=2*r-rE,"inverse Frobenius images");
          normchecks+=2
        );
        checks++
      )
    )
  );
  require(ramified>0,"missing ramified trace fields");
  print(checks," maximal-order residue counts and ",normchecks," norm comparisons passed, including ",ramified," ramified prime-field pairs.")
}

\\ Average an actual transition on every ordered-pair orbit of a signed permutation group.
\\ The two blocks have five labels each, and each label has two inverse partners.
perm(L, flip) = vector(20,i, L[(i-1)%10+1]+10*((((i-1)\10)+flip[(i-1)%10+1])%2));
averaged_transition(gs,raw) = {
  my(ans=matrix(20,20), seen=matrix(20,20));
  for(a=1,20,for(b=1,20,
    if(seen[a,b],next);
    my(queue=List([[a,b]]), weight=0, pos=1);
    seen[a,b]=1;
    while(pos<=#queue,
      my(pair=queue[pos], v=pair[1], w=pair[2]);
      weight+=raw[v,w]; pos++;
      for(i=1,#gs,
        my(vv=gs[i][v], ww=gs[i][w]);
        if(!seen[vv,ww],seen[vv,ww]=1;listput(queue,[vv,ww]))
      )
    );
    for(i=1,#queue,my(z=queue[i]);ans[z[1],z[2]]=weight/#queue)
  ));
  ans
};
check_spectra(independent) = {
  my(labels=vector(10,i,i), none=vector(10), a=labels, b=labels);
  a[1]=2; a[2]=1; for(i=1,5,b[i]=i%5+1);
  my(swapblocks=perm(vector(10,i,(i+4)%10+1),none));
  my(reversal=perm(labels,vector(10,i,if(independent,i<=2,i<=5))));
  my(gens=[perm(a,none),perm(b,none),swapblocks,reversal]);
  my(even=matrix(20,10,i,j,(i-1)%10+1==j));
  my(odd=matrix(20,10,i,j,if(i>10,-1,1)*even[i,j]));
  my(block=matrix(10,2,i,j,(i-1)\5+1==j), J=matid(10)-block*block~/5);
  my(steps=0);
  for(k=1,#gens,for(l=1,#gens,
    my(g=gens[k], h=gens[l], raw=matrix(20,20,i,j,((j==g[i])+(j==h[g[i]]))/2));
    my(T=averaged_transition(gens,raw));
    my(Te=even~*T*even/2, To=odd~*T*odd/2);
    require(T*even==even*Te && T*odd==odd*To,"parity invariance");
    my(base=block~*Te*block/5, reduced=(trace(Te)-trace(base))/8);
    require(Te*block==block*base && Te*J==reduced*J,"even block spectrum");
    if(independent,
      require(To==trace(To)*matid(10)/10,"odd sign-character spectrum"),
      my(oddBase=block~*To*block/5, scalar=(trace(To)-trace(oddBase))/8);
      require(To*block==block*oddBase && To*J==scalar*J,"coherent half spectrum")
    );
    steps++
  ));
  steps
};
print(check_spectra(1)+check_spectra(0)," exact conjugacy averages on signed blocks passed.")

\\ Verify conditional absolute traces, including the full set of fixed labels in odd degree.
{
  my(tests=0);
  for(n=2,9,for(full=1-(n%2),1,for(fixed=0,n,
    my(hist=vector(n+1), count=0, second=0, fourth=0);
    for(mask=0,2^n-1,
      if(!full && hammingweight(mask)%2,next);
      my(traceval=sum(i=0,fixed-1,1-2*bittest(mask,i)));
      hist[1+abs(traceval)]++; count++;
      second+=traceval^2; fourth+=traceval^4
    );
    my(expected=vector(n+1));
    for(j=0,fixed,expected[abs(fixed-2*j)+1]+=binomial(fixed,j));
    require(hist*2^fixed==count*expected,"absolute conditional signed trace law");
    require(second==count*fixed && fourth==count*(3*fixed^2-2*fixed),"signed prime moments");
    tests++
  )));
  print(tests," conditional signed trace distributions and moments passed.")
}
