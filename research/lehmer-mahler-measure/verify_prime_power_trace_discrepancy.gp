\\ Run with gp -fq verify_prime_power_trace_discrepancy.gp.
check(ok, message) = if(!ok, error(message));

power_trace(T, j) = {
  my(a=2, b=Mod(x,T), t=b);
  for(i=1,j, my(next_term=t*b-a); a=b; b=next_term);
  subst(charpoly(a,y),y,x);
};

lehmer = x^5+x^4-5*x^3-5*x^2+4*x+3;
old = power_trace(lehmer,2);
new = power_trace(lehmer,4);
check(old-new==4*x, "first differing coefficient of the Lehmer traces");
cuts = [-2,-9/5,-7/5,-1,0,1/3,1/2,1,2,9/4,5/2];
increments = [-1,1,1,-1,1,-1,-1,1,1,-1];
{
  my(d=0, peak=0, changes=0, previous=0);
  for(i=1,#increments,
    my(interval=[cuts[i],cuts[i+1]], a=polsturm(old,interval), b=polsturm(new,interval));
    check(a+b==1 && a-b==increments[i],"Sturm ordering of the two spectra");
    d+=a-b; peak=max(peak,abs(d));
    if(d, if(d*previous<0,changes++); previous=d);
  );
  check(d==0 && peak==1 && changes==3,"critical discrepancy for Lehmer's number");
}

{
  \\ The second seed has both signs of expanding trace and repeated even powers.
  my(seeds=[lehmer,x^2-11]);
  for(j=1,#seeds, forprime(p=2,7,for(k=1,3,
    my(q=p^k);
    check(content(power_trace(seeds[j],q)-power_trace(seeds[j],q/p))%q==0,
          "coefficientwise prime-power congruence");
  )));
}

{
  \\ Coefficients up to order 2m-3 suffice, also for odd moduli.
  for(q=4,11,for(m=3,12,
    my(s=1+q*x^m*(1+x+2*x^2)+O(x^(2*m+2)));
    my(free=(1-sqrt(1-4*x^2+O(x^(2*m+2))))/(2*x));
    my(g=(1-sqrt(1-4*x^2+O(x^(2*m+2)))*s^(2/q))/(2*x));
    check(valuation(g-free,x)==m-1 && polcoef(g-free,m-1)==-1,
          "first departure of the Cauchy transform");
    for(j=0,2*m-3,check(denominator(polcoef(g,j+1))==1,"integer moment prefix"));
  ));
}

{
  my(c=1+1/4096, N=32, gap=1/2048);
  check(c^66<102/100 && 66*(c^2-1)+2*c^2*(c^66-1)<1/2,"short-index bound");
  check((2*N/(N+1)+1/8-2)/66>gap, "squared bond equal to two");
  check((3*N/(N+1)-2)/97>gap, "squared bond at least three");
  check((N/(N+1)+1+1/5-2)/34>gap, "nonzero integral diagonal");
}

\\ The labels 1..4 refer respectively to Q_6, Q_12, Q_18 and Q_36.
{
  my(seed=x^3-x^2-5*x-1, exponents=[6,12,18,36]);
  my(Q=vector(4,i,power_trace(seed,exponents[i])));
  my(c=[-2,-44/25,-83/50,-8/5,-53/50,3/100,31/50,97/100,2]);
  my(word=[1,4,1,4,3,2,3,2], count=[0,0], peak=[0,0], weighted=0);
  check(polisirreducible(seed) && polsturm(seed,[-2,2])==2 &&
        polsturm(seed,[14/5,3])==1,"irreducible Salem trace seed");
  for(i=1,#c,for(j=1,4,check(subst(Q[j],x,c[i])!=0,"Sturm interval endpoint")));
  for(i=1,#word,for(j=1,4,
    check(polsturm(Q[j],[c[i],c[i+1]])==(word[i]==j),"compact Sturm word");
  ));
  \\ Bound each exterior trace by monotonicity on 14/5 < t < 3.
  my(lo=vector(4,i,2*polchebyshev(exponents[i],1,7/5)));
  my(hi=vector(4,i,2*polchebyshev(exponents[i],1,3/2)));
  for(i=1,4,
    check(lo[i]>2 && polsturm(Q[i],[lo[i],hi[i]])==1,"exterior trace interval");
    if(i<4,check(hi[i]<lo[i+1],"exterior trace intervals in strict order"));
  );
  for(i=1,#word+4,
    my(label=if(i<=#word,word[i],i-#word), k=if(label<=2,1,2));
    count[k]+=if(label%2,1,-1);
    peak[k]=max(peak[k],abs(count[k]));
    weighted=max(weighted,abs((count[1]+2*count[2])/3));
    if(i==#word,check(count==[0,0] && peak==[2,2] && weighted==2/3,
                        "both individual and weighted compact discrepancy peaks"));
  );
  check(count==[0,0] && peak==[2,2] && weighted==2/3,
        "both individual and weighted full discrepancy peaks");
}

\\ Test the two-level average with p dividing a and weights (p-j)/p, j/p.
average_series(seed, ell, q, p, a, j, order) = {
  my(lower=q/ell, modulus=q*p^2, a1=a*p);
  my(r0=polrecip(power_trace(seed,a*q))/
        (polrecip(power_trace(seed,a*lower))+O(x^(order+1))));
  my(r1=polrecip(power_trace(seed,a1*q))/
        (polrecip(power_trace(seed,a1*lower))+O(x^(order+1))));
  my(ratio=r1/r0, root=ratio^(1/p), weighted=r0*root^j);
  check(weighted^p==r0^(p-j)*r1^j,"rational power of the weighted product");
  my(nontrivial=0);
  for(k=1,order,
    my(c=polcoef(weighted,k));
    check(denominator(polcoef(ratio,k)/modulus)==1,"adjacent trace series congruence");
    check(denominator(polcoef(root,k)/q)==1,"integral prime-root extraction");
    check(denominator(c/q)==1,"integral weighted trace series");
    if(c,nontrivial=1);
  );
  check(polcoef(weighted,0)==1 && nontrivial,"nonconstant series with unit constant");
};
average_series(x^3-x^2-5*x-1,2,4,3,3,2,24);
average_series(x^3-x^2-5*x-1,3,9,2,2,1,24);

\\ The scaled Chebyshev polynomials and the limits with circle density
\\ 1 + eps*cos(theta). Clearing z^-n makes the Laurent constant term exact.
{
  for(j=1,35,
    check((4-x^2)*polchebyshev(j-1,2,x/2)^2==2-2*polchebyshev(2*j,1,x/2),
          "Chebyshev reweighting identity");
  );
  forstep(eps=-1,1,2,
    my(N=35, lifted=vector(N+1), previous=1, current=x-eps);
    lifted[1]=1;
    for(n=1,N,
      my(P=polchebyshev(n,2,x/2)-eps*polchebyshev(n-1,2,x/2));
      check(P==current,"reference Jacobi recurrence");
      my(next_term=x*current-previous); previous=current; current=next_term;
      lifted[n+1]=sum(j=0,n,x^(2*j))-eps*x*sum(j=0,n-1,x^(2*j));
      check(x^n*subst(P,x,x+1/x)==lifted[n+1],"cleared circle lift");
    );
    for(n=0,N,for(k=0,n,
      my(product=(2*x+eps*(x^2+1))*lifted[n+1]*lifted[k+1]);
      check(polcoef(product,n+k+1)==2*(n==k),"reference circle orthonormality");
    ));
  );
}

{
  \\ The terminal trial uses unit endpoint, final bond w and diagonal a.
  my(N=32, w='w, diag='a, u=vector(N,j,w*j/(N+1)));
  my(norm2=1+sum(j=1,N,u[j]^2));
  my(form=diag+2*w*u[N]+2*sum(j=1,N-1,u[j]*u[j+1]));
  check(form-2*norm2==w^2*N/(N+1)+diag-2,"exact terminal Rayleigh excess");
  check(subst(norm2,w,1)<=33 && (N/(N+1)+2-2)/33>1/2048,
        "terminal unit bond with diagonal of magnitude at least two");
  my(norm2_at_two=1+2*sum(j=1,N,(j/(N+1))^2));
  check(norm2_at_two<=65 && (2*N/(N+1)+1/2-2)/65>1/2048,
        "terminal doubled squared bond with nonzero half-integer diagonal");
  \\ Similarity by last weight 1/sqrt(2) gives last row entry 2,
  \\ penultimate row entry 1 and product 2 across the last bond.
  forstep(eps=-1,1,2,
    my(J=matrix(N+1,N+1,i,j,if(i==j && i==1,eps,
             if(abs(i-j)==1,if(i==N+1,2,1),0))));
    check(J[N+1,N]*J[N,N+1]==2 && J[N+1,N+1]==0,"terminal similarity");
    for(i=1,N+1,check(sum(j=1,N+1,abs(J[i,j]))<=2,"terminal row sum"));
  );
}
{
  my(lifted= subst(lehmer,x,x^2-2));
  for(m=1,8,
    check(power_trace(lifted,2*m)==power_trace(lehmer,m)^2,
          "multiplicities of powered traces under even-power substitution");
  );
  check(2*(22/7)*12/1000<1/4,"Fourier phase margin");
}
{
  my(seed=x^4-4*x^3-4*x^2+9*x+4, cuts=[-2,-1,0,3/2,2]);
  my(ordered=[12,6,36,18]);
  check(polisirreducible(Mod(1,7)*seed),"irreducible quartic trace modulo seven");
  check(polsturm(seed,[-2,2])==3 && polsturm(seed,[4,5])==1,"Salem trace signature");
  for(i=1,4,
    my(P=power_trace(seed,ordered[i]));
    for(j=1,4,
      check(polsturm(P,[cuts[j],cuts[j+1]])==3*(i==j),"mixed-prime compact root blocks");
    );
  );
  my(params=[[6,2,3],[3,3,5]]);
  for(i=1,#params,
    my(n=params[i][1], p=params[i][2], ell=params[i][3]);
    my(base=polrecip(power_trace(seed,n)), top=polrecip(power_trace(seed,n*p*ell)));
    my(mid=polrecip(power_trace(seed,n*p))*polrecip(power_trace(seed,n*ell)));
    my(R=base*top/(mid+O(x^25)), root=R^(1/n));
    for(j=1,24,
      check(denominator(polcoef(R,j)/(n*p*ell))==1,"simultaneous prime-power congruence");
      check(denominator(polcoef(root,j)/(p*ell))==1,"mixed-prime root congruence");
    );
  );
  for(r=1,7,
    my(P=x^(2*r)-3*x^r+1, u=Mod(x,P), a=Mod(x,x^2-3*x+1));
    for(j=0,4*r,check(trace(u^j)/r==if(j%r,0,trace(a^(j\r))),
          "expanding mode count in the weighted reciprocal example"));
  );
}
{
  my(a=2, b=x-2);
  for(d=2,24,
    my(next_term=(x-2)*b-4*a); a=b; b=next_term;
    my(P=b+2, rev=polrecip(P), expansion=x^d/(rev+O(x^(d+4))));
    check(pollead(P)==1 && Mod(1,2)*P==Mod(1,2)*x^d && polcoef(P,0)%4==2,
          "one-sided interval construction is Eisenstein");
    check(polsturm(P,[-2,6])==d && polsturm(P,[2,6])>=d\2,
          "growing exterior population in the scaled Chebyshev construction");
    check(valuation(expansion,x)==d && polcoef(expansion,d)==1,
          "first nonzero integral signed moment");
  );
}
print("Prime-power congruences, compact Sturm blocks, mixed-prime series, Chebyshev and Rayleigh identities passed.");
