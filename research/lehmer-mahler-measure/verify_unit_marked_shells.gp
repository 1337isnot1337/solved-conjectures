\\ Run with gp -fq verify_unit_marked_shells.gp. All counts use exact arithmetic.
\\ The final density ratio alone is evaluated numerically.
require_value(ok, message) = if(!ok, error(message));

divisor_sum(factorization) = {
  my(total=1);
  for(i=1,matsize(factorization)[1],
    my(prime=factorization[i,1], exponent=factorization[i,2]);
    my(q=prime.p^prime.f);
    require_value(exponent>0, "nonintegral effective ideal");
    total *= (q^(exponent+1)-1)/(q-1);
  );
  total;
};

\\ Baake--Heuer--Moody, arXiv:math/0702448, (8), gives this O_F-basis.
\\ Enumerate the full Z-lattice through 2 Tr(Nrd(b)) <= 4; norm one has value 4.
icosian_units(phi) = {
  my(basis=[2,0,1,1-phi; 0,2,1,phi; 0,0,1,0; 0,0,1,1]/2);
  my(Zbasis=matconcat([basis,phi*basis]), gram=Zbasis~*Zbasis);
  my(trace_gram=matrix(8,8,i,j,2*trace(Mod(gram[i,j],phi.mod))));
  my(vectors=qfminim(trace_gram,4)[3], count=0);
  for(j=1,matsize(vectors)[2],
    my(v=vectors[,j]);
    if(v~*gram*v==1, count+=2);  \\ qfminim stores one vector from each pair
  );
  require_value(count==120,"icosian norm-one enumeration");
  count;
};

\\ Binary norm residual on x=u+v*(lambda-lambda^-1).
skew_residual(u,v,delta,a,s) = u^2-delta*v^2-(s*delta*v)^2+delta*(2*a*v+s*u)^2;

icosian_skew_return(nf,phi,units) = {
  my(t=phi^2, delta=t^2-4, a=phi^8, s=phi^2);
  my(U=a^2, V=U-s^2*delta, w=U-V, j=(1+w)^2-4*U);
  require_value(U==987*phi+610 && V==978*phi+605,"icosian skew projection norms");
  require_value(w==9*phi+5 && j==-3759*phi-2323 && norm(j)==-1595,"icosian angle and determinant");
  \\ e=1/y and f=lambda/y, y^2=delta, are a basis of the polar dual.
  my(v1=1/delta, v2=t/(2*delta));
  my(qe=skew_residual(0,v1,delta,a,s), qf=skew_residual(1/2,v2,delta,a,s));
  my(polar=skew_residual(1/2,v1+v2,delta,a,s)-qe-qf);
  require_value(denominator(lift(qe))==1 && denominator(lift(qf))==1 && denominator(lift(polar))==1,"full dual quadratic integrality");
  require_value(4*qe*qf-polar^2==-j/delta,"full dual polar determinant");
  my(k=-j, effective=k*(k+1)/delta, factors=idealfactor(nf,effective));
  require_value(1+2*k==7518*phi+4647 && norm(effective)==987595,"companion unit-marked height and ideal norm");
  my(prime_norms=vecsort(vector(matsize(factors)[1],i,idealnorm(nf,factors[i,1]))));
  require_value(prime_norms==[5,29,49,139] && vecmax(factors[,2])==1,"companion shell factorization");
  my(feet=units*divisor_sum(factors));
  require_value(feet==151200000,"companion unit-marked feet");
  print("icosian skew return: integral dual Gram form, companion height 7518*phi+4647, ",feet," feet");
};

\\ All coplanar directions in the icosian example. Only the printed
\\ approximations elsewhere in the file use floating point.
icosian_coplanar(nf,phi,units) = {
  my(t=phi^2, norm_n=4-2*phi*t+phi^2, k=3*phi^4-1);
  my(E=nfinit(x^4-3*x^3+3*x^2-3*x+1), primes3=idealprimedec(E,3));
  require_value(norm_n==3*(1-phi) && abs(norm(norm_n))==9,"normal ideal at three");
  require_value(2*t-2*phi==2 && #primes3==2 && vector(2,j,[primes3[j].e,primes3[j].f])==[[1,2],[1,2]],"normal trace and relative splitting at three");
  my(factors=idealfactor(nf,3), effective=k*(k+1)/3);
  require_value(matsize(factors)==[1,2] && idealnorm(nf,factors[1,1])==9 && factors[1,2]==1,"inert rational three in trace field");
  require_value(idealval(nf,k,factors[1,1])==0 && idealval(nf,k+1,factors[1,1])==1,"reflected source at split prime");
  require_value(abs(norm(effective))==11 && units*divisor_sum(idealfactor(nf,effective))==1440,"all-source split shell count");

  my(cutoff=50000, scale=10^12);
  my(lo=62*scale, hi=lo, split_count=0);
  forprime(p=2,cutoff,
    my(base=idealprimedec(nf,p)[1], places=idealprimedec(E,p));
    \\ F/Q is quadratic: all primes above p have the same e and f.
    my(paired=sum(j=1,#places,places[j].e==base.e && places[j].f==base.f));
    require_value(paired%2==0,"split primes occur in pairs of extensions");
    my(q=p^base.f, den=q^4-1, num=den+4*q^2);
    for(j=1,paired/2,lo=(lo*num)\den; hi=(hi*num+den-1)\den);
    split_count+=paired/2;
  );
  my(tail=8*cutoff^3/(cutoff^4-1));  \\ omitted log; exp(tail) <= 1/(1-tail)
  require_value(split_count==3826 && 668505/10000<lo/scale && hi/(scale*(1-tail))<668613/10000,"all-source density enclosure");
  print("icosian all-coplanar/unit-marked density ratio in (66.8505,66.8613), split-prime switch gives 1440 lifts");
};

sqrt_five() = {
  my(nf=nfinit(y^2-y-1), phi=Mod(y,nf.pol), delta=3*phi-2);
  my(parity=idealfactor(nf,delta), residue=8);
  require_value(matsize(parity)==[1,2] && parity[1,2]==1 && idealnorm(nf,parity[1,1])==11,"icosian parity prime");
  require_value(idealval(nf,phi-residue,parity[1,1])>0,"icosian residue of phi");
  \\ -1 < A+B*phi' < 0 forces A=floor(B*(sqrt(5)-1)/2).
  my(first=vector(5,B,((sqrtint(5*B^2)-B)\2+residue*B)%11));
  require_value(first==[8,6,3,1,10],"first five icosian residues");
  my(k0=3+5*phi, height=1+2*k0);
  require_value(k0==phi^5 && height==7+10*phi && k0+1==delta*phi^3,"first icosian shell");
  require_value(delta*k0*(k0+1)==(delta*phi^4)^2 && abs(norm(phi))==1,"icosian rescaling");
  my(units=icosian_units(phi));
  icosian_skew_return(nf,phi,units);
  icosian_coplanar(nf,phi,units);
  print("sqrt(5): residues ",first,", first height 7+10*phi, ",units," centers");

  my(H=10^7, admissible=0, centers=0);
  \\ B=(k-k')/sqrt(5) < (H+1)/(2 sqrt(5)). Compare H to the actual
  \\ height 1+2A+B+B*sqrt(5) by exact integer squares.
  for(B=1,sqrtint((H+1)^2\20),
    my(A=(sqrtint(5*B^2)-B)\2, r=(A+residue*B)%11);
    if(r!=0 && r!=10,next);
    my(gap=H-1-2*A-B);
    if(gap<=0 || 5*B^2>gap^2,next);
    my(k=A+B*phi);
    admissible++;
    centers+=units*divisor_sum(idealfactor(nf,k*(k+1)/delta));
  );
  require_value(admissible==406558 && centers==8196745867359373680,"icosian cumulative count");
  my(intensity=Pi^2*lfun(nf,2)/(9150*lfun(nf,4)), volume=2*Pi^2*(H^3/3-H+2/3));
  my(ratio=centers/(intensity*volume));
  require_value(round(10^9*ratio)==1000002996,"rounded density ratio");
  printf("H=%d: %d parameters, %d centers, density ratio %.9f\n",H,admissible,centers,ratio);
};

sqrt_fifteen() = {
  my(bnf=bnfinit(y^2-15,1), s=Mod(y,bnf.pol), T=6+2*s);
  my(delta=T^2-4, pi11=23+6*s, factors=idealfactor(bnf,delta));
  require_value(polresultant(y^2-15,x^2-lift(T)*x+1,y)==x^4-12*x^3-22*x^2-12*x+1,"Salem polynomial");
  require_value(bnfcertify(bnf)==1 && bnf.cyc==[2],"certified wide class group");
  my(odd=select(i->factors[i,2]%2,vector(matsize(factors)[1],i,i)));
  require_value(#odd==1 && delta==4*pi11 && norm(pi11)==-11,"parity support");
  my(prime=factors[odd[1],1]);
  require_value(idealhnf(bnf,prime)==idealhnf(bnf,pi11) && idealval(bnf,s+2,prime)>0,"parity prime and residue");
  my(narrow=bnrinit(bnf,[1,[1,1]],1), cls=bnrisprincipal(narrow,prime,0));
  require_value(narrow.cyc==[2,2] && cls!=0*cls,"nontrivial parity class in the narrow group");
  my(components=narrow.no/2);  \\ in (Z/2)^2 the nonzero class has order two
  require_value(components==2,"marked component count");
  my(first=vector(6,B,(sqrtint(15*B^2)-2*B)%11), k=sqrtint(15*6^2)+6*s);
  require_value(first==[1,3,5,7,9,0] && 1+2*k==47+12*s,"first sqrt(15) shell");
  my(effective=k*(k+1)/pi11, f=idealfactor(bnf,effective));
  require_value(effective==24+6*s && matsize(f)==[2,2],"effective ideal");
  require_value(vector(2,i,[idealnorm(bnf,f[i,1]),f[i,2]])==[[2,2],[3,2]],"effective ideal factors");
  my(sigma=divisor_sum(f), Bsum=sum(j=1,60,j^2*kronecker(60,j)));
  \\ zeta_F(-1)=(-1/12)*(-B_(2,chi)/2); B_(2,chi)=Bsum/60.
  my(zeta_minus_one=Bsum/(60*24), mass=abs(zeta_minus_one)/4);
  require_value(sigma==91 && Bsum==2880 && zeta_minus_one==2 && sigma/mass==182,"weighted shell mean");
  print("sqrt(15): narrow ",narrow.cyc,", parity prime norm 11, ",components," marked components");
  print("residues ",first,", first height 47+12*sqrt(15), divisor sum ",sigma,", Bernoulli sum ",Bsum,", mean ",sigma/mass);
};

cubic_binary_endpoints() = {
  my(f=x^4-18*x^3+3*x^2-18*x+1, field=bnfinit(f,1), base=bnfinit(y^2-y-1,1));
  my(phi=Mod(y,base.pol), tau=5+8*phi, delta=tau^2-4, lambda=Mod(x,f));
  require_value(bnfcertify(field)==1 && field.cyc==[3] && field.disc==-31775 && field.sign==[2,1],"certified cubic ideal class group");
  require_value(bnfcertify(base)==1 && base.no==1 && norm(phi)==-1,"base class and unit signs");
  require_value(minpoly(lambda+1/lambda,y)==y^2-18*y+1 && minpoly(tau,y)==y^2-18*y+1,"trace field identification");
  my(factors=idealfactor(base,delta), primes=idealprimedec(field,2));
  require_value(norm(delta)==-1271 && factors[,2]==[1,1]~,"marked ramified parity norm");
  require_value(#primes==2 && #idealprimedec(base,2)==1 && idealprimedec(base,2)[1].f==2,"base two splits over the trace field");
  for(i=1,2,
    require_value(primes[i].f==2 && primes[i].e==1 && idealval(field,lambda-1/lambda,primes[i])==0,"split quartic factors and primitive direction");
  );
  my(ca=bnfisprincipal(field,primes[1],0)[1], cb=bnfisprincipal(field,primes[2],0)[1]);
  require_value(ca%3!=0 && (ca+cb)%3==0,"opposite nontrivial prime classes");
  my(J=idealdiv(field,primes[1],primes[2]), ideals=ideallist(field,31,4));
  my(labels=[matid(4),J,idealinv(field,J)], least=vector(3), detected=vector(3));
  for(i=1,#field.fu,
    my(sig=nfeltsign(field,field.fu[i]));
    require_value(sig[1]==sig[2],"units preserve the primary relative norm sign");
  );
  for(j=1,#labels,
    for(N=1,#ideals,for(i=1,#ideals[N],
      my(A=ideals[N][i], sol=bnfisprincipal(field,idealmul(field,A,labels[j]),1));
      if(sol[1]==[0]~,
        my(z=nfbasistoalg(field,sol[2]), sig=nfeltsign(field,z));
        if(sig[1]!=sig[2],least[j]=N;detected[j]=A;break(2));
      );
    ));
  );
  require_value(least==[31,9,9],"least timelike normal norm in every binary class");
  require_value(abs(norm(1-lambda))==31 && nfeltsign(field,1-lambda)[1]!=nfeltsign(field,1-lambda)[2],"principal normal of norm 31");
  require_value(#idealprimedec(base,3)==1 && #idealprimedec(field,3)==2 && idealnorm(field,detected[2])==9,"single split factor of the nonprincipal normal");
  my(even_normal=[1/481,0,0;0,1/82,1/82;0,1/82,1/82]);
  require_value(charpoly(even_normal)==x*(x-2/(31^2+1))*(x-2/(9^2+1)),"two finite normal contributions on inverse orbits");
  print("order-three normal costs: ",least,", detected even eigenvalues 1/481 and 1/41 in unit intensity");
  my(stay=4*delta*phi^8, flip=4*delta*phi^9-1, q=4*delta);
  for(i=1,2,
    my(k=if(i==1,stay,flip), bounds=nfeltsign(base,k), next_bounds=nfeltsign(base,k+1));
    require_value(bounds==[-1,1] && next_bounds==[1,1],"admissible exact shell at both places");
    require_value(idealval(base,k+(i-1),idealprimedec(base,2)[1])>=2,"specified split switch");
    require_value(norm(k*(k+1)/q)==floor(norm(k*(k+1)/q)) && divisor_sum(idealfactor(base,k*(k+1)/q))>0,"nonempty quaternion genus shell");
  );
  my(ratio=(2/4^4)/(1+1/4^2), lower=[1,0,0;0,ratio/2,ratio/2;0,ratio/2,ratio/2]);
  require_value(ratio==1/136 && charpoly(lower)==x*(x-1)*(x-ratio) && lower*[0,1,-1]~==[0,0,0]~,"two endpoint Gram spectrum");
  print("order-three binary packet: both split choices realized, normalized eigenvalues 1, 1/136, 0 for two ideals");
};

matrix_order_basis(left, right) = {
  my(cols=vector(4,j,left*matrix(2,2,r,s,r+2*(s-1)==j)*right));
  matrix(4,4,i,j,cols[j][1+(i-1)%2,1+(i-1)\2]);
};

quaternion_endpoint_square() = {
  my(x=[1,1/2;0,1], y=[1,0;1/3,1], original=matrix_order_basis(x,y^(-1)));
  my(tests=[[4,9],[5,6],[6,25]], total=0);
  for(v=1,#tests,
    my(k=tests[v][1], c=tests[v][2], n=k*c, pairs=List());
    fordiv(n,a,
      for(t=0,a-1,
        my(h=[a,t;0,n/a], b=x*h*y^(-1), adj=n*b^(-1));
        my(uk=mathnf(matconcat([h,k*matid(2)])), uc=mathnf(matconcat([h,c*matid(2)])));
        require_value(matdet(uk)==k && matdet(uc)==c,"partial sublattice indices");
        listput(pairs,[uk,uc]);
        my(result=matrix_order_basis(x*uc/c,(x*uk)^(-1)*b), refl=matrix_order_basis(b*y,(adj*x)^(-1)));
        require_value(abs(matdet(result)/matdet(original))==1 && abs(matdet(result)/matdet(refl))==1,"endpoint covolumes");
        require_value(denominator(c*original^(-1)*result)==1,"unchanged lattice away from c");
        require_value(denominator(k*refl^(-1)*result)==1,"reflected lattice at primes of c");
        total++;
      );
    );
    require_value(#Set(Vec(pairs))==sigma(k)*sigma(c) && #pairs==sigma(n),"all joint neighbor choices occur once");
  );
  print("coprime quaternion endpoint square: ",total," distinct integral sublattices, including nonprimitive local types");
};

joint_spinor_endpoints() = {
  my(f=x^4-76*x^3-54*x^2-76*x+1, field=bnfinit(f,1), base=bnfinit(y^2-15,1));
  my(lambda=Mod(x,f), aut=lift(1/lambda), delta_root=lambda-1/lambda);
  my(base_root=Mod(y,base.pol), trace=38+10*base_root, embedded_root=(lambda+1/lambda-38)/10);
  require_value(embedded_root^2==15 && polresultant(base.pol,x^2-lift(trace)*x+1,y)==f,"quartic trace field");
  require_value(nfeltsign(base,trace-2)==[-1,1] && nfeltsign(base,trace+2)==[1,1],"Salem trace signs");
  my(narrow=bnrinit(field,[1,[1,1]],1), narrow_base=bnrinit(base,[1,[1,1]],1));
  require_value(bnfcertify(field)==1 && bnfcertify(base)==1 && field.cyc==[12] && narrow.cyc==[12,2] && narrow_base.cyc==[2,2],"certified class groups of the spinor example");
  my(R=idealprimedec(field,7)[1], J=idealdiv(field,R,nfgaloisapply(field,aut,R)));
  my(cJ=bnfisprincipal(field,J,0)[1]);
  require_value(R.f==1 && R.e==1 && 12/gcd(cJ,12)==3 && idealmul(field,J,nfgaloisapply(field,aut,J))==matid(4),"norm-one ideal with order-three ordinary class");
  my(P=idealprimedec(field,11)[3], target=idealdiv(field,delta_root,J));
  require_value(P.f==1 && P.e==1 && field.disc%11!=0 && bnrisprincipal(narrow,target,0)==bnrisprincipal(narrow,P,0),"degree-one prime in the detecting narrow class");
  my(Q=idealdiv(field,idealmul(field,J,P),delta_root), principal=bnrisprincipal(narrow,Q,1));
  my(unit_positive=nfbasistoalg(field,principal[2]), n=delta_root*unit_positive);
  my(s=n*nfgaloisapply(field,aut,n), pi11=23+6*base_root, prime=idealfactor(base,pi11)[1,1]);
  require_value(principal[1]==0*principal[1] && nfeltsign(field,unit_positive)==[1,1] && idealhnf(field,n)==idealmul(field,J,P),"prime-normal generator and both real signs");
  require_value(s==-23-6*embedded_root && norm(pi11)==-11 && idealnorm(base,prime)==11,"detecting relative norm");
  my(kappa=bnrisprincipal(narrow_base,-(trace^2-4),0));
  require_value(kappa!=0*kappa && bnrisprincipal(narrow_base,prime,0)==kappa,"spinor displacement of the split prime");
  my(ext=rnfinit(base,x^2-trace*x+1,1), diff_factors=idealfactor(base,rnfdisc(base,ext.pol)[1]));
  my(ram_classes=vector(matsize(diff_factors)[1],i,bnrisprincipal(narrow_base,diff_factors[i,1],0)));
  require_value(ext.polabs==f && #ram_classes==3 && matrank(Mod(1,2)*Mat(ram_classes))==2,"ramified prime classes span the fine spinor group");
  my(invariant_index=gcd(12,bnfisprincipal(field,rnfidealup(ext,base.gen[1],1),0)[1]));
  for(i=1,#ram_classes,
    my(above=rnfidealprimedec(ext,diff_factors[i,1]));
    require_value(#above==1 && above[1].e==2*diff_factors[i,1].e,"relative ramified generator");
    invariant_index=gcd(invariant_index,bnfisprincipal(field,above[1],0)[1]);
  );
  require_value(invariant_index==3,"binary quotient by invariant ideals");
  my(ks=[pi11,89+23*base_root]);
  for(i=1,2,
    my(k=ks[i], m=k*(k+1)/(-pi11));
    require_value(nfeltsign(base,k)==[-1,1] && nfeltsign(base,k+1)==[1,1],"admissible spinor height");
    require_value(idealval(base,k+(i-1),prime)>0 && idealval(base,k+2-i,prime)==0,"binary and spinor switch at eleven");
    require_value(divisor_sum(idealfactor(base,m))>0 && denominator(idealhnf(base,m))==1,"positive fine-genus mean at each switch");
  );
  my(joint=matrix(4,4,r,c,if(r==c || r+c==5,1/2,0)), binary_odd=[1,1,-1,-1]~, joint_even=[1,-1,-1,1]~);
  require_value(joint*binary_odd==0*binary_odd && joint*joint_even==joint_even && joint^2==joint,"signed endpoint Gram projection on a four-point orbit");
  print("joint spinor example: class group 12, norm-eleven detector, both switches, nonzero signed binary-odd direction");
};

iferr({joint_spinor_endpoints(); quaternion_endpoint_square(); cubic_binary_endpoints(); sqrt_five(); sqrt_fifteen()},failure,print(failure);quit(1));
