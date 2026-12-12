\\ Run with gp -fq verify_short_salem_branch_powers.gp. All arithmetic is exact.
require_value(ok, message) = if(!ok, error(message));

\\ A primitive root z of order d is conjugate to -z if 4|d, to z^2 if d
\\ is odd, and to -z^2 otherwise. Eliminate z^m=B(z)/A(z) at that conjugate.
cyclotomic_row(A,B,first) = {
  my(transforms=[[-1,1],[1,2],[-1,2]], orders=List(), row=List());
  require_value(gcd(A,B)==1,"coprime seed and reciprocal");
  for(i=1,#transforms,
    my(s=transforms[i][1],r=transforms[i][2],y=s*x^r);
    for(parity=0,1,
      my(eliminant=s^parity*B^r*subst(A,x,y)-A^r*subst(B,x,y));
      require_value(eliminant!=0,"identically zero torsion eliminant");
      my(factors=factor(eliminant));
      for(j=1,matsize(factors)[1],
        my(d=poliscyclo(factors[j,1]));
        if(d,listput(orders,d));
      );
    );
  );
  my(candidates=Set(Vec(orders)));
  for(i=1,#candidates,
    my(d=candidates[i], phi=polcyclo(d), z=Mod(x,phi), target=Mod(B,phi)/Mod(A,phi));
    for(residue=0,d-1,
      if(z^residue!=target,next);
      listput(row,[residue,d]);
      \\ At a multiple root of x^m A-B one also has
      \\ m A B + x(A' B-A B')=0. Its unique possible m is computed exactly.
      my(candidate=lift(Mod(x*(A*B'-A'*B),phi)/Mod(A*B,phi)));
      if(poldegree(candidate)<=0,
        my(m=polcoef(candidate,0));
        if(denominator(m)==1 && m>=first,
          require_value(m%d!=residue,"multiple cyclotomic factor on Salem branch"));
      );
    );
  );
  Vec(row);
};

cyclotomic_degree(row,m) =
  sum(j=1,#row,(m%row[j][2]==row[j][1])*eulerphi(row[j][2]));

cyclotomic_rows(seeds,first) = {
  my(rows=vector(2*#seeds),bounds=vector(#rows));
  for(i=1,#seeds,
    my(A=seeds[i]);
    for(j=1,2,
      my(epsilon=3-2*j, k=2*i-2+j);
      rows[k]=cyclotomic_row(A,-epsilon*Polrev(Vec(A)),first[i][j]);
      my(row=rows[k],period=lcm(vector(#row,t,row[t][2])));
      bounds[k]=vecmax(vector(period,m,cyclotomic_degree(row,m-1)));
    );
  );
  require_value(bounds==[2,3,5,5,12,16,8,10,17,20],"cyclotomic degrees");
  print("Maximum cyclotomic subtractions: ",bounds);
  rows;
};

\\ At good seeds PU2 bounds n by 7(2 deg A) <= 56. At the remaining
\\ primes certify the exact PU5 exponent in F_p[X,X^-1]/(C_p).
check_local_cutoff(seeds) = {
  my(orders=List());
  for(i=1,#seeds,
    my(A=seeds[i], reciprocal=Polrev(Vec(A)));
    forprime(p=2,5,
      my(logder=Mod(1,p)*x*(reciprocal'/reciprocal-A'/A));
      if(max(poldegree(numerator(logder)),poldegree(denominator(logder)))>0,next);
      forstep(epsilon=-1,1,2,
        my(B=-epsilon*reciprocal);
        my(C=((B^p*subst(A,x,x^p)-A^p*subst(B,x,x^p))/p)*Mod(1,p));
        require_value(C!=0,"zero Frobenius defect");
        my(D=C/x^valuation(C,x), factors=factor(D), order=1);
        for(j=1,matsize(factors)[1],
          my(p_power=1);
          while(p_power<factors[j,2],p_power*=p);
          order=lcm(order,p_power*fforder(ffgen(factors[j,1])));
        );
        require_value(lift(Mod(x,D)^order)==1,"unit order");
        listput(orders,[i,p,epsilon,order]);
      );
    );
  );
  require_value(Vec(orders)==[[1,2,-1,4],[1,2,1,6],[1,3,-1,6],[1,3,1,6],
    [2,2,-1,12],[2,2,1,6]],"degenerate local orders");
  require_value(2^56>(21/10)^12,"PU5 cutoff");
  print("Degenerate [seed,prime,branch sign,unit order]: ",Vec(orders));
};

\\ A simple residue z gives an embedding in Q_l. A pth power in the
\\ Salem field would then reduce to a pth power in F_l.
residue_obstruction(H,p) = {
  forprime(ell=p+1,700,
    if((ell-1)%p,next);
    my(roots=polrootsmod(H,ell));
    for(j=1,#roots,
      my(z=roots[j]);
      if(subst(H',x,z)!=0 && z^((ell-1)/p)!=1,return(1));
    );
  );
  0;
};

verify_branches() = {
  my(seeds=[x-2,x^2-x-1,x^3-x-1,x^3-x^2-1,x^4-x^3-1]);
  my(first=[[3,4],[2,5],[1,8],[1,6],[1,7]]);
  my(lehmer=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1, second=x^10-x^6-x^5-x^4+1);
  my(cases=List(), presentations=0, witnesses=0, exact_tests=0, signs=vector(5));
  my(rows=cyclotomic_rows(seeds,first));
  check_local_cutoff(seeds);
  require_value(x^5-x^4-1==(x^2-x+1)*seeds[3],"duplicate quintic seed");
  require_value(6^406*(21/10)^78<7^406,"large-prime cutoff for n>=58");
  require_value(6^11*(5/2)^6<11^11,"prime cutoff for n>=4");
  for(i=1,#seeds,
    my(A=seeds[i], reciprocal=Polrev(Vec(A)));
    for(j=1,2,
      my(epsilon=3-2*j, G0=x^first[i][j]*A+epsilon*reciprocal);
      require_value(subst(A,x,5/2)>0 && subst(G0,x,5/2)>0,"5/2 outer bound");
      require_value(subst(A,x,21/10)>0 &&
        subst(x^54*A+epsilon*reciprocal,x,21/10)>0,"21/10 outer bound");
      if(epsilon==-1,
        signs[i]=sign(subst(G0,x,6/5));
        if(i==3,require_value(G0==(x-1)*lehmer,"plastic minimum"));
        if(i==5,require_value(G0==(x-1)*second,"quartic minimum"));
      );
      for(m=first[i][j],76,
        my(G=x^m*A+epsilon*reciprocal, factors=factor(G), nontorsion=0);
        for(t=1,matsize(factors)[1],
          my(H=factors[t,1], n=poldegree(H));
          if(poliscyclo(H),next);
          nontorsion++;
          require_value(factors[t,2]==1 && n>=4 && n%2==0,"Salem factor");
          require_value(poldegree(G)-n==cyclotomic_degree(rows[2*i-2+j],m),
            "cyclotomic subtraction versus direct factorization");
          if(n>56,next);
          presentations++;
          forprime(p=2,7,
            if(residue_obstruction(H,p),witnesses++;next);
            exact_tests++;
            if(!polisirreducible(subst(H,x,x^p)),
              my(root=if(i==4,second,lehmer));
              require_value(p==2 && subst(H,x,x^2)==root*subst(root,x,-x),
                "claimed square root");
              listput(cases,[i,epsilon,m,n,p]);
            );
          );
        );
        require_value(nontorsion==1,"unique Salem factor");
      );
    );
  );
  require_value(signs==[-1,-1,1,-1,-1],"negative-branch minima at 6/5");
  require_value(Vec(cases)==[[3,1,8,10,2],[4,1,11,10,2],[5,1,17,10,2]],"power cases");
  require_value(presentations==536 && witnesses==2141 && exact_tests==3,"coverage");
  require_value(polisirreducible(subst(lehmer,x,x^2)) &&
    polisirreducible(subst(second,x,x^2)),"no fourth powers");
  print("Signs at 6/5 for the five negative-branch minima: ",signs);
  print(presentations," presentations, ",witnesses," residue obstructions, ",
    exact_tests," exact Capelli factorizations. Nonprimitive [seed,sign,m,degree,p]: ",Vec(cases));
};

iferr(verify_branches(), E, print(E); quit(1));
