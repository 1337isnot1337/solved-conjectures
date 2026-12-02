default(parisizemax,600000000);
check(n,p)={my(f=factor(n^3-n),D=prod(i=1,matsize(f)[1],f[i,1]^(f[i,2]%2)),E=ellinit([-D^2,0]),R=ellxn(E,p),F=R[1]-D*n*R[2],a=pollead(F),d=poldegree(F),mon=a^(d-1)*subst(F,x,x/a));print(n," p=",p," degree ",d," discr exponent ",valuation(nfdisc([mon,[p]]),p));};
check(4,3);check(8,3);check(8,7);check(48,7);
