\\ Enclose the Euclidean volume divided by the trace-lattice covolume.
\\ Decimal approximations only propose intervals, which Sturm verifies.
require(ok,msg)=if(!ok,error(msg));
isolating_intervals(p) = {
  my(roots=polrootsreal(p), scale=2^75);
  vector(#roots,i,
    my(b=floor(scale*roots[i]), lo=(b-1)/scale, hi=(b+2)/scale);
    require(subst(p,x,lo)*subst(p,x,hi)!=0 && polsturm(p,[lo,hi])==1,
            "uncertified root interval");
    [lo,hi]
  )
};
projected_volume(intervals) = {
  my(n=#intervals,d=n-1,total=[0,0]);
  for(i=2,n,require(intervals[i-1][2]<intervals[i][1],"overlapping roots"));
  for(i=1,n!,
    my(p=numtoperm(n,i-1), lo=sum(j=1,n,p[j]*intervals[j][1]), hi=sum(j=1,n,p[j]*intervals[j][2]));
    my(den=d!*prod(j=1,d,p[j+1]-p[j]), a=min(lo^d,hi^d), b=max(lo^d,hi^d));
    if(!(d%2) && lo<=0 && hi>=0, a=0);
    total += if(den>0,[a/den,b/den],[b/den,a/den]);
  );
  total
};
main()={
  for(n=2,6,
    my(a=vector(n,i,[i,i]));
    require(projected_volume(a)==[n^(n-2),n^(n-2)],"classical permutohedron volume");
    my(good=0);
    \\ For the cycle lemma use distinct partial sums, including the initial zero.
    my(dir=vector(n,i,if(i<n,2^(i-1),1-2^(n-1))));
    for(j=0,n-1,
      my(s=0,ok=1);for(i=1,n-1,s+=dir[(i+j-1)%n+1];if(s<0,ok=0));good+=ok
    );
    require(good==1,"vertex angle cyclic shifts");
  );
  my(q=x^5+x^4-5*x^3-5*x^2+4*x+3,t=Mod(x,q),nf=nfinit(q),g=0);
  for(i=1,5,g=gcd(g,trace(Mod(nf.zk[i],q))));
  my(a=2,b=t, scale=10^6);
  my(lower=[596695,596743,793158,755521,823224,596695,755521,1831829]);
  for(k=1,8,
    my(I=projected_volume(isolating_intervals(charpoly(b))));
    require(I[1]>0,"positive volume");
    my(L=sqrtint(floor((scale*g*I[1])^2/nf.disc)),U=1+sqrtint(floor((scale*g*I[2])^2/nf.disc)));
    require(L==lower[k] && U==L+1,"published rational volume enclosure");
    print(k,": normalized volume in [",L,",",U,"]/10^6");
    my(v=t*b-a); a=b; b=v;
  )
};
iferr(main(),err,print(err);quit(1));quit(0);
