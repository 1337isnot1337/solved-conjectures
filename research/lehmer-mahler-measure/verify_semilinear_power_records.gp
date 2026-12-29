\\ Exact strict records on powers of actual irreducible Coxeter Salem polynomials.
require(b, label) = if(!b, error(label));

check_records(N, lo, hi) = {
  my(P=(x^(N-2)*(x^3-x-1)+x^3+x^2-1)/(x-1), Q=polrecip(P));
  my(d=poldegree(P), n=d/2, rlist=[1,2,3,4,7,10], inds=vector(#rlist), kmax=0);
  require(polisirreducible(P) && P==Q && 1<lo && lo<hi,"Salem polynomial");
  require(subst(P,x,lo)<0 && subst(P,x,hi)>0,"rational bracket");
  for(i=1,#rlist,
    my(r=rlist[i], j=1);
    while(lo^(r*j)*(1-1/lo)<=4*n, j++);
    inds[i]=r*j;
    kmax=max(kmax,inds[i]);
  );
  my(series=-x*deriv(Q,x)/Q+O(x^(kmax+1)));
  for(i=1,#rlist,
    my(k=inds[i], a=polcoef(series,k));
    require(a>0 && a>vecmax(vector(k-1,l,abs(polcoef(series,l)))),"strict all-power record");
    require(polisirreducible(minpoly(Mod(x,P)^rlist[i])) && poldegree(minpoly(Mod(x,P)^rlist[i]))==d,"powered field degree");
  );
  #rlist;
};

check_moments(limit) = {
  my(exact=List(), moderate=List());
  for(h=1,limit,
    my(z=Mod(x,polcyclo(h)), y=z+1/z);
    my(tr1=trace(y)/eulerphi(h), tr2=trace(y^2)/eulerphi(h), t=h/gcd(h,2));
    require(tr1==2*moebius(h)/eulerphi(h),"Ramanujan first moment");
    require(tr2==2+2*moebius(t)/eulerphi(t),"Ramanujan second moment");
    if(tr1==0 && tr2<=1,listput(exact,h));
    if(tr1==0 && tr2<2,listput(moderate,h));
  );
  require(Vec(exact)==[4],"zero first and small second moment");
  require(setsearch(Vec(moderate),60),"fixed-margin nonzero torsion trace");
};

nrecords=check_records(10,1176/1000,1177/1000)+check_records(22,132/100,133/100)+check_records(70,132/100,133/100);
check_moments(120);
print(nrecords," strict all-primitive-power records, powered field degrees and 120 exact cyclotomic moment pairs verified.");
