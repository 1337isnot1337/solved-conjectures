\\ Count in the actual complex permutation hull, using exact field operations.
require(ok, msg) = if(!ok, error(msg));
real_sign(x) = sign(norm(x)); \\ The two nonreal embeddings contribute a positive square.

inside_cubic_hull(t, y, coeff) = {
  my(a=(trace(t)-t)/2, w=(y-a)/(t-a));
  my(h=coeff[2]+2*a*coeff[3]);
  real_sign(w)>=0 && real_sign(1-w)>=0 && real_sign(1+w-2*h)>=0 && real_sign(1+w+2*h)>=0
};

native_points(p) = {
  my(field=nfinit(p), t=Mod(x,p));
  require(field.sign==[1,1] && field.index==1, "mixed cubic power basis required");
  my(radius=1+vecmax(abs(Vec(p))));
  my(pairing=matrix(3,3,i,j,trace(t^(i+j-2))), inverse=pairing^-1);
  my(points=List());
  for(first=-3*radius^2,3*radius^2,
    for(second=-3*radius^3,3*radius^3,
      my(coeff=inverse*[trace(t),first,second]~);
      if(denominator(coeff)==1,
        my(y=coeff[1]+coeff[2]*t+coeff[3]*t^2);
        if(inside_cubic_hull(t,y,coeff),listput(points,lift(y)))
      );
    );
  );
  Set(Vec(points))
};

certify_reduced_primitive(p) = {
  my(q=Pol(x^3*subst(p,x,x+1/x)));
  require(polisirreducible(q),"irreducible reciprocal sextic");
  my(group=bnfinit(q,1), unit_coords=bnfisunit(group,Mod(x,q)));
  require(bnfcertify(group)==1,"certified unit lattice");
  require(content(unit_coords[1..#unit_coords-1])==1,"primitive modulo torsion");
  my(ratios=factor(polresultant(q,subst(q,x,x*y),x)));
  for(i=1,matsize(ratios)[1],
    my(order=poliscyclo(ratios[i,1]));
    require(order==0 || (order==1 && ratios[i,2]==6),"torsion quotient of distinct roots")
  );
};

main() = {
  my(cases=[x^3-x-1,x^3+x^2-1,x^3-x^2-1]);
  for(i=1,#cases,
    my(p=cases[i],points=native_points(p));
    certify_reduced_primitive(p);
    require(points==if(i==1,[0,x],[x]),"mixed cubic integral-point list");
    print(p," : ",points);
  );
};
iferr(main(),err,print(err);quit(1));quit(0);
