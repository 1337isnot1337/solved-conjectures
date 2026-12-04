\\ Run with gp -fq verify_split_salem_unit_spectrum.gp.
check_value(ok, message) = if(!ok, error(message));

primitive_relative_unit(field, generator_image) = {
  my(fundamental=field.fu, rank=#fundamental);
  my(norm_matrix=matrix(rank,rank));
  for(j=1,rank,
    my(unit=fundamental[j], conjugate=subst(lift(unit),x,generator_image));
    my(exponents=bnfisunit(field,unit*conjugate));
    for(i=1,rank,norm_matrix[i,j]=exponents[i]);
  );
  my(kernel=matkerint(norm_matrix));
  check_value(matsize(kernel)==[rank,1],"rank of relative group");
  my(generator=prod(i=1,rank,fundamental[i]^kernel[i,1]));
  check_value(generator*subst(lift(generator),x,generator_image)==1,"positive relative norm");
  generator;
};

verify_small_traces(T) = {
  my(basis=[1,y^4-4*y^2-y+2,y,y^2-2,y^3-3*y]);
  my(gram=matrix(5,5,i,j,trace(Mod(basis[i]*basis[j],T))));
  check_value(matdet(gram)==36497 && nfdisc(T)==36497,"integral trace basis");
  my(inverse=gram^-1,radii=vector(5,i,sqrtint(floor(20*inverse[i,i]))));
  check_value(radii==[2,1,1,1,1],"coordinate bounds for trace norm");
  my(box=vector(5,i,[-radii[i],radii[i]]), count=0, traces=List());
  forvec(coords=box,
    my(squared=coords*gram*coords~);
    if(squared==0 || squared>20,next);
    count++;
    my(element=sum(i=1,5,coords[i]*basis[i]),m=minpoly(Mod(element,T)));
    if(poldegree(m)==5 && polsturm(m,[-2,2])==4 && polsturm(m,[2,9/4])==1,
      listput(traces,element);
    );
  );
  check_value(count==56 && Set(Vec(traces))==Set([y,y^2-2,y^3-3*y]),"trace enumeration for all five places");
};

verify_spectrum() = {
  my(T=y^5+y^4-5*y^3-5*y^2+4*y+3);
  my(P=x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1);
  my(C=subst(T,y,x^2+2));
  my(Q=x^10-24*x^9-23*x^8-32*x^7-42*x^6-48*x^5-42*x^4-32*x^3-23*x^2-24*x+1);
  check_value(polisirreducible(T) && polisirreducible(P) && polisirreducible(C),"defining fields");
  check_value(P==x^5*subst(T,y,x+1/x),"trace model");
  verify_small_traces(T);
  my(first=bnfinit(P,1),companion=bnfinit(C,1));
  check_value(bnfcertify(first)==1 && bnfcertify(companion)==1,"unconditional full unit groups");
  my(a=Mod(x,P),z=Mod(x,C));
  my(first_unit=primitive_relative_unit(first,1/a));
  check_value(first_unit==a || first_unit==-a || first_unit==1/a || first_unit==-1/a,"Lehmer primitive generator");
  my(eta=primitive_relative_unit(companion,-z));
  if(minpoly(eta)!=Q,eta=-eta);
  check_value(minpoly(eta)==Q,"positive companion generator polynomial");
  my(t=z^2+2, numerator=2*t^3+4*t^2-2*t-2);
  check_value(2+eta+1/eta==numerator,"squareclass numerator");
  my(trace=Mod(y,T));
  check_value(norm(2*trace^3+4*trace^2-2*trace-2)==32 && norm(trace+2)==1,"nonsquare norm");
  check_value(polsturm(T)==5 && polsturm(T,[-2,2])==4 && polsturm(T,[2,3])==1,"trace signature");
  check_value(polsturm(Q)==2 && polsturm(Q,[24,25])==1,"companion generator interval");
  my(lo=1176/1000,hi=1177/1000);
  check_value(polsturm(P)==2 && polsturm(P,[lo,hi])==1,"Lehmer root interval");
  check_value(hi^2<8/5 && lo^3>13/8 && (8/5)^2-8/5-1<0 && (13/8)^2-13/8-1>0,"powers below the golden ratio");
  my(previous=2,current=y);
  for(k=2,6,
    my(next_trace=y*current-previous);
    previous=current; current=next_trace;
    if(k%2==1,next);
    my(lifted=subst(P,x,-x^k),lift_trace=-subst(T,y,-current));
    check_value(lifted==x^(5*k)*subst(lift_trace,y,x+1/x),"negative-power lift trace polynomial");
    check_value(polisirreducible(lifted) && polisirreducible(lift_trace),"lifted unit and trace degrees");
    check_value(polsturm(lifted)==0 && polsturm(lift_trace)==4*k && polsturm(lift_trace,[-2,2])==4*k,"one, two and three noncompact factors");
  );
  print("Two relative unit groups certified. Companion in (24,25), transverse index 2. All five places and all 56 bounded trace vectors checked. Below phi: Lehmer and its square at the expanding place only.");
};
iferr(verify_spectrum(),err,print(err);quit(1));
