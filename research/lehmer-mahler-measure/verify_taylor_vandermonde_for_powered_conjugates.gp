\\ Exact regression for the determinant before taking absolute values.
require(ok, msg) = if(!ok, error(msg));

test_basis(m, h, poly, center) = {
  my(nodes=vector(m,k,(2*k-3)/3 + I*((k+1)%4)));
  my(u=vector(m,k,(m-k)\h), rem=m%h);
  my(total=sum(k=1,m,u[k]));
  require(total==(m*(m-h)+rem*(h-rem))/(2*h), "staircase sum");
  my(change=matrix(m,m,k,j,(nodes[k]-center)^(j-1)*subst(poly,x,nodes[k])^u[j]));
  my(v=prod(k=1,m,prod(j=k+1,m,nodes[j]-nodes[k])));
  require(matdet(change)==v*subst(poly,x,center)^total,"shifted Taylor determinant")
};

checks() = {
  my(count=0);
  for(m=2,10, for(h=1,m-1,
    for(kind=1,3,
      my(poly=if(kind==1,x^h+I*x+2,if(kind==2,x,1)));
      test_basis(m,h,poly,-I/2);
      count++
    )
  ));
  for(t=1,8,
    my(p=x^(2*t)-x^t-1);
    require(polisirreducible(p),"unit radical");
    require(charpoly(Mod(x^t,p),'y)==('y^2-'y-1)^t,"equal powered fibers");
    require(poldegree(gcd(p,x^t-Mod('y,'y^2-'y-1)))==t,"erased single fiber")
  );
  print(count," Taylor/Vandermonde identities and eight exact power-fiber examples passed.")
};

checks();
