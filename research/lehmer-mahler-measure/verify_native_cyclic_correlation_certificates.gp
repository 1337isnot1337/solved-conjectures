\\ Checks over exact rational and polynomial rings. Run with gp -fq.
check(ok, msg) = if(!ok, error(msg));

fold_at(P, m) = lift(Mod(P, x^m-1));
block_of(P, q, j) = sum(k=0, q-1, polcoef(P, j*q+k)*x^k);

verify_blocks(P, q) = {
  my(n=poldegree(P), r=n\q+1, blocks, V, y, W, S, H, delta);
  blocks=vector(r, j, block_of(P,q,j-1))~;
  V=matrix(r,r,i,j,x^(-(i-1)*(j-1)));
  y=V*blocks;
  for(i=0,r-1,
    S=fold_at(P,q+i);
    W=(y[i+1]-S)/(x^(q+i)-1);
    H=x^(i*(r-1))*W;
    check(denominator(H)==1, "Laurent wrap lower limit");
    check(H==0 || poldegree(H)<i*(r-1), "Laurent wrap upper limit");
  );
  delta=prod(i=1,r,prod(j=i+1,r,x^(-(j-1))-x^(-(i-1))));
  check(matdet(V)==delta, "Vandermonde binomials");
  check(matadjoint(V)*y==delta*blocks, "block reconstruction");
  1
};

verify_projection(P, N) = {
  my(d=poldegree(P), s=N-d, A, gram, accum, rows, H, cofs, v);
  A=matrix(N,s,i,j,if(i<j || i>j+d,0,polcoef(P,i-j)));
  gram=mattranspose(A)*A;
  accum=matrix(N,N);
  for(mask=0,2^N-1,
    if(hammingweight(mask)!=s-1,next);
    rows=select(i->bittest(mask,i-1),[1..N]);
    H=vecextract(A,rows,[1..s]);
    cofs=vector(s,j,(-1)^j*matdet(vecextract(H,[1..s-1],select(k->k!=j,[1..s]))))~;
    v=A*cofs;
    accum+=v*mattranspose(v);
  );
  check(accum==A*matadjoint(gram)*mattranspose(A),"integral projection pool");
  check(trace(accum)==s*matdet(gram),"central trace");
  1
};

verify_native(P, q, expected) = {
  my(W=-x^(q-1)*P, vals, red=fold_at(W,q));
  \\ The expected list gives the value of -P(zeta)/zeta on primitive
  \\ roots of each divisor order, with explicit low-degree real examples.
  vals=divisors(q);
  check(#expected==#vals,"wrong number of divisor packets");
  for(i=1,#vals,
    check(lift(Mod(red-expected[i],polcyclo(vals[i])))==0,"native sample packet");
  );
  check(sum(i=1,#vals,eulerphi(vals[i])*expected[i])/q==polcoef(red,0),"native mean");
  1
};

run_all() = {
  my(nb=0,np=0,P);
  for(q=2,12,for(r=1,4,for(t=0,min(q-1,2),
    my(n=(r-1)*q+t);
    if(n<1,next);
    P=x^n+sum(k=0,n-1,((k^2+7*n*k+2*q)%13-6)*x^k);
    nb+=verify_blocks(P,q);
  )));
  for(s=1,4,for(d=1,5,
    P=x^d+sum(k=0,d-1,(3*k^2+s)%7*x^k);
    np+=verify_projection(P,s+d);
  ));
  verify_native(x^4-x^3-x^2-x+1,2,[1,3]);
  verify_native(x^6-x^5-x^3-x+1,4,[1,5,1]);
  print(nb," Laurent block reconstructions, ",np," integral projection pools and two native Salem samples passed")
};
run_all();
