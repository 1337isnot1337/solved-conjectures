\\ Exact comparison of Salem moment prefixes with finite-order spectra.
require(test, msg) = if(!test, error(msg));

tracepol(P) = {
  my(n = poldegree(P)\2, older = 2, current = x, answer = polcoef(P,n));
  for(j=1,n,
    answer += polcoef(P,n+j)*current;
    [older,current] = [current,x*current-older];
  );
  answer
};

\\ Add all factors of X^length-1 to the exponent vector; signs encode deletion.
addcycle(exponents, length, copies) = {
  fordiv(length,q, exponents[q] += copies);
  exponents
};

\\ Return zero unless there is room for a large prime and the endpoint adjustment.
compactmodel(P,K) = {
  my(degree = poldegree(P), initial = polsym(P,K), exponents = vector(degree));
  my(used = 0, positive = 0, negative = 0);
  for(m=1,K,
    my(total = sumdiv(m,j,moebius(m/j)*initial[j+1]));
    require(total%m==0, "Dold divisibility");
    my(a = total/m);
    if(a>=0,
      used += m*a;
      if(used>degree, return(0));
      exponents = addcycle(exponents,m,a);
      positive += a;
    ,
      my(longer = m*(K\m+1));
      used += (-a)*(longer-m);
      if(used>degree || longer>degree, return(0));
      exponents = addcycle(exponents,longer,-a);
      exponents = addcycle(exponents,m,a);
      negative -= a;
    );
  );
  my(room = degree-used, q = nextprime(max(K+2,ceil(room/8))));
  if(q>room/3 || q<2*K+3, return(0));
  exponents = addcycle(exponents,q,1);
  room -= q;
  my(adjusted = exponents[2]%2, even = 2*(K\2+1));
  if(adjusted,
    if(room<even, return(0));
    exponents = addcycle(exponents,even,1);
    room -= even;
  );
  if(room%2,
    if(room<=K, return(0));
    exponents = addcycle(exponents,room,1);
  ,
    my(first = 2*((K+1)\2)+1);
    if(room-first<=K, return(0));
    exponents = addcycle(exponents,first,1);
    exponents = addcycle(exponents,room-first,1);
  );
  require(vecmin(exponents)>=0 && exponents[q]>0, "cyclotomic factors");
  require(exponents[1]%2==0 && exponents[2]%2==0, "endpoint multiplicities");
  my(model = prod(m=1,degree,polcyclo(m)^exponents[m]));
  require(poldegree(model)==degree, "degree");
  require(polsym(model,K)==initial,"Newton sums");
  for(i=0,K, require(polcoef(model,degree-i)==polcoef(P,degree-i),"coefficients"));
  [model,positive,negative,adjusted,q]
};

monomialgram(Q,rank) = {
  my(moments = polsym(Q,2*rank-2));
  matrix(rank,rank,i,j,moments[i+j-1])
};

\\ Evaluate the intrinsic signed trace twice, once in each polynomial basis.
signedtrace(P,Q) = {
  my(lo=132/100, hi=133/100, n=poldegree(Q), m=1, width=5);
  require(subst(P,x,lo)<0 && subst(P,x,hi)>0,"exterior root bracket");
  require(ceil(1/(1-1/lo))==width && ceil(1/(1-1/hi))==width,"window width");
  while(lo^(2*m)<16*n*(1-1/hi),m++);
  my(moments=polsym(P,2*m), low=m-width+1);
  my(value=sum(i=low,m,sum(j=low,m,moments[abs(i-j)+1]-moments[i+j+1])));
  my(test=sum(j=low,m,polchebyshev(j-1,2,x/2)), shifted=(4-x^2)*test^2);
  my(tmoments=polsym(Q,poldegree(shifted)));
  require(value==sum(i=0,poldegree(shifted),polcoef(shifted,i)*tmoments[i+1]) && value<0,"negative native trace");
  require((x-1)*x^m*sum(j=low,m,x^j-x^(-j))==(x^width-1)*(x^(2*m-width+1)-1),"four monomials");
  print("sine-basis witness at m=",m,", width=",width,", trace=",value);
};

checkfixture(h) = {
  my(f = x^3-x-1, reverse = 1-x^2-x^3, P = (x^h*f-reverse)/(x-1));
  require(polisirreducible(P),"native irreducibility");
  my(Q = tracepol(P), n=poldegree(Q));
  require(polsturm(Q,[-2,2])==n-1 && subst(Q,x,2)<0, "Salem signature");
  my(replays=0, corrections=0, flips=0, longest=0, hasneg=0);
  for(K=1,36,
    my(record = compactmodel(P,K));
    if(type(record)=="t_VEC",
      my(T = tracepol(record[1]), rank=K\2+1);
      my(nativegram=monomialgram(Q,rank), modelgram=monomialgram(T,rank));
      require(nativegram==modelgram && matdet(modelgram)>0,"full trace Gram");
      require(matsnf(nativegram)==matsnf(modelgram),"integral Smith data");
      replays++; longest=K; corrections+=record[3]; flips+=record[4];
    );
    my(s=polsym(P,K), toeplitz=matrix(K+1,K+1,i,j,s[abs(i-j)+1]));
    if(qfsign(toeplitz)[2]>0 && !hasneg, hasneg=K);
  );
  require(replays>0 && hasneg>longest, "separated finite certificates");
  signedtrace(P,Q);
  print("degree ",2*n,": ",replays," exact prefixes through ",longest,", negative cycles ",corrections,", parity repairs ",flips,", first negative Toeplitz at ",hasneg);
  [corrections,flips]
};

r1=checkfixture(98);
r2=checkfixture(128);
require(r1[1]+r2[1]>0 && r1[2]+r2[2]>0,"negative corrections and endpoint repairs");
