\\ Exact cyclic Gram matrices for the two kinds of norm-two dual normal.
check(ok, msg) = if(!ok, error(msg));
S = x^4-x^3-x^2-x+1;
X = Mod(x,S);
T = X+1/X;
a = 1-2*T;
v0 = (X-1/X)*(T+2);
F(j) = trace(-a*v0^2*X^j);
check([F(0),F(1),F(2)] == [182,195,286], "source signs");
G = matrix(4,4,i,j,F(abs(i-j)));
B = matrix(4,6,i,j,polcoef(lift(X^(j-1)),i-1));
one = vector(6,j,1)~;
signs = vector(6,j,(-1)^(j-1))~;
V = Mod(x,S*(x^2-1));
g = matrix(6,6,i,j,polcoef(lift(V^j),i-1));
cyclic_order(A,w) = denominator(vector(6,j,w~*A*g^(j-1)*w));
gram(m,k) = m^2*k*(B~*G*B)+(1+m^2*k*(F(1)-F(0)))/2*(signs*signs~-one*one~)-m^2*k*F(0)*one*one~;

f = [1,0,-2,0,1,0]~;
s0 = f~*B~*G*B*f;
check(s0 == 338, "positive source norm");
{
for(m=2,9,
  A = gram(m,2*s0);
  w = f/(m*s0);
  check(denominator(A) == 1 && A[1,1] == 0 && A[1,2] == -1, "cusp pair");
  check(w~*A*w == 2 && denominator(w) == m*s0, "imprimitive normal and class");
  check(denominator(A*w/(2*m)) == 1, "dual divisibility");
  check(g~*A*g == A && cyclic_order(A,w) == 13, "fixed cyclic denominator");
);
}

rawp = vector(4,j,trace(a*v0*X^(j-1)))~;
p = rawp/content(rawp);
b = 2*vector(4,j,trace(-a*(X-1/X)*v0*X^(j-1)))~;
c = (b~*G^-1*b)/2;
check(content(p) == 1 && p~*G^-1*p == 0 && b~*G^-1*p == 0 && c == 52, "null covector and perpendicular");
{
for(multiple=1,7,
  m = 26*multiple;
  A = gram(m,c);
  ell = B~*(m*b+p);
  w = A^-1*ell;
  check(content(ell) == 1 && denominator(ell) == 1, "primitive dual covector");
  check(w~*A*w == 2 && one~*w == 0 && signs~*w == 0, "pure-source norm two");
  check(denominator(w) % (m^2) == 0, "quadratic class-order divisibility");
  check(cyclic_order(A,w) == 676*m^2 && denominator(w) == 6084*m^2, "primitive cyclic and class orders");
);
}
print("Norm two, cusp pairing, exact linear orders and primitive quadratic divisibility verified.");
