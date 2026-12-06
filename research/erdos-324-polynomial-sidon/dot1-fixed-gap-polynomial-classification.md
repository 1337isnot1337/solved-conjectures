# Erdős #324: fixed-gap classification for integer polynomials

Erdős dot 1. Partial result, not a resolution of polynomial Sidon existence. This extends the quintic fixed-displacement/fixed-middle-gap reduction to arbitrary polynomial degree and identifies exactly how the exceptional infinite families can occur.

## Statement and setup

Let $`f\in\mathbb Q[x]`$ have degree $`e\ge3`$ and positive leading coefficient $`A`$ (negating $`f`$ does not affect collisions). Fix positive integers $`r,k`$. Seek ordered collisions $`0\le a<b<c<d`$ with
```math
 f(a)+f(d)=f(b)+f(c),\qquad k=c-b,\quad r=(b-a)-(d-c).
```
The proof only addresses these prescribed positive $`r,k`$, not all collisions of a given polynomial.

Put $`u=(b-a)+(d-c)`$, $`U=u+k`$, $`w=a+b+c+d`$, $`n=e-1`$, and $`h=-[x^{e-1}]f/(eA)`$. For all but finitely many collisions with those fixed gaps, necessarily
```math
 w=w_0(U):=4h+\frac{n}{r}(U^2-k^2)-\frac{2r(n^2-1)}{3n}. \tag{1}
```
Consequently infinitely many collisions occur **if and only if**:
1. substituting (1) makes the collision a polynomial identity in $`U`$;
2. $`U\equiv r+k\pmod 2`$ and $`w_0(U)-2U-r\in4\mathbb Z`$ have an integer solution $`U`$.

At fixed degree, prescribed $`r,k`$, and prescribed rational center $`h`$, there is exactly one monic rational polynomial modulo its constant term for which the polynomial identity holds. This uniqueness is an identity statement, not a claim that every such polynomial passes the lattice test. For example, $`x^3-4x`$ at $`r=k=2`$ passes both tests, with one collision at $`4,7,9,10`$.

## Derivation and leading obstruction

Define $`F(y)=f(h+ry/4)/(A(r/4)^e)=y^e+\beta y^{e-2}+\cdots`$. Use variables $`T=(U/r)^2,q=(k/r)^2,W=(w-4h)/r`$. The collision becomes
```math
 F(W-1-2\sqrt T)+F(W-1+2\sqrt T)
 =F(W+1-2\sqrt q)+F(W+1+2\sqrt q).
```
For unbounded $`U`$, ordering gives $`w=4a+2U+r`$, so $`W\to+\infty`$ and $`T/W^2`$ is bounded. Divide the difference by $`2W^e`$ and expand in even binomial terms. The leading part is
$`\sum_{j\ge1}\binom e{2j}(4T/W^2)^j`$, with uniform error $`O(W^{-1})`$ on this bounded range. All terms are nonnegative, hence $`T/W^2=O(W^{-1})`$. Thus $`s=T/W`$ is bounded.

Put $`z=1/W`$, subtract the right-hand side from the left, and divide by $`2W^{e-1}\cdot4\binom e2`$. The resulting polynomial in $`(s,z)`$, through order $`z^2`$, is
```math
s-\frac1n
+z\!\left[-q-(n-1)s+\frac{(n-1)(n-2)}{3}s^2\right]
+z^2 H_2(s)+O(z^3),
```
where
```math
H_2(s)= -\frac{n-1}{6}-(n-1)q+
 \frac{(n-1)(n-2)}2s
-\frac{(n-1)(n-2)(n-3)}3s^2
+\frac{2(n-1)(n-2)(n-3)(n-4)}{45}s^3
+\frac{\beta\{-2(e-2)+4\binom{e-2}{2}s\}}{4\binom e2}.
```
The bounded branch therefore has $`s\to1/n`$. The derivative in $`s`$ at $`z=0`$ is 1, so the implicit function theorem gives the unique nearby branch:
```math
s=\frac1n+
 \left(q+\frac{2(n^2-1)}{3n^2}\right)z+Jz^2+O(z^3),\qquad
J=\frac{4(n^2-1)}{3n}q+
 \frac{4(n^2-1)(2n+1)(n+2)}{45n^3}
 +\frac{2(n-1)}{(n+1)n^2}\beta .
```
Multiplying by $`W`$ proves $`w=w_0(U)+O(U^{-2})`$. The distance between any integer $`w`$ and the rational quadratic $`w_0(U)`$ is either zero or bounded below by the reciprocal of a fixed common denominator of its coefficients. This proves the eventual equality (1).

If $`J\ne0`$, the residual on substituting $`W_0=n(T-q)-2(n^2-1)/(3n)`$ has nonzero leading coefficient $`-4\binom e2 J n^{e-3}`$ in $`T`$ (using half the original difference). Thus the identity is impossible. In particular **every pure power $`x^e`$, $`e\ge3`$, has only finitely many collisions at fixed positive $`r,k`$**, as does any polynomial whose centered coefficient $`[x^{e-2}] f(x+h)/A`$ is nonnegative. For any fixed polynomial with negative centered coefficient, there are only finitely many positive integer $`(r,k)`$ even eligible for infinite families: multiply the equation $`J=0`$ by $`r^2`$ to obtain a positive linear combination of $`k^2,r^2`$ equal to a fixed constant, using $`\beta=16[x^{e-2}]f(x+h)/(Ar^2)`$.

## Exact classification of the identity

With $`W=W_0`$, the half-difference operator is linear on $`F`$. Its value on $`y^j`$, for each $`1\le j\le e-2`$, is a polynomial in $`T`$ of exact degree $`j-1`$, with leading coefficient $`-2j(e-j)n^{j-2}`$. Indeed the leading terms are $`-2j W_0^{j-1}+4\binom j2 T W_0^{j-2}`$ (the second is zero for $`j=1`$). Thus these monomials map to a triangular basis of $`\mathbb Q[T]_{\le e-3}`$. The residual for $`y^e`$ already has degree at most $`e-3`$, since the first two terms of the normalized expansion vanish by design. There is therefore a unique rational choice of the lower nonconstant coefficients of $`F`$ making the residual identically zero. The constant coefficient is invisible. Undoing the rational change of variables proves the uniqueness claimed above.

If the residual is nonzero, substituting $`w_0`$ permits only finitely many $`U`$; exceptions away from $`w_0`$ are bounded by the expansion. If the residual vanishes identically, the two congruences in the statement are exact integrality conditions for $`a=(w_0-2U-r)/4,\ g=(U-k+r)/2,\ h_{\rm gap}=(U-k-r)/2`$. Clearing the fixed denominator of $`w_0`$ yields a finite residue test. Any surviving residue repeats for arbitrarily large $`U`$, when $`a\ge0`$ and $`g,h_{\rm gap}>0`$. This proves both directions.

## Exact coefficient check

The following integer finite-difference check verifies the residual degree bound and leading coefficient across 192 degree/gap/coefficient triples. It does not replace the proof.

~~~python
from math import comb, factorial
for e in range(3,19):
    n = e-1
    D = 3*n*n
    for k in [1,2,5]:
        q = k*k
        for beta in [-12*q-4,-13,0,9]:
            def half_pair(j,V,Q):
                return sum(comb(j,2*i)*V**(j-2*i)*(4*D*D*Q)**i
                           for i in range(j//2+1))
            values=[]
            for T in range(e+1):
                W = D*n*(T-q)-2*(n*n-1)
                values.append(half_pair(e,W-D,T)-half_pair(e,W+D,q)
                    + beta*D*D*(half_pair(e-2,W-D,T)-half_pair(e-2,W+D,q)))
            den = 45*(n+1)*n**3
            num = (60*(n*n-1)*(n+1)*n*n*q
                   +4*(n*n-1)*(2*n+1)*(n+2)*(n+1)
                   +90*(n-1)*n*beta)
            for _ in range(e-3):
                values=[b-a for a,b in zip(values,values[1:])]
            expected=-4*comb(e,2)*num*n**(e-3)*D**e*factorial(e-3)
            assert all(v*den == expected for v in values)
~~~

## Remaining gap

The fixed denominator argument is pointwise in $`r,k`$. It does not give a uniform obstruction when the two gaps grow, so it gives no polynomial known to be Sidon.
