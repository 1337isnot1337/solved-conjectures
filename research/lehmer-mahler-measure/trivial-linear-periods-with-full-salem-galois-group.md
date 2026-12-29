# Trivial linear periods with the full Salem Galois group

There are Salem numbers of arbitrarily large degree $`n`$, bounded Mahler measure, and Galois group $`C_2\wr S_{n/2}`$ for which the companion automorphism has exactly one point fixed by its $`(n-3)`$rd and $`(n/2)`$th powers. Its group of points fixed by the $`n`$th power is cyclic of order $`n+7`$. For this same family, the logarithm of the count at period $`2(n-3)`$, divided by $`n`$, tends to $`\log 2`$.

In particular, a degree-independent exponential lower bound at any one of the particular periods $`n-3,n/2,n`$ fails even with the full signed permutation group. Existence of a suitable period chosen from an interval of length proportional to the degree remains at issue. The measures in this example tend to a Pisot number larger than one. Earlier exceptional-unit constructions give infinitely many Salem polynomials for various prescribed periods and degrees. Here both moving periods are trivial on the same bounded-measure sequence, with the full Galois group certified. [Zaimi, *On Salem numbers which are exceptional units*](https://arxiv.org/abs/2309.07723). [Zaimi, Part II](https://arxiv.org/abs/2402.07481).

## The polynomials

Let $`b>7`$ be a prime with $`b\equiv2\pmod {105}`$. There are infinitely many by Dirichlet's theorem. Set $`n=2b`$, $`m=n-3`$ and
```math
 F=X^4-X^3-1,\qquad F^*=X^4F(1/X)=1-X-X^4,\qquad
 G_m=X^m F+F^*,\qquad P_m=G_m/(X+1).
```
Then $`m`$ is odd and $`m\equiv1\pmod {105}`$. The polynomial $`G_m`$ is reciprocal of odd degree, so $`P_m`$ is a monic reciprocal integer polynomial of degree $`n`$ and constant coefficient one. Write $`P_m(X)=X^b T_m(X+X^{-1})`$, with $`T_m`$ monic integral of degree $`b`$.

The roots of $`F`$ consist of a positive root $`\beta>1`$, a root $`-\gamma\in(-1,0)`$ and a nonreal conjugate pair. Indeed $`F'=X^2(4X-3)`$ gives the two real roots. Since $`F(-1/\beta)=(\beta-\beta^3)/\beta^4<0`$, we have $`\beta\gamma>1`$. The conjugate pair has common modulus $`(\beta\gamma)^{-1/2}<1`$. By Kronecker's theorem $`F`$ is irreducible, since any monic factor missing $`\beta`$ would have all roots strictly inside the disk and nonzero integer constant. Thus $`\beta`$ is a Pisot number, approximately $`1.380277569`$.

On the unit circle $`X^m F/F^*`$ maps the circle into itself and has winding number $`m+3-1=m+2`$ by the argument principle. Lifting its argument around one circuit gives at least $`m+2`$ distinct preimages of $`-1`$. Also $`G_m(1)=-2`$ and $`G_m`$ is monic, giving a real root $`\lambda_m>1`$ and its reciprocal. These account for the full degree, so all roots are simple and just that positive reciprocal pair is off the circle. On a small closed disk about $`\beta`$ lying outside the unit circle, $`X^{-m}G_m`$ converges uniformly to $`F`$. The unique exterior root therefore tends to $`\beta`$. [Salem–Boyd construction](https://www.math.fsu.edu/~hironaka/papers/SalemBoyd.pdf).

## The cyclotomic check

A root of unity of order $`q`$ in $`G_m`$ satisfies $`\varphi(q)\le4\sqrt q+4`$. To see this, write $`Q=\lceil\sqrt{q/4}\rceil`$. Pigeonholing the $`Q+1`$ residues $`0,m,\ldots,Qm`$ in $`Q`$ equal intervals gives $`1\le j\le Q`$ and an integer $`r\equiv mj\pmod q`$ with $`|r|\le q/Q`$. At the candidate root, $`X^rF^j=(-F^*)^j`$. Clearing a negative power yields a nonzero polynomial of degree at most $`4j+|r|`$. Indeed $`F`$ and $`F^*`$ are coprime because $`F+F^*=-X(1+X^2)`$ and $`F`$ vanishes at none of $`0,\pm i`$. Divisibility by $`\Phi_q`$ proves the bound. [General cyclotomic-order estimate](short-period-groups-of-salem-automorphisms.md).

Prime-power multiplicativity gives $`\varphi(q)\ge(2/6^{3/4})q^{3/4}`$, since $`p-1\ge p^{3/4}`$ for primes $`p\ge5`$. At $`q=10000`$ this lower bound already exceeds $`4\sqrt q+4`$, and after division by $`\sqrt q`$ the lower bound increases and the upper bound decreases. Only 86 orders below 10000 satisfy the degree test. In $`\mathbb Z[X]/(\Phi_q)`$ start at $`F`$ and multiply by $`X`$ for $`q`$ consecutive residues, testing equality to $`-F^*`$. The complete list of matches is
```math
 (q,m\bmod q)=(2,1),(4,0),(6,5),(14,11),(24,17).
```
The [standard-library exact checker](verify_quartic_salem_periods.py) reconstructs the cyclotomic polynomials by monic division and verifies this list. Our congruences leave just $`q=2`$. A monic irreducible factor of $`G_m`$ missing its exterior root must be cyclotomic by Kronecker's theorem. Consequently $`P_m`$ is the minimal polynomial of the Salem number $`\lambda_m`$, and $`T_m`$ is irreducible since the Galois group acts transitively on its inverse pairs.

## The trace inertia at five

The ramification calculation works uniformly in $`m`$. Define
```math
 D_m=mFF^*+X(F'F^*-F(F^*)'),\qquad
 F^*G_m'-(F^*)'G_m=X^{m-1}D_m .
```
At five $`F,F^*`$ remain coprime by the same test at $`0,\pm i`$. As $`m\equiv1\pmod5`$,
```math
 D_m\equiv-(X-1)^6(X^2+X+1)\pmod5.
```
The root $`1`$ does not occur in $`G_m`$. For any complex primitive cube root $`\zeta`$ one has $`G_m(\zeta)=G_1(\zeta)`$ and $`\zeta^b=\zeta^2`$, since $`m\equiv1\pmod6`$ and $`b\equiv2\pmod3`$. A direct expansion gives $`T_1(t)=t^2-3t+1`$, where here the subscript 1 means using exponent $`m=1`$, and hence $`T_m(-1)=5`$ exactly. Both cube roots of order three in characteristic five are therefore roots of $`G_m`$ as well. The derivative identity makes each a double root and excludes multiplicity three or higher because each is simple in $`D_m`$. All remaining roots are simple. The endpoints $`P_m(1)=-1`$ and $`P_m(-1)=G_m'(-1)=m+10`$ are nonzero modulo five. The map $`X\mapsto X+X^{-1}`$ is unramified away from $`\pm1`$. Thus $`-1`$ is the unique double root of $`T_m`$ modulo five and all other roots are simple.

Over $`\mathbb Z_5`$, Hensel factorization splits off a monic quadratic $`Q_5\equiv(t+1)^2\pmod5`$ with complementary factor having separable reduction and unit value at $`-1`$. Since $`T_m(-1)=5`$, the translated quadratic $`Q_5(y-1)`$ is Eisenstein at five. Its roots are interchanged by inertia, while the remaining roots lie in an unramified extension. Thus inertia supplies a single transposition on the trace roots. Irreducibility in prime degree $`b`$ gives a primitive action. The graph whose edges are the conjugates of this transposition is connected by primitivity, and its edge transpositions generate $`S_b`$. In particular the unique quadratic subfield of the trace splitting field is ramified at five.

Complex conjugation flips all inverse pairs except the positive real pair. Its conjugates omit each pair in turn, so their pairwise products generate all even sign changes. In the full splitting field set $`u_i`$ to be one root from each inverse pair. Then
```math
 \left(\prod_i (u_i-u_i^{-1})\right)^2=T_m(2)T_m(-2)=m+10.
```
Here $`b`$ is odd and the endpoint values above give the last equality. This integer is $`2\bmod 3`$, so it is not a square. The quadratic field it defines is unramified at five and therefore is outside the trace splitting field. If every sign change in the kernel were even, the displayed product would belong to that trace splitting field. Thus the kernel also contains an odd sign change. Together with the trace action this gives the entire $`C_2\wr S_b`$. [Salem sign kernel, Christopoulos and McKee](https://pure.royalholloway.ac.uk/ws/files/4543610/SalemGaloispsp.pdf).

## The fixed groups

Write $`R_s=|\mathop{\mathrm{Res}}(P_m,X^s-1)|`$. For the integral companion matrix $`A_m`$, this is the order of the group fixed by $`A_m^s`$ on the torus. Its invariant factors agree with those of $`\mathbb Z[X]/(P_m,X^s-1)`$ by the companion presentation and Smith normal form. All counts are finite since $`P_m`$ has no torsion root.

For $`s\mid m`$ and $`\zeta^s=1`$,
```math
 P_m(\zeta)=-\zeta\frac{1+\zeta^2}{1+\zeta}.
```
The denominator is nonzero since $`s`$ is odd. Squaring permutes the $`s`$th roots, so $`R_s=1`$.

For $`s\mid n`$ use $`F+X^3F^*=-(1+X^7)`$. At $`\zeta^s=1`$ other than $`-1`$ one gets
```math
 P_m(\zeta)=-\zeta^{-3}\frac{1+\zeta^7}{1+\zeta}.
```
Raising to the seventh power permutes the $`s`$th roots, including the subset omitting $`-1`$, since $`\gcd(7,n)=1`$. Thus $`R_s=1`$ for odd $`s\mid n`$. For even $`s\mid n`$ the remaining factor is $`P_m(-1)=n+7`$, so $`R_s=n+7`$. For every prime $`p\mid n+7`$ we have $`p\nmid n`$, and all $`s`$th roots in characteristic $`p`$ are distinct. The same seventh-power permutation proves that $`-1`$ is the only common root modulo $`p`$. Thus $`\gcd(P_m,X^s-1)`$ has degree one modulo each prime divisor of the count. Each primary part of the integral fixed group is cyclic, and so is the whole group.

Finally $`F-F^*=(X^2-1)(2X^2-X+2)`$ has Mahler measure two, while $`M(F+F^*)=1`$. The [doubled-period resultant formula](short-period-groups-of-salem-automorphisms.md#a-prescribed-period-for-every-fixed-nonreciprocal-pisot-seed) for the noncyclotomic part of a fixed Salem–Boyd sequence gives $`\log R_{2m}=m\log2+O(\log(2m))`$. Thus the neighboring trivial and polynomial counts coexist with an exponential count at a different linear period.
