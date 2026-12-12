# Binary growth when two powers hit a plane curve

Fix $`C,\kappa>0`$, let $`n=\lceil C\ln p\rceil`$, and suppose $`x\in\mathbb F_p^\times`$ has multiplicative order $`q\ge\kappa n`$. Write $`E=-\ln\max_y\Pr(\sum_{0\le i<n}\xi_i x^i=y)`$ for independent fair bits $`\xi_i`$. At **every sufficiently large prime**, a relation such as

```math
                   x^a=1+x^b+x^{2b}-x^{3b}+x^{4b},\qquad 1\le a,b\le n
```

already implies $`E\gg_{C,\kappa}n`$ and hence exponentially many ordinary binary sums. The coefficients, the exponents and even the number of equations may vary in the following test.

Take a nonempty finite family of nonzero integer Laurent polynomials $`F_j(U,V)`$ all vanishing modulo $`p`$ at $`(x^a,x^b)`$, where $`a,b\ge1`$. Let $`D\ge1`$ bound their degrees in each variable after removing Laurent monomials. Put $`W=\max(2,\max_j\|F_j\|_1)`$ and let $`S`$ be the maximum, over the individual supports, of the difference between the largest and smallest projected exponents $`ai+bj`$. Write $`S_+=\max(1,S)`$. Call a rational Laurent irreducible *reciprocal* if simultaneous inversion $`(U,V)\mapsto(U^{-1},V^{-1})`$ takes it to a Laurent unit times itself. A factor is marked if its primitive integral representative vanishes at $`(x^a,x^b)`$ modulo $`p`$. Monomials are units throughout. Set $`g(D)=(\ln\ln(16+D)/\ln(16+D))^3`$.

If the family has **no common marked reciprocal irreducible factor whose complex zero set meets the punctured open bidisk** $`0<|U|,|V|<1`$, then

```math
 \frac E n\ \gg_{C,\kappa}
 \min\left\{g(D),\frac n{S_+},
                \frac{\ln(2+\ln W)}{\ln(2W)}\right\}.                  \tag{1}
```

For fixed $`D,W`$ this gives a uniform positive growth rate whenever $`S=O(n)`$. The condition can be checked by factoring the common divisor over $`\mathbb Q`$ and testing its reciprocal factors at the specified point. Absence of any common marked reciprocal factor already suffices.

## A reciprocal point on all the equations

If $`E/n`$ is below a sufficiently small constant, the observed-atom lift gives a marked algebraic unit $`\alpha`$ of degree $`d`$ with logarithmic Mahler measure $`H`$ such that

```math
 H\ll_C E/n,\qquad d\ll_C E/\ln(2+n/E).                                 \tag{2}
```

The cyclotomic case of the lift would give $`E\gg_C\min(q,n)\gg_{C,\kappa}n`$. We can also assume $`H`$ is below the logarithm of the plastic number, so Smyth's theorem makes $`\alpha^{-1}`$ a conjugate of $`\alpha`$. [Observed-atom lift, including its cyclotomic case](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom). [Smyth's nonreciprocal measure theorem](https://doi.org/10.1112/blms/3.2.169).

First suppose all the equations vanish at the algebraic point $`z=(\alpha^a,\alpha^b)`$. For each equation choose one rational irreducible Laurent factor through $`z`$. Every chosen factor also vanishes at $`z^{-1}`$ by conjugacy. If two chosen factors are nonassociate, or one is nonassociate to its inverse, then two nonassociate rational irreducibles of bidegrees at most $`(D,D)`$ vanish at $`z`$. They share no geometric component, since the absolute factors of each rational irreducible form a single Galois orbit. Clearing Laurent monomials gives two ordinary polynomials of total degrees at most $`2D`$ with no common component. Bézout's theorem bounds the number of their torus intersection points by $`4D^2`$. All conjugates of $`z`$ occur in that intersection. In particular $`L=\mathbb Q(\alpha^a)`$ has degree at most $`4D^2`$.

For $`K=\mathbb Q(\alpha)`$ and $`e=[K:L]`$, the unit $`\eta=N_{K/L}\alpha`$ satisfies $`\eta^a=(\alpha^a)^e`$. Hence it is nontorsion and has absolute logarithmic height $`h(\eta)=e h(\alpha)`$. Its logarithmic Mahler measure is at most $`[L:\mathbb Q]h(\eta)=H`$. Dobrowolski's theorem at degree at most $`4D^2`$ gives $`H\gg g(D)`$, with bounded degrees covered by Northcott's theorem. This step is uniform in $`a,b`$ and their gcd. If neither of the two intersections above occurs, every chosen factor is the same reciprocal factor. It is marked since evaluation on $`\mathbb Z[\alpha]`$ sends $`\alpha`$ to $`x`$, including on negative powers because $`\alpha`$ is a unit. A nontorsion algebraic unit has a conjugate of modulus strictly below one, by Kronecker's theorem and the product of the conjugate moduli. At that embedding the same rational factor vanishes in the punctured open bidisk, because both powers are positive. This contradicts the hypothesis of (1). [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

It remains to handle an equation with nonzero algebraic value. Specialize that equation at $`(T^a,T^b)`$ and shift by a monomial to obtain an integer polynomial $`G`$ of degree at most $`S`$ and one-norm at most $`W`$. Its nonzero norm at $`\alpha`$ is divisible by $`p`$, by the marking. Multiplication over all conjugates gives $`\ln p\le d\ln W+SH`$. Substituting (2), with $`u=E/n`$, shows that either $`u\gg_C n/S_+`$ or $`u\ln W/\ln(2+1/u)\gg_C1`$. The latter gives $`u\gg_C\ln(2+\ln W)/\ln(2W)`$ by monotonicity. This proves (1).

## Polynomial and fractional linear returns

Suppose $`x^a=f(x^b)`$ for a nonzero rational Laurent polynomial $`f`$. Clear its coefficient denominators in the graph equation $`V=f(U)`$, interchanging $`a,b`$ when using (1). This graph is irreducible. It is reciprocal precisely when $`f(U)f(U^{-1})=1`$, which forces $`f=\pm U^j`$ by the units of the Laurent polynomial ring. In that case any specialization other than a formal identity implies $`q\mid 2|a-jb|`$ with $`a-jb\ne0`$. The all-prime order estimate gives $`E/n\gg_{C,\kappa}\min(1,n/|a-jb|)`$. Thus **every bounded-degree, bounded-coefficient Laurent polynomial return at $`a,b=O(n)`$ forces exponential ordinary growth**, except a formal identity. The same holds for every genuine rational trinomial return after dividing by a monomial and solving for its highest power. In this last assertion the exponents may be of order $`n`$, and the graph is simply an affine line with rational coefficients. For growing coefficients retain the last term of (1), with $`W`$ measured after clearing denominators. [The all-prime order estimate (1)](binary-growth-from-the-order-or-a-moving-rational-return.md).

For $`f(U)=(AU+B)/(CU+D_0)`$ with coprime integer matrix entries and nonzero determinant, the graph on the torus is irreducible. For a return as a function take $`Cx^b+D_0\ne0`$ modulo $`p`$. Inversion preserves the graph exactly when the matrix commutes projectively with the swap matrix. Equating the four entries and squaring the swap shows that the scalar of commutation is $`\pm1`$. The matrix must then have the form

```math
                     \begin{pmatrix} A&B\\ \epsilon B&\epsilon A\end{pmatrix},
                     \qquad \epsilon\in\{-1,1\}.                       \tag{3}
```

If the matrix is integral unimodular, $`|A^2-B^2|=1`$ in (3), forcing $`A=0`$ or $`B=0`$. The resulting functions are precisely $`\pm U`$ and $`\pm U^{-1}`$, already handled by the order estimate. This proves the same conclusion for **all bounded unimodular fractional linear returns**, including their reciprocal cases. In general a matrix with even determinant indivisible by eight cannot occur in (3), since coprime $`A,B`$ are either of opposite parity or both odd. Nonunimodular maps in (3) can have $`AB\ne0`$. When $`|A|<|B|`$, the identity $`|AU+B|^2-|BU+A|^2=(A^2-B^2)(|U|^2-1)`$ shows that the graph misses the open bidisk. Thus (1) forces exponential growth in this orientation as well. The same argument applies to every rational graph for which $`1/f`$ is a nonconstant finite Blaschke product, since each factor has modulus strictly below one in the disk. For example $`x^a=(x^b+2)/(2x^b+1)`$ forces exponential growth at bounded logarithmic exponents. The reversed function $`(2U+1)/(U+2)`$ maps the disk into itself and gives a reciprocal quadrinomial after substitution. Equation (1) provides no uniform gap for that family from this single equation.

More generally any nonzero single-stride polynomial relation $`G(x^a)=0`$ with degree $`m\ge1`$ and one-norm $`W\ge2`$ obeys
```math
 \frac E n\gg_{C,\kappa}\min\left\{g(m),\frac n{am},
                           \frac{\ln(2+\ln W)}{\ln(2W)}\right\}.       \tag{4}
```

Indeed a native equality would give $`[\mathbb Q(\alpha^a):\mathbb Q]\le m`$ directly. Apply the same relative norm argument, or the norm of $`G(\alpha^a)`$ in the other case. For a signed collision of width $`m+1`$ the coefficient term exceeds a constant times $`g(m)`$, since $`W\le m+1`$. Thus a single observed collision anywhere on an arithmetic progression with $`am=O(n)`$ gives $`E\gg_{C,\kappa}ng(m)`$, regardless of the stride. This improves the logarithmic factor over using the physical span in Dobrowolski's bound whenever $`g(m)/g(n)\to\infty`$.

## A polynomial horizon outside a power-saving set of primes

Fix $`D`$, $`\tau>0`$, $`\omega\ge0`$ and $`\omega+3\tau<1`$. On each dyad $`X<p\le2X`$ prescribe at most $`X^{\omega+o(1)}`$ families of bidegree at most $`(D,D)`$ with integer coefficients bounded in modulus by $`X^{O(1)}`$. Put $`K=\lfloor X^\tau\rfloor`$. For each sufficiently small **fixed** $`u>0`$, all eligible marks with $`E\le un`$ satisfy the following, outside at most

```math
               X^{\omega+3\tau+\gamma_C(u)+o(1)}\quad\text{primes},
               \qquad \gamma_C(u)\ll_C u^2/\ln(2+1/u).                 \tag{5}
```

For every $`1\le a,b\le K`$, every prescribed family vanishing at $`(x^a,x^b)`$ has a common marked reciprocal factor whose complex zero set meets the punctured open bidisk. In particular choosing $`u`$ small enough gives a power-saving exceptional set for any $`\tau<1/3`$ and one fixed family. At all other primes a hit failing the factor test gives $`E>un`$. Thresholds in $`u`$ may depend on $`C,\kappa,D`$ and on the margin $`1-\omega-3\tau`$.

Indeed (2) gives degree $`O_C(un/\ln(2+1/u))`$ and logarithmic measure at most $`H_0=O_C(u)`$ for every marked polynomial in the dyad. Below the logarithm of the plastic number, the Dubickas–Konyagin counting theorem bounds the number of monic irreducibles through degree $`d`$ and fixed measure cap $`e^{H_0}`$ by $`\exp((1/2+o_{H_0}(1))d H_0)`$ as $`d\to\infty`$. This gives at most $`X^{\gamma_C(u)+o(1)}`$ polynomials. [Dubickas and Konyagin, theorem (ii)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=3).

Fix one root of each candidate, a prescribed family, and $`a,b\le K`$. Take $`u`$ small enough that $`H`$ is below the bound from the intersection argument for this $`D`$. If all native values vanish, that argument gives a common factor marked at every reduction of this root, with no prime to discard. Otherwise choose just one equation with nonzero native value. Its shifted specialization has log absolute norm at most $`d\ln W+2DKH=O(\ln^2 X+K)`$. Each prime at which the whole family vanishes divides this single integer. Summing its prime-divisor bound over the $`K^2`$ exponent pairs, the menus and the candidate list proves (5). Thus the number of rows inside one family does not multiply the exceptional count.

For the nontautological signed monomial returns among the polynomial or unimodular examples one may enforce the same exponential conclusion through this horizon. Each gives $`q\ll_D K`$, and the primes with such an order at a slow candidate divide one of the nonzero norms of $`\alpha^j-1`$ for $`j\ll_D K`$. Their total log norm per candidate is $`O_D(dK+HK^2)`$, already covered by (5). The argument excludes the indicated curve hits and leaves open the uniform growth question at marks without a hit.

## A bound that also applies to reciprocal curves

Let $`F`$ be any fixed nonzero integer Laurent polynomial. Write $`K=\max(a,b)`$ and suppose $`F(T^a,T^b)`$ is a nonzero Laurent polynomial. For every eligible hit $`F(x^a,x^b)=0`$, put $`u=E/n`$ and $`v=K g(n)/n`$. Then
```math
             u\gg_{C,\kappa,F}\min\{1,n/K,v\ln(2+1/v)\}.               \tag{6}
```
There are at least $`e^E`$ ordinary binary sums, since each has probability at most $`e^{-E}`$. In particular $`K\asymp n`$ gives $`E\gg n(\ln\ln n)^4/(\ln n)^3`$, including at reciprocal curves that meet the bidisk. At $`K\asymp n/\sqrt{g(n)\ln(1/g(n))}`$ one obtains $`E\gg n(\ln\ln n)^2/(\ln n)^{3/2}`$. These are pointwise bounds at every sufficiently large prime.

The elimination also applies to reducible curves. Clear Laurent monomials, interchange the variables if needed so $`a=K`$, and write $`D\ge1`$ for the bidegree bound and $`W=\max(2,\|F\|_1)`$. Dirichlet approximation to $`b/a`$ and reduction to lowest terms give coprime integers $`0\le r\le s\le2D`$ with $`|sb-ra|\le a/(2D)`$. Take the resultant
```math
                 A(U,Z)=\mathrm{Res}_V(F(U,V),V^s-ZU^r).
```
It is nonzero since $`Z`$ is an indeterminate. Its degree in $`Z`$ is at most $`D`$, and the Sylvester determinant gives $`\ln\|A\|_1\ll D\ln(2DW)`$. For a lifted equality at $`\alpha`$ put $`z=\alpha^{sb-ra}`$. If $`A(U,z)`$ is nonzero then it vanishes at $`\alpha^a`$. Cauchy's root bound at the archimedean places and its ultrametric version at the other places, followed by the product formula for the leading coefficient of $`A(U,z)`$, give
```math
 a h(\alpha)\le D h(z)+\ln(2\|A\|_1)
             \le \tfrac12 a h(\alpha)+O(D\ln(2DW)).
```
Indeed, each specialized coefficient at a place is at most $`\max(1,|z|)^D`$ times the original coefficient one-norm at the archimedean places, and at most $`\max(1,|z|)^D`$ at the finite places by integrality. If $`A(U,z)`$ is identically zero, its nonzero coefficient polynomials in $`Z`$ give $`[\mathbb Q(z):\mathbb Q]\le D`$. For $`sb-ra\ne0`$ the relative norm argument above yields $`H\gg g(D)`$. For $`sb-ra=0`$ one has $`z=1`$ and the primitive binomial $`V^s-U^r`$ divides $`F`$ since its resultant vanishes. Substituting then makes $`F(T^a,T^b)`$ identically zero, which was excluded. The general bounded-height theorem for curves in a torus is due to [Bombieri, Masser and Zannier](https://doi.org/10.1155/S1073792899000628).

Thus a genuine native equality for a source with sufficiently small $`H`$ forces $`K H\ll_F d`$. Dobrowolski gives $`H\gg_C g(n)`$ for the degrees in (2), so $`u/\ln(2+1/u)\gg_{C,F}v`$ and hence $`u\gg_{C,F}\min(1,v\ln(2+1/v))`$. A nonzero native value gives $`u\gg_{C,F}\min(1,n/K)`$ by the norm bound used in (1), proving (6).

There is also a fixed positive rate for every such curve on a longer range of exponents outside a power-saving set of primes. In (5) use the single fixed family $`\{F\}`$, fix $`0<\tau<1/3`$ and take a sufficiently small fixed threshold $`\delta>0`$. For $`n/g(n)\le K\le X^\tau`$ the native alternative $`KH\ll_F d`$ contradicts (2) and $`H\gg_C g(n)`$ if $`E\le\delta n`$. The same single-norm sieve therefore gives $`E>\delta n`$ for every genuine hit throughout this range, even when the curve itself is reciprocal.

For the growing menus of (5), keep $`D`$ fixed and let $`W`$ bound the one-norms in the individual family after Laurent monomials have been removed. If at least one equation gives a nonzero Laurent polynomial after specialization, choose one such equation for this family and exponent pair. The same conclusion $`E>\delta n`$ holds whenever $`nD\ln(2DW)/g(n)\le K\le X^\tau`$, with the exceptional count (5) at $`\gamma_C(\delta)`$ and its hypothesis $`\omega+3\tau<1`$. Indeed the elimination bound is uniform in the selected row and gives $`KH\ll D\ln(2DW)d`$ in the small-measure native case. Equation (2) makes this impossible if $`E\le\delta n`$ with $`\delta`$ sufficiently small. In the other case the selected row costs a single nonzero integer norm, just as in (5). A family for which all equations specialize identically to zero supplies no restriction on the mark.
