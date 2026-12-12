# Two splitting fields in each degree with two sequences of limit measures

There is an explicit infinite Galois extension of the rationals, containing the maximal abelian extension, whose set of Mahler measures of individual algebraic integers has the following set of finite accumulation points.
```math
    \{\rho^j:j\ge1\}\ \cup\ \{4^j:j\ge1\},
    \qquad \rho^4-\rho^3-1=0,\quad \rho>1 .
```
For each prime in one arithmetic progression we adjoin two splitting fields at the same trace degree. One is a Salem splitting field. The other comes from an irreducible five-term reciprocal polynomial with no real roots and one complex conjugate pair outside the unit circle. Their trace splitting fields are distinct. The entire compositum has a positive Mahler gap.

## The five-term family

Take odd primes $`n\ge7`$. Over $`E=\mathbb Q(i)`$ set
```math
 F_n=X^n-2iX^{n-1}+2iX+1,\qquad
 P_n=F_n\overline{F_n}=X^{2n}+4X^{2n-2}-6X^n+4X^2+1 .
```
The rational function $`X^{n-1}(X-2i)/(1+2iX)`$ has modulus one on the unit circle and winding number $`n-2`$. Hence $`F_n`$ has at least $`n-2`$ distinct zeros on that circle. On $`|X-2i|=1/4`$ the term $`X^{n-1}(X-2i)`$ has modulus at least $`(7/4)^{n-1}/4>11/2`$, exceeding the modulus of $`1+2iX`$. Rouché gives one exterior root $`w_n`$ in the disk. The identity $`X^n\overline{F_n}(1/X)=F_n(X)`$ gives the interior root $`1/\overline{w_n}`$. These roots exhaust the degree. The equation at the exterior root gives $`|w_n-2i|\le(11/2)(4/7)^{n-1}`$.

If $`z`$ were a root of unity of $`F_n`$, then every conjugate of $`z^{n-2}-1`$ would have modulus at most one, by $`z^n+1=2iz(z^{n-2}-1)`$. If this difference vanishes then $`z^2=-1`$ and $`z^{n-2}=1`$, impossible since $`n`$ is odd. Otherwise its nonzero integral norm forces every conjugate to have modulus exactly one. Then $`|z^n+1|=2`$ gives $`z^n=1`$, while $`|z^{n-2}-1|=1`$ makes $`z^{n-2}`$ a primitive sixth root, again impossible. A monic factor over $`E`$ missing the exterior root would have all its own roots and all roots of its coefficient conjugate in the closed unit disk. Kronecker's theorem would force torsion. Thus $`F_n`$ is irreducible over $`E`$. Its coefficient conjugate is distinct, so their product is irreducible over the rationals. A real root would belong to both factors. Its measure is $`M(P_n)=|w_n|^2\to4`$.

## A transposition in the trace action

Use primes $`n\equiv n_0\pmod H`$, where $`n_0=3677`$ and $`H`$ is the least common multiple of $`105`$, $`37\cdot36`$, and all $`q(q-1)`$ in the table below. Since $`n_0`$ is prime and exceeds every such $`q`$, $`\gcd(n_0,H)=1`$. Dirichlet's theorem supplies infinitely many primes.

Embed $`E`$ into $`\mathbb Q_{37}`$ with $`i\equiv6\bmod37`$ and $`i\equiv117\bmod37^2`$. Put $`a=2i`$ and $`m=n-1`$. A repeated root of $`F_n=X^m(X-a)+1+aX`$ modulo 37 must be a root of
```math
 D=m(X-a)(1+aX)+(1+a^2)X .
```
Indeed $`(1+aX)F_n'-aF_n=X^{m-1}D`$, and $`0,-1/a`$ are not roots of $`F_n`$ since $`1+a^2\ne0`$. At $`n=n_0`$ the two roots of $`D`$ modulo 37 are $`18,2`$. Only $`18`$ is a root of $`F_n`$. These tests apply to the entire progression by reduction of exponents modulo 36 and of $`m`$ modulo 37. The simple root of $`D`$ gives a double root of $`F_n`$, with all its other roots simple. Moreover $`F_n(18)\equiv37\bmod37^2`$, since powers of 18 modulo $`37^2`$ have period dividing $`37\cdot36`$.

Over $`\mathbb Z_{37}`$ the quadratic factor above this double root becomes Eisenstein after translation by 18, and the complementary factor has separable reduction. Inertia therefore gives a transposition on the roots of $`F_n`$. The splitting group over $`E`$ is $`S_n`$ since irreducibility in prime degree gives primitivity, and the graph of conjugates of the transposition is connected, so its transpositions generate $`S_n`$. Each inverse pair of $`P_n`$ has exactly one representative in $`F_n`$. This proves natural symmetric trace action over the rationals as well.

## Primitivity and the two spectra

For a root $`\alpha`$ of $`F_n`$, its field $`K`$ contains $`i=(\alpha^n+1)/(2(\alpha^{n-1}-\alpha))`$. The denominator is nonzero by nontorsion. The natural trace action implies $`[K\cap\mathbb Q^{\rm ab}:\mathbb Q]\le2`$, so this intersection equals $`E`$ and $`\mu(K)=\{1,-1,i,-i\}`$. All powers of $`\alpha`$ generate $`K`$. [Proof for every reciprocal signature](bounded-measures-in-all-natural-alternating-trace-fields.md).

For odd $`p`$, if the class of $`\alpha`$ modulo roots of unity were $`p`$-divisible, its torsion twist could be absorbed into a $`p`$th power $`\alpha=v^p`$ in $`K`$. Then $`v`$ also generates $`K`$. The characteristic polynomials of $`v`$ and $`v^p`$ on $`K`$ agree modulo $`p`$, since Frobenius raises every root to its $`p`$th power in characteristic $`p`$. Thus $`P_n(v)`$ is divisible by $`p`$ in the ring of integers, and is nonzero since $`v`$ and $`\alpha`$ have different heights. Taking the norm and using the coefficient length 16 of $`P_n`$ gives $`p\le16M(\alpha)^{1/p}\le16^{1+1/p}`$. This excludes every $`p\ge19`$.

For each remaining prime the table gives a prime $`q`$, a square root of $`-1`$ modulo $`q`$, a simple root $`r`$ of $`F_n`$ for that choice of $`i`$, and its power residue. The tests depend on $`n`$ only modulo $`q(q-1)`$.

| $`p`$ | $`q`$ | $`i\bmod q`$ | $`r`$ | $`F_n'(r)\bmod q`$ | $`r^{(q-1)/p}\bmod q`$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 73 | 27 | 11 | 69 | 72 |
| 3 | 13 | 5 | 4 | 1 | 9 |
| 5 | 61 | 11 | 49 | 29 | 58 |
| 7 | 113 | 15 | 32 | 50 | 106 |
| 11 | 89 | 34 | 57 | 5 | 39 |
| 13 | 157 | 28 | 79 | 121 | 101 |
| 17 | 137 | 37 | 39 | 30 | 56 |

Hensel lifting embeds $`K=E(\alpha)`$ in $`\mathbb Q_q`$ at the indicated root. Each of the four Gaussian units is a $`p`$th power modulo $`q`$, including at $`p=2`$ since $`q=73\equiv1\bmod8`$. The last column excludes divisibility of $`[\alpha]`$ for every remaining prime. Thus $`\alpha`$ itself represents the primitive generator of its unit line. [Exact residue and coefficient checks](verify_gaussian_trace_progression.py).

Since $`n\equiv2\bmod105`$, the [quartic Pisot construction](trivial-linear-periods-with-full-salem-galois-group.md) also supplies a primitive Salem unit of degree $`2n`$, whose measures tend to $`\rho`$. Primitivity in this degree range follows from the [fixed-seed unit test](primitive-units-in-salem-boyd-families.md). Its trace splitting field is totally real. The five-term polynomial has a nonreal trace $`w_n+w_n^{-1}`$ since $`|w_n|>1`$ and $`w_n`$ lies within $`1/4`$ of $`2i`$. Its trace splitting field is therefore distinct. In the compositum of both series and the maximal abelian extension, the bounded-spectrum theorem applies with both seeds in every degree. It leaves finitely many exceptional values below each ceiling. The primitive measures in the two series tend respectively to $`\rho>1`$ and 4, so only boundedly many exponents can occur below a fixed ceiling. Each $`\rho^j`$ is attained as a limit by the strictly decreasing Salem series. Each $`4^j`$ is a limit of infinitely many distinct measures because those measures are algebraic units, whereas the rational integer $`4^j`$ is not a unit. These are all the finite accumulation points.

Adjoining every algebraic number solvable by radicals preserves exactly these same accumulation points. The proof is the bounded-spectrum theorem with the solvable auxiliary field: it adds at most finitely many further values below any fixed ceiling outside the displayed primitive powers. [Extension to the full solvable closure](bounded-measures-in-all-natural-alternating-trace-fields.md#solvable-extensions-and-primitive-trace-fields).
