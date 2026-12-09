# How many digits distinguish different polynomial labels?

Let $`p`$ be an odd prime, $`Q=\ln p`$, $`n=\lceil\log_2p\rceil`$, and $`S_n(x)`$ the set of binary subset sums of the first $`n`$ powers of $`x\in\mathbb F_p^\times`$, starting with one. Put $`B=\log_2\tau`$, where $`\tau=1.176280818\ldots`$ is Lehmer's Salem number. Call a multiplier eligible if its order exceeds $`\sqrt p`$ and $`|S_n(x)|\le p^B`$. The binary partition records which words agree at the multiplier.

There is a prescribed collection of signed integer polynomials, one per candidate label, with coefficient bound $`0.47\sqrt n`$ and degree below $`n`$. Outside $`X^{2B+o(1)}`$ primes in $`X<p\le2X`$, two eligible multipliers have the same polynomial label exactly when the same tests vanish at both. In particular, equality of their full partitions for digits up to $`\lceil0.47\sqrt n\rceil`$ forces the labels to coincide. A second estimate bounds the number of different roots of that single label which can continue to agree as the digit bound increases.

## One short test for each label

At width $`n`$ take all monic irreducible reciprocal nontorsion unit polynomials with degree $`d<0.054951n`$, log measure $`H=\ln M(P)<0.16237`$, and $`dH<0.00944n\ln2`$. This list is specified by $`n`$ alone. Over either width in the dyad it has at most $`X^{0.00472+o(1)}`$ members. Indeed the reciprocal Dubickas–Konyagin estimate bounds the log count by $`dh/2+o_h(d)`$ at each fixed positive height cap $`h`$; partition the height interval by a fixed mesh and then send the mesh size to zero. The low-support census assigns every eligible multiplier on its retained primes a label $`P`$ in this list whose native binary partition equals that of the mark. Distinct candidates can share a field root only at a prime dividing their nonzero resultant. All these coincidences cost $`X^{0.00944+o(1)}`$ dyadic primes since each resultant has log absolute value $`O(n^2)`$. Put $`D_0=|\mathrm{disc}(P)|^{1/d}`$ and let $`\alpha`$ be a root of $`P`$. [Low-support census and candidate list](how-many-multipliers-can-have-binary-support-below-the-lehmer-number-threshold.md#counting-labels-by-the-product-of-degree-and-measure)

In fact, for any such unit and any $`m>d`$, write $`A=[I_d,C]`$ for the $`d\times m`$ integral matrix expressing its first $`m`$ powers in the power basis. The kernel lattice has basis the columns of $`[-C;I_{m-d}]`$, so its Euclidean covolume is $`\sqrt{\det(AA^*)}`$ by the rectangular determinant identity. For the matrices $`V_m=(\alpha_i^j)_{i,\,0\le j<m}`$ at all conjugates we have $`V_m=V_d A`$. Applying Hadamard to their row Gram matrix gives
```math
 \det(\ker_{\mathbb Z} A)
 \le \frac{m^{d/2}\exp((m-1)H)}{\sqrt{|\mathrm{disc}(P)|}}.               \tag{1}
```
Indeed each row has norm at most $`\sqrt m\max(1,|\alpha_i|)^{m-1}`$, and $`|\det V_d|=\sqrt{|\mathrm{disc}(P)|}`$.

In dimension $`m-d`$, Vaaler's central cube section bound gives volume at least $`2^{m-d}`$ for the section of $`[-1,1]^m`$ by the real kernel. Minkowski's convex body theorem, applied first with a strictly increased radius and then by discreteness at the endpoint, gives a nonzero kernel vector of supremum norm at most $`\det(\ker_{\mathbb Z} A)^{1/(m-d)}`$. At $`m=2d`$ its coefficient polynomial $`F_P`$ satisfies
```math
 P\mid F_P,\qquad \deg F_P<2d,\qquad
 \|F_P\|_\infty\le e^{2H}\sqrt{2d/D_0}<0.47\sqrt n.                      \tag{2}
```
Here $`D_0\ge1`$ and $`e^{0.32474}\sqrt{2(0.054951)}<0.460`$. Choose a shortest vector and break ties lexicographically, so the tests can be prescribed before observing the prime. Their positive and negative coefficients give two digit words. [Vaaler, A geometric inequality with applications to linear forms](https://doi.org/10.2140/pjm.1979.83.543)

For every pair of candidates $`P,R`$ remove the dyadic prime divisors of the nonzero resultants $`\mathrm{Res}(R,F_P)`$. Each nonzero resultant has log absolute value at most $`(\deg R)\ln(2d\max(1,\|F_P\|_\infty))+(2d-1)\ln M(R)=O(n\ln n)`$. The added cost of $`X^{0.00944+o(1)}`$ primes fits inside the census exception. Thus at a retained root of $`R`$ the test $`F_P`$ vanishes precisely when $`R\mid F_P`$. For distinct labels choose $`P`$ of smaller or equal degree. The other label cannot also divide its test because the two degrees sum to at least $`2d`$. This proves the signature assertion, including its converse for roots of the same label.

## A criterion with only the prescribed comparisons

In the ordered-pair criterion retain the common primitive binary partition, both orders above $`\sqrt p`$, support at most $`p^\gamma`$, and absence of a nonzero multiplicative relation with both exponents at most $`p^{1/3}/\ln p`$ in absolute value. In place of the larger-digit partition require equality of just the test signatures in (2). Let $`A`$ be the lower limit of the dyadic prime means of this count. For some $`0<\gamma\le B`$, finiteness of $`A`$ is equivalent to Lehmer's conjecture. Whenever $`A`$ is finite it gives every nontorsion unit the bound $`\ln M\ge\gamma\ln2/(\lfloor A\rfloor+1)`$. Indeed the count includes all the pairs in the previous criterion with digit bound $`\lceil0.47\sqrt n\rceil`$, and its proof under Lehmer used only the common binary partition and support bound. The lower-bound implication persists after deleting any set of relative prime density zero. [Pair criterion and proof](multiplicative-relations-between-multipliers-with-the-same-binary-partition.md)

The untrimmed mean differs from the contribution of the retained primes, with the same denominator, by $`O(X^{-0.15})`$. On every exceptional prime the entire partition contains a nonzero common signed return in the first $`b=\lfloor\gamma\log_2p\rfloor+1`$ positions. The count is at most $`3^b b^2`$, by enumerating the return and its ordered pairs of roots. The mean cost is $`X^{2B+B\log_2 3-1+o(1)}`$. Thus the remaining mean is a sum of contributions from individual irreducible labels.

## How many roots of one label can still agree?

Suppose $`s\ge2`$ distinct prime-field roots of $`P`$ give the same partition at width $`n\ge d`$ for digits up to $`K`$. If $`K\ge\lfloor p^{1/d}\rfloor`$, the first $`d`$ sites give more than $`p`$ words with that digit bound $`\lfloor p^{1/d}\rfloor`$. A difference $`F`$ of two distinct words agreeing at one root must vanish at all $`s`$. Its degree is below $`d`$, so $`F(\alpha)\ne0`$. Multiplication by $`F`$ on $`\mathbb Z[T]/P`$ has integer determinant $`N(F(\alpha))`$. Modulo $`p`$ its cokernel maps onto the $`s`$ residue fields by evaluating at the distinct roots. Thus $`p^s`$ divides the determinant by Smith normal form, including when the reduced polynomial has repeated factors. The elementary coefficient bound for the norm gives
```math
        (s-1)Q\le d\ln d+(d-1)H.                                         \tag{3}
```
In particular $`Q>d\ln d+(d-1)H`$ and the displayed digit condition exclude even one such pair.

With $`L=\lfloor2p^{1/d}\rfloor\le K`$ there is a stronger estimate,
```math
        (s-1)Q\le \tfrac12 d\ln d+d\ln4+(d-1)H.                         \tag{4}
```
Choose the first $`d`$ digits independently and uniformly in $`\{0,\ldots,L\}`$. Divide each conjugate coordinate by $`\max(1,|\alpha_i|)^{d-1}`$ and subtract its mean. The expected squared Euclidean norm is at most $`d^2 L(L+2)/12\le d^2L^2/4`$. More than half the words therefore lie in the ball of radius $`dL`$. Since $`(L+1)^d>2p`$, two of these agree at the first root. For their difference the normalized vector has norm at most $`2dL`$. The arithmetic–geometric mean applied to the squared coordinate moduli bounds its norm product by $`(2\sqrt d L)^d\exp((d-1)H)`$. The same divisibility proves (4).

For example, fix $`0<\varepsilon<2`$ and any $`f(p)\to\infty`$. One may use the subpower digit bound $`K=\max(\lceil0.47\sqrt n\rceil,\lceil 2\exp(Q/f(p))\rceil)`$ in the original full-partition criterion. At the retained primes no pair can have a label in the degree range
```math
                f(p)\le d\le(2-\varepsilon)Q/\ln Q.                      \tag{5}
```
Indeed the lower endpoint ensures $`L\le K`$, while the upper endpoint contradicts (4) for $`s\ge2`$ and bounded $`H`$ at sufficiently large $`p`$. More generally a single wide partition at any degree $`d\ge f(p)`$ in the catalogue contains at most $`1+(\frac12d\ln d+d\ln4+(d-1)H)/Q`$ roots. This restriction uses all the larger-digit equalities, beyond the prescribed comparisons that identify the polynomial label.

## What primitive partitions imply about conjugate rank

Write $`t`$ for the number of distinct conjugates of $`\alpha`$ modulo roots of unity and $`e=d/t`$. With $`m`$ divisible by all torsion-ratio orders put $`K_0=\mathbb Q(\alpha^m)`$. The norm to $`K_0`$ is $`\beta=\zeta\alpha^e\in K_0`$, where $`\zeta`$ is a root of unity of order $`w`$. Put $`F=K_0(\mu_{ew})`$ and $`q=[F(\alpha):F]`$. Since $`\alpha^e=\beta/\zeta`$ and $`F`$ contains all $`e`$th roots of unity, $`F(\alpha)/F`$ is Galois and the conjugates above $`F`$ are precisely $`\alpha\mu_q`$. Conjugating shows that the full set of roots of $`P`$ is closed under multiplication by $`\mu_q`$, and hence $`P(T)=P_1(T^q)`$. If $`q>1`$ then $`[\mathbb Q(\alpha):\mathbb Q(\alpha^q)]=q`$ by degrees. The powers $`1,\ldots,\alpha^{q-1}`$ are independent over $`\mathbb Q(\alpha^q)`$ and every signed relation splits across its classes modulo $`q`$. At a retained primitive partition this contradicts $`2\le q\le d\le n`$. Thus $`\alpha\in K_0(\mu_{ew})`$. [Degree and norm calculation](how-the-rank-of-the-conjugates-limits-the-low-support-multiplier-count.md#preserving-the-measure-when-the-degree-drops)

The degree of $`\alpha`$ over $`\mathbb Q(\mu_{ew})`$ is consequently at most $`t`$. The Amoroso–Zannier relative Dobrowolski theorem over abelian extensions of $`\mathbb Q`$, with its original logarithmic power 13, gives $`h(\alpha)\gg1/[t(\ln(2t))^{13}]`$ for this nontorsion unit. Here the implied constant is absolute. Since $`h(\alpha)=H/(te)`$, this gives $`e\ll H(\ln(2t))^{13}`$. [Amoroso and Zannier, A relative Dobrowolski lower bound over abelian extensions](https://www.numdam.org/item/ASNSP_2000_4_29_3_711_0/)

Let $`D`$ denote $`n`$ minus the rational rank of all differences of equivalent binary words. Then
```math
          d\le D\ll d(1+\ln^+(d/D_0))\ll t(\ln(2t))^{14}.                \tag{6}
```
For the lower bound every difference vanishes at $`\alpha`$. For the upper bound the native binary endpoint collision entropy at length $`l\ge d`$ is at most $`lH+\frac d2\ln(l/D_0)+Cd`$ by the integral power-basis Gram bound. Set $`l=\lceil C_1d(1+\ln^+(d/D_0))\rceil`$ with a sufficiently large absolute $`C_1`$. Since $`H<0.16237`$, this upper bound is strictly less than $`l\ln2`$, so some distinct native words agree. If $`l\le n`$, the shifts of their nonzero difference through the original window have rational rank at least $`n-l+1`$, giving $`D<l`$. If $`l>n`$ use $`D\le n`$. The last inequality in (6) follows from the preceding bound on $`e`$ and $`D_0\ge1`$. [Power-basis entropy bound](how-soon-even-and-odd-binary-powers-have-a-crossing-collision.md#comparing-the-full-word-with-its-two-lanes)

If $`r`$ is the multiplicative rank of the conjugates modulo torsion, the induced Galois action is a finite subgroup of $`\mathrm{GL}_r(\mathbb Z)`$, with an orbit of size $`t`$. Minkowski's order bound gives $`\ln t\ll r\ln(2r)`$. Thus a primitive partition of growing observed dimension requires $`r\gg\ln D/\ln\ln(4+D)`$ at each retained prime. For every fixed rank bound the corresponding pairs have bounded observed dimension by (6); their untrimmed mean is bounded by the bounded-dimension part of the pair criterion and the preceding exceptional-prime estimate. The remaining case has unbounded dimension and unbounded conjugate rank. [Finite subgroup bound](how-the-rank-of-the-conjugates-limits-the-low-support-multiplier-count.md) · [Bounded-dimension mean](multiplicative-relations-between-multipliers-with-the-same-binary-partition.md#what-bounded-observed-dimension-contributes-to-the-mean)
