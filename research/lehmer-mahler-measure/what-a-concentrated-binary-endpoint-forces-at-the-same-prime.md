# What a concentrated binary endpoint forces at the same prime

Fix $`C>0`$, $`0<\epsilon<1`$ and an integer $`b\ge1`$. Put $`Q=\ln p`$, $`n=\lceil CQ\rceil`$ and $`W=\sum_{i=0}^{n-1} B_i x^i`$ for independent fair bits at $`x\in\mathbb F_p^\times`$. Consider any translated generalized arithmetic progression
```math
 \mathcal B=z+\sum_{j=1}^{b}\{0,\ldots,L_j-1\}g_j,\qquad
 \prod_{j=1}^{b}L_j\le p^{1-\epsilon}.
```
The positive integer lengths, directions and translate can depend on the law of $`W`$. The progression can be improper. Write $`\delta=\Pr(W\in\mathcal B)>0`$ and $`\ell=1+\ln(1/\delta)`$.

**At every sufficiently large prime there is a primitive irreducible integer polynomial $`R`$ with**
```math
 R(x)=0\bmod p,\qquad
 \deg R+\ln M(R)\ll_{C,b,\epsilon}\min\{\ell,\sqrt Q\}.                 \tag{1}
```
Here $`M`$ is Mahler measure, including the leading coefficient. There is no assumption on the order in (1). For any primitive irreducible $`P`$ of degree $`d`$ with $`P(x)=0\bmod p`$ and $`\ln M(P)\le1`$, this implies
```math
 \Pr(W\in\mathcal B)\le C_1
       \exp[-c_1\min\{d,Q/d\}].                                        \tag{2}
```
The constants depend only on $`C,b,\epsilon`$. In particular (2) is uniform over all choices of a marked polynomial in that measure range.

There is also a bound in terms of the endpoint law alone. Write $`E=-\ln\max_z\Pr(W=z)`$. At every mark of order at least $`\kappa n`$ for fixed $`\kappa>0`$,
```math
 \sup_{\mathcal B}\Pr(W\in\mathcal B)
 \le C_2\exp\!\left[-c_2\frac{n}{E}\ln\!\left(2+\frac{n}{E}\right)\right].
                                                                         \tag{3}
```
Here the constants may also depend on $`\kappa`$. Thus a fixed positive mass in one such progression forces $`E\gg n`$ and exponentially many ordinary binary endpoints. The original width is $`C=1/\ln2`$, and order greater than $`\sqrt p`$ suffices there. On a density-one set of primes the stronger peak-scale exponent $`(1+o(1))E`$ is available when $`E=o(Q)`$. Formula (3) concerns each prime individually. [Peak-scale progression estimate](how-much-of-one-binary-endpoint-law-a-progression-can-capture.md)

## From a progression to approximate relations between phases

Put $`\tau=\epsilon/(4b)`$. Partition the $`j`$th circle into $`\lceil 8bL_j p^\tau\rceil`$ equal intervals. The product partition has fewer than $`p`$ cells. Among the $`p`$ vectors $`(h g_j/p)_j`$ on the torus two share a cell. Their nonzero difference $`h`$ satisfies $`\|h g_j/p\|_{\mathbb R/\mathbb Z}\le1/(8bL_j p^\tau)`$. Thus $`h\mathcal B/p`$ lies in an arc of radius $`p^{-\tau}/8`$. Write $`\theta_i=h x^i/p\bmod1`$ and $`T=\lfloor p^\tau\rfloor`$.

The Fejér kernel $`T^{-1}|\sum_{j<T}e^{2\pi i j y}|^2`$ is at least $`cT`$ throughout that arc after translation to zero. Its Fourier coefficients have modulus at most one and vanish at frequencies of magnitude at least $`T`$. With $`A(k)=\prod_{i<n}|\cos(\pi k\theta_i)|`$ this gives $`c\delta T\le 1+2\sum_{1\le k<T}A(k)`$. First suppose $`\ell\le c_0\sqrt Q`$ with $`c_0>0`$ sufficiently small depending only on the fixed parameters. Then $`\delta T\to\infty`$ uniformly. There is a set $`\mathcal K\subset\{1,\ldots,T-1\}`$ of size at least $`c'\delta T`$ on which $`A(k)\ge c'\delta`$. Consequently
```math
 \sum_{i\lt n}\mathbb E_{k\in\mathcal K}\|k\theta_i\|_{\mathbb R/\mathbb Z}^2
 \ll \ell,                                                               \tag{4}
```
by $`|\cos(\pi u)|\le e^{-2\|u\|^2}`$.

Call a site good when its summand in (4) is at most a sufficiently small absolute constant. There are $`O(\ell)`$ other sites. Put $`f(y)=1+\frac12\cos(2\pi y)`$. Its logarithm satisfies $`\ln f(y)\ge\ln(3/2)-C_3\|y\|^2`$ since $`f\ge1/2`$. Thus each good site satisfies $`\mathbb E_{\mathcal K}\ln f(k\theta_i)\ge\frac12\ln(3/2)`$. For $`r=\lceil C_4\ell\rceil`$ with $`C_4`$ a large absolute constant, Jensen's inequality on $`\mathcal K`$ gives, for any $`r`$ good sites $`I`$,
```math
 \frac1T\sum_{k=1}^{T}\prod_{i\in I} f(k\theta_i)
 \ge \frac{|\mathcal K|}{T}\exp\!\left[\sum_{i\in I}
                 \mathbb E_{\mathcal K}\ln f(k\theta_i)\right]>2 .
```
Expand this Riesz product. Its all-zero term is one, its coefficient sum is $`(3/2)^r`$, and its frequencies are the signed combinations of the $`\theta_i`$. The geometric-series bound $`|T^{-1}\sum_{k=1}^T e^{2\pi i k y}|\le\min(1,1/(2T\|y\|))`$ shows that some nonzero signed coefficient vector on $`I`$ yields a phase of distance at most $`D=(3/2)^r/T`$ from an integer, including distance zero.

Choose by inclusion a maximal subset of the good sites on which every nonzero signed coefficient vector gives distance greater than $`D`$. It has $`s<r`$ elements. By maximality every other good phase is within $`D`$ of a signed sum of these $`s`$ phases, since its own coefficient in the new relation must be $`\pm1`$. By simultaneous approximation there is $`1\le u\le T^{1/2}`$ making the distances of all $`s`$ anchor phases after multiplication by $`u`$ at most $`2T^{-1/(2r)}`$. Indeed partition each circle into $`\lfloor T^{1/(2r)}\rfloor`$ equal intervals and pigeonhole the multiples from zero through the number of cells. For $`s=0`$ take $`u=1`$. At every good site we now have
```math
 \|u\theta_i\|\le 2rT^{-1/(2r)}+T^{1/2}D
       \le \exp(-c_5 Q/\ell).                                          \tag{5}
```
The last bound uses $`r=O(\ell)`$, $`\ln T\sim\tau Q`$ and $`\ell\le c_0\sqrt Q`$. Also $`uh\ne0\bmod p`$. Deleting the $`O(\ell)`$ exceptional sites leaves a consecutive run of length $`G\gg n/\ell`$ satisfying (5).

## A finite Hankel determinant on one run

Absorb the first power of the run into the nonzero start, and denote the centered representatives by $`z_0,\ldots,z_{G-1}`$. They reduce to a nonzero geometric progression of ratio $`x`$ and have absolute value at most $`p/(2K)`$, where $`K=\exp(c_5Q/(2\ell))`$ for large $`p`$. Take $`m=\lceil3Q/\ln K\rceil`$. Then $`m\ll\ell`$, $`G\ge4m`$ by the choice of $`c_0`$, and the first $`m`$ powers admit a nonzero modular relation $`F`$ of coefficient one-norm at most $`K`$. Indeed the $`(\lfloor K/m\rfloor+1)^m>p`$ digit words give two equal evaluations. Trim initial zeros and divide the integer content, which is smaller than $`p`$. The resulting polynomial has nonzero endpoints. Each available shift of $`F`$ applied to the $`z_i`$ is an integer multiple of $`p`$ of magnitude at most $`p/2`$, hence is zero. The run extends bilaterally by this rational recurrence.

Let $`D_0`$ be its primitive minimal rational recurrence, of degree $`1\le s_0<m`$. It divides $`F`$, its endpoints are nonzero, and its first recurrence equation gives $`D_0(x)=0\bmod p`$. The finite Hankel pencil gives
```math
 M(D_0)^{G-2s_0+1}\le p(\sqrt{s_0}/K)^{s_0}\le p.                    \tag{6}
```
For completeness, the consecutive square Hankel matrices $`U=(z_{a+b})_{0\le a,b<s_0}`$ and $`V=(z_{a+b+k})`$ with $`k=G-2s_0+1`$ satisfy $`V=A^kU`$ for the recurrence companion $`A`$. Minimality makes $`U`$ invertible, since a shorter relation holding at $`s_0`$ consecutive positions extends everywhere. Every column in either block reduces modulo $`p`$ to a multiple of the same vector. Subtract suitable multiples of one column with nonzero first entry modulo $`p`$ to see that all mixed determinants are divisible by $`p^{s_0-1}`$. Thus $`p^{1-s_0}\det(YU-V)`$ is an integer polynomial. It is rationally proportional to $`\mathop{\mathrm{Res}}_X(D_0(X),X^k-Y)`$. This latter polynomial is primitive since $`D_0`$ is primitive and $`X^k-Y`$ is monic with no common root with its reduction over any $`\mathbb F_{\mathfrak p}(Y)`$. Its Mahler measure is $`M(D_0)^k`$. Applying Hadamard to the determinant on $`|Y|=1`$ gives (6). [Finite Hankel pencil, (2)](recovering-a-common-integer-recurrence-from-one-narrow-orbit.md#one-survivor-supplies-the-polynomial)

Choose an irreducible factor $`R`$ of $`D_0`$ vanishing at $`x`$ modulo $`p`$. Its degree is $`O(\ell)`$ and its log Mahler measure is at most $`Q/(G-2s_0+1)\ll\ell`$. This proves (1) at small $`\ell`$. At all values of $`\ell`$, pigeonhole alone supplies a nonzero relation of degree $`O(\sqrt Q)`$ and one-norm $`\exp(O(\sqrt Q))`$ by taking $`\lceil2\sqrt Q\rceil`$ sites and digits through $`\lfloor e^{\sqrt Q}\rfloor`$. As above, trimming, dividing content and taking a marked irreducible factor preserves these bounds. This proves (1) also for $`\ell>c_0\sqrt Q`$.

## Comparing the two marked polynomials

If $`R=\pm P`$, (1) gives $`d\ll\ell`$. Otherwise their nonzero integer resultant is divisible by $`p`$. Bounding each root difference by twice the product of the two factors $`\max(1,|\alpha|)`$ gives
```math
 Q\le d(\deg R)\ln2+d\ln M(R)+(\deg R)\ln M(P)\ll d\ell .
```
This proves (2). For (3), when $`E/n`$ is small the every-prime atom inverse supplies a marked nontorsion unit polynomial $`P`$ with $`d\ll_C E/\ln(2+n/E)`$ and $`H=\ln M(P)\ll_C E/n`$. Its cyclotomic alternative is excluded by $`\mathop{\mathrm{ord}}_p(x)\ge\kappa n`$ after taking the smallness threshold in terms of $`C,\kappa`$. Thus $`Q/d\gg_C(n/E)\ln(2+n/E)`$. Dobrowolski's lower bound gives $`H\gg 1/\ln^3(2d)`$ for nontorsion units, including bounded degrees after adjusting the constant. Hence $`d\gg_C(n/E)\ln(2+n/E)`$ as well. Apply (2), increasing $`C_2`$ for the remaining bounded range of $`n/E`$. [Every-prime atom inverse and order alternative](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom) · [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

The progression in (3) may be selected using every binary word. The argument leaves open a uniform positive exponent at marks whose endpoint law has small mass in every progression in this range.

## Fixed positive mass and full interval containment

Formula (1) gives an all-prime count. For $`t\ge0`$ at most $`\exp(O_{C,b,\epsilon}((1+t)^2))`$ multipliers admit a progression in the stated range carrying mass at least $`e^{-t}`$. The certificate has degree and log Mahler measure $`O(1+t)`$. Each coefficient is bounded by $`2^{\deg R}M(R)`$. Count the integer coefficient lists and then their roots modulo $`p`$; primitivity ensures a nonzero reduction.

Fix $`0<\delta_0\le1`$ and $`C\ge1/\ln2`$. Along any sequence of primes tending to infinity and marks whose orders tend to infinity, the following three conditions are equivalent, with the assertions required eventually.

- Some fixed rank $`b`$ and some fixed $`\epsilon>0`$ suffice to capture mass at least $`\delta_0`$ in a progression of parameter volume at most $`p^{1-\epsilon}`$.
- For some fixed $`\epsilon'>0`$, one arithmetic progression of length at most $`p^{1-\epsilon'}`$ contains the entire binary support at each mark.
- Every mark is a reduction of a member of a fixed finite list of monic irreducible nontorsion unit polynomials satisfying $`C\ln M(P)<1`$.

Under the first condition, (1) supplies $`R`$ from a fixed finite list. By (5), all but a fixed number $`k`$ of the phases $`h' x^i/p`$ are $`O(p^{-c})`$ from an integer after one nonzero dilation $`h'`$, for a fixed $`c>0`$. Write $`a_0,\ldots,a_d`$ for the coefficients of the present $`R`$, with both endpoint coefficients nonzero. Each interval of $`D=(k+1)d+k`$ sites contains $`d`$ consecutive good sites. Thus each site, including an end site, is within $`D`$ steps of such a state for large $`p`$. The modular recurrence of $`R`$ propagates from that state in either direction. In at most $`D`$ steps its rational coefficients have denominators dividing $`(a_0a_d)^D`$ and numerators bounded in terms of $`R,D`$. Multiplying all phases by this common integer clears the denominators, and the dilation stays nonzero for large $`p`$. Now all $`n`$ phases are $`O(p^{-c})`$ from integers. All their binary sums lie within $`O(np^{-c})`$ of zero on the circle. Undoing the dilation proves the second condition, which itself implies the first.

On this complete centered sequence the recurrence $`R`$ holds exactly over the integers: each recurrence output is divisible by $`p`$ and has magnitude less than $`p`$. Irreducibility and the nonzero start give minimal rational recurrence $`R`$ for its bilateral extension. With $`K\gg p^c`$ in (6) on the full window we obtain $`C\ln M(R)\le1-c'`$ for a fixed $`c'>0`$ after decreasing $`c`$ to absorb constants. Hence $`M(R)<2`$. Both endpoint coefficients have absolute value one. Cyclotomic members of this fixed list give bounded possible orders and therefore disappear eventually.

Conversely take one fixed monic unit $`P`$ of degree $`d`$ and $`H=\ln M(P)`$ with $`CH<1`$. For any fixed $`0<\gamma<(1-CH)/d`$, work in the initial-state space of its companion recurrence with lattice
```math
 \Lambda=\mathbb Z^d+p^{-1}(1,x,\ldots,x^{d-1})\mathbb Z,\qquad
 \det\Lambda=1/p .
```
Write a real trajectory in the form $`z_i=\sum_\sigma u_\sigma(\sigma\alpha)^i`$, with $`\alpha`$ a root of $`P`$ and conjugate coefficients at conjugate embeddings. The fixed Vandermonde map from these coefficients to the initial state is invertible. Constrain $`|u_\sigma|\le p^{-\gamma}/(dn\max(1,|\sigma\alpha|)^{n-1})`$. This symmetric convex body has initial-state volume $`c_P(p^{-\gamma}/n)^d e^{-(n-1)H}`$, counting a complex radius twice; the volume eventually exceeds $`2^d/p`$. Minkowski's theorem supplies a nonzero lattice vector. Its first $`d`$ coordinates have magnitude at most $`p^{-\gamma}/n<1`$, so it represents a nonzero frequency modulo $`\mathbb Z^d`$. The monic integral recurrence shows that all $`n`$ outputs represent that frequency times the corresponding powers and have magnitude at most $`p^{-\gamma}/n`$. The full support therefore lies in a single progression of length at most $`2p^{1-\gamma}+1`$. Choose $`\epsilon'<\gamma`$ for the second condition and take a common positive exponent across the finite list.
