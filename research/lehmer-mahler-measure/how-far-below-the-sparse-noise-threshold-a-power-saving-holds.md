# How far below the sparse-noise threshold a power saving holds

Let $`p`$ be prime, $`Q=\ln p`$, $`n=\lceil\log_2 p\rceil`$ and $`\mathop{\mathrm{ord}}_p(x)>\sqrt p`$. On nonzero Fourier frequencies use the sparse affine shift $`T_x e_l=w(l)e_{xl}`$ with $`w(l)=1-(1-\cos(2\pi l/p))/n`$. For $`|z|=1`$ write $`N_x(s)`$ for the number of singular values of $`zI-T_x`$ at most $`s`$, with multiplicity. All estimates below are uniform in the angle of $`z`$. Set $`F(Q)=(\ln(4+Q)/\ln\ln(4+Q))^3`$. There are absolute constants $`c,C>0`$ such that, at every sufficiently large prime,
```math
 \begin{aligned}
  0\lt a\le c/F(Q)&\quad\Longrightarrow\quad
    \ln(1+N_x(a/n))\le C\big[1+QF(Q)a\ln(2/a)\big],
 \\ 0\lt a\le c/[QF(Q)]&\quad\Longrightarrow\quad N_x(a/n)=0 .
 \end{aligned} \tag{1}
```
In particular $`N_x(a/n)\le p^{1/2}`$ when $`a\le c'/[F(Q)\ln(2F(Q))]`$ for a sufficiently small absolute $`c'>0`$. There are at most $`p^{o(1)}`$ such modes if $`aF(Q)\ln(2F(Q))\to0`$. A fixed power saving at any one *constant* $`0\lt a\lt1`$ remains equivalent to Lehmer's conjecture. [The original-width criterion and the square-root threshold](the-spectral-threshold-for-one-expected-noise-step-in-a-binary-window.md#finite-bounds-below-the-threshold)

## Uniform counting at every high-order multiplier

The full-rank case of the congruence-lattice filtration supplies a width $`m\asymp QF(Q)`$ where every rank-$`i`$ sublattice of the dual evaluation lattice has covolume at least $`e^{-i}`$. This uses $`\varphi(\mathop{\mathrm{ord}}_p x)>Q`$, which holds here for large $`p`$. More explicitly, the cited proof starts at $`\lceil C_0QF(Q)\rceil`$ and obtains this conclusion at some width within $`\lfloor Q\rfloor+1`$ further places, taking the slope parameter to be one. Write $`v_l`$ for the vector of the first $`m`$ centered representatives of $`lx^j/p`$. The same Gaussian mass estimate gives, for every positive integer $`k`$ and an absolute $`c_0>0`$,
```math
  \sum_{l\ne0}e^{-2k\|v_l\|^2}\le(1-e^{-c_0 k})^{-m}-1 .
```
Each $`v_l`$ is nonzero in the dual lattice, hence $`\|v_l\|\ge e^{-1}`$. [Full-rank width and Gaussian estimate](how-much-information-the-next-binary-power-adds.md#pointwise-mixing-and-the-effect-of-a-linear-order-cutoff)

Let $`P_m=\sum_{j<m}z^{-j-1}T_x^j`$ and $`\eta=1-2am/n`$. Choose $`c`$ in (1) so that $`1/2\le\eta<1`$. Delete from consideration the starts with product of their first $`m`$ weights greater than $`\eta`$. On inputs supported on all other starts the norm of $`I-(zI-T_x)P_m`$ is at most $`\eta`$. Since $`\|P_m\|\le m`$, a low left singular subspace of dimension larger than the number of exceptional starts would contain a unit vector $`y`$ on the other starts. Taking the real part of $`\langle (zI-T_x)P_m y,y\rangle`$ gives $`1-\eta\le ma/n`$, a contradiction.

At an exceptional start, $`8\|v_l\|^2\le\sum_{j<m}(1-\cos(2\pi lx^j/p))<n\ln(1/\eta)\le4am`$. The shortest-vector bound gives the second line of (1). For the first line take $`k=\lceil C_1\ln(2/a)\rceil`$ with an absolute $`C_1`$ large enough to give $`e^{-c_0 k}\le a/2`$. Each exceptional start contributes at least $`e^{-kam}`$ to the Gaussian sum. Its count is at most $`\exp[O(am\ln(2/a))]`$, as claimed.

## A contraction estimate with the one-sided path constant

Write $`s_m=2\sin(\pi/(4m+2))`$ for the least singular value at a unit probe of the unweighted shift on a path of $`m`$ vertices. If $`A`$ is any contraction with $`\|A^m\|\le\eta<1`$, then
```math
 \|(zI-A)^{-1}\|\le
   \frac{s_m^{-1}+m\eta/(1-\eta)}{\sqrt{1-\eta^2}} .                    \tag{2}
```
It suffices to replace $`A`$ by $`\bar z A`$ and use probe one. For $`\Delta=(I-A^*A)^{1/2}`$ the map $`Vv=(\Delta A^jv)_{j\ge0}`$ is isometric by telescoping, since $`\|A^j\|\to0`$. It intertwines $`A`$ with the backward shift. Put $`R=(I-A)^{-1}`$. The first $`m`$ coordinates of $`VRv`$ are the tail sums of $`Vv`$ beginning at those coordinates, by the norm-convergent Neumann series. The contribution from the first block of $`m`$ coordinates of $`Vv`$ has norm at most $`s_m^{-1}\|v\|`$ by the finite path inverse. The block at indices $`km,\ldots,(k+1)m-1`$ has norm at most $`\eta^k\|v\|`$ and contributes at most $`m\eta^k\|v\|`$ for $`k\ge1`$, by Cauchy–Schwarz. Finally the first block of $`VRv`$ has norm at least $`\sqrt{1-\eta^2}\|Rv\|`$. This gives (2). In particular a bound $`\eta=o(1)`$ retains the asymptotic first path threshold $`\pi/(2m)`$. [Finite path inverse and the Dirichlet–Neumann endpoint](the-singular-value-count-as-the-probe-approaches-one.md#two-finite-path-estimates)

## The scale of a small Mahler measure

Suppose $`x`$ reduces a nontorsion algebraic unit of degree $`d`$ and logarithmic Mahler measure $`H\to0`$, with $`d\ln(2Q)=o(Q)`$. For each fixed $`b>0`$, put $`m=\lfloor bQ/H\rfloor`$. Then at every such reduction,
```math
   \frac{\ln(1+N_x(s_m))}{Q}\longrightarrow(1-b)_+.                     \tag{3}
```
There is a relative estimate at shorter widths. If $`b\to0`$, $`H=o(b)`$ and $`d\ln(2Q)=o(bQ)`$, then
```math
       \ln\frac p{1+N_x(s_m)}=(1+o(1))bQ .                                \tag{4}
```
Thus the coefficient $`\pi/2`$ in the singular threshold also determines its counting exponent when $`b`$ shrinks. Both estimates survive deletion of any bounded number of physical vertices by rank comparison.

For the upper bound in (3) fix $`0<h<\min(b,1)`$. For (4) take $`h=(1-\epsilon)b`$ with a fixed $`0<\epsilon<1`$. Write $`j=\lfloor hQ/H\rfloor`$, $`L=(h/H)^{1/4}`$, $`t=HL`$ and $`\eta=e^{-L}`$. In both cases $`L\to\infty`$ and $`t\le1`$ eventually. A start with product of the first $`j`$ sparse weights exceeding $`\eta`$ has $`\|v_l^{(j)}\|^2\le nL/8`$, using its first $`j`$ centered phases. The all-prime Gaussian calculation at the reducing unit gives
```math
 \frac1p\sum_l\exp[-t\pi^2\|v_l^{(j)}\|^2]\le\exp[-(1-o(1))Hj].
```
Indeed the rate in that calculation is $`H(1-o(1))`$ when $`t/H\to\infty`$. Its finite transfer only requires $`(j\lceil Q^2\rceil)^d e^{jH}<p`$; here $`jH\le hQ`$, and $`d\ln(j\lceil Q^2\rceil)=O(d\ln(2Q))`$ by Dobrowolski's bound $`1/H\ll(\ln(2d))^3`$. Truncating the Gaussian as in the cited proof changes its log moment by $`O(je^{-Q})`$. Markov's inequality now bounds the number of these starts by $`p\exp[-(1-o(1))hQ]`$, since $`tnL/(hQ)=O(\sqrt{H/h})=o(1)`$. Deleting their outgoing edges changes the rank by at most that count and gives an operator $`A`$ with $`\|A^j\|\le\eta`$. By (2) its least singular value at the probe is at least $`(1-o(1))s_j>s_m`$. [Transferred Gaussian estimate](how-many-frequencies-preserve-a-slow-binary-fourier-product.md#gaussian-tests-that-transfer-at-each-prime)

For the lower bound in (3) with $`b<1`$ fix $`b<h<1`$; for (4) take $`h=(1+\epsilon)b`$. At least $`p(c/(jd))^d e^{-jH}`$ starts have all their first $`j`$ phases within $`1/j`$ of zero modulo one. This gives $`p\exp[-(1+o(1))hQ]`$ starts after the dimension cost. Their first $`j`$ sparse prefix products are uniformly $`1-o(1)`$, since their total deficit is $`O(1/(nj))`$. Multiply a length-$`j`$ minimizing path vector by these successive products, including the phase twist for $`z`$. On its first $`j`$ rows the residual is bounded in norm by $`s_j`$. Continue its last entry by the homogeneous recurrence for $`n^5`$ further sites. The uniform sparse mixing bound in the linked proof gives a terminal residual $`O(e^{-c n^2})=o(s_j)`$. The full vector has norm at least $`1-o(1)`$. Its norm ratio is therefore less than $`s_m`$. Taking disjoint windows including their terminal rows costs only a factor $`O(j+n^5)`$ on the frequency cycles, whose lengths exceed $`\sqrt p`$. Thus the logarithmic loss for disjointness is $`O(\ln(2Q))=o(hQ)`$. Let $`h`$ tend to $`b`$ in (3), or $`\epsilon\downarrow0`$ in (4). For $`b\ge1`$ the lower exponent zero in (3) follows from the one added to the count. [Trace boxes](how-many-frequencies-preserve-a-slow-binary-fourier-product.md#the-starts-with-uniformly-small-phases) · [Sparse contraction on all nonzero frequencies](the-spectral-threshold-for-one-expected-noise-step-in-a-binary-window.md#the-heat-integral-and-removal-of-its-regulator)

## A lower bound from the observed collision probability

At any eligible mark put $`E=-\ln\Pr(X_n=X_n')`$ for two independent fair binary endpoints. If $`E=o(n)`$, then for every fixed $`0<a<1`$ and integer $`J>\pi/(2a)`$,
```math
   N_x(a/n)\ge p\,\exp[-JE-O_{a,J}(\ln n)] .                              \tag{5}
```
At width $`j=Jn`$, requiring equality separately in all blocks gives collision probability at least $`e^{-JE}`$. By Fourier inversion at least $`pe^{-JE}/2`$ starts have the ordinary cosine-square product at least $`e^{-JE}/2`$. Their sum of cosine deficits is at most $`2(JE+\ln2)`$, so all sparse prefix products are at least $`1-2(JE+\ln2)/n=1-o(1)`$. The packet and homogeneous continuation used above prove (5). If instead $`a\to0`$ and $`E=o(na)`$, the same argument with $`J=\lceil(1+\epsilon)\pi/(2a)\rceil`$ gives
```math
  \ln\frac{p}{1+N_x(a/n)}
       \le \big(\pi/2+o(1)\big)E/a+O(\ln n).
```
Indeed $`E\ge\ln2`$ by conditioning on one nonzero bit, so $`j=O(n^2)`$ eventually and the disjointness cost remains polynomial. Choose $`\epsilon\to0`$ sufficiently slowly to absorb the loss in the prefix products and the negligible terminal residual. This bound uses the measured modular collision probability directly.
