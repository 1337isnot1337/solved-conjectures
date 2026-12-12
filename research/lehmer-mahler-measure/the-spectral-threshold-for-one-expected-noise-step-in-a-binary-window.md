# The spectral threshold for one expected noise step in a binary window

For an odd prime $`p`$ put $`n=\lceil\log_2p\rceil`$. On $`\mathbb F_p`$ consider the walk $`v\mapsto xv+Z`$ where $`Z=0`$ with probability $`1-1/n`$ and each of $`Z=\pm1`$ has probability $`1/(2n)`$. In the Fourier basis its operator is $`T e_l=w(l)e_{xl}`$, with
```math
 w(l)=1-\frac{1-\cos(2\pi l/p)}{n}.
```
Use the nonzero Fourier frequencies and let $`C_x(a)`$ count the singular values of $`I-T`$ at most $`a/n`$, with multiplicity. Let $`Y`$ count the distinct ordinary binary sums of $`1,x,\ldots,x^{n-1}`$. For every fixed $`0<a<1`$ and every sequence with $`\mathop{\mathrm{ord}}_p(x)>\sqrt p`$ one has
```math
                 Y=p^{o(1)}\quad\Longleftrightarrow\quad C_x(a)=p^{1-o(1)}.       \tag{1}
```
Consequently, at any one prescribed $`a`$ in this interval, Lehmer's conjecture is equivalent to a uniform bound $`C_x(a)\le p^{1-\epsilon}`$ for some fixed $`\epsilon>0`$. The location of this interval has an unconditional meaning. For each fixed $`A>0`$, at every sufficiently large prime and every such multiplier,
```math
  \sup_{0\le a\le A}\left|
       \frac{n}{p} C_x(a)-\frac{1}{\pi}\sqrt{\max(a^2-1,0)}
                 \right| \ \ll_A\ n^{-1/9}.                               \tag{2}
```
Above one the count has order $`p/n`$, even at multipliers for which the binary sums grow exponentially. Below one (2) alone leaves open the fixed power saving required in (1). Both results also hold uniformly for a probe $`zI-T`$ at any chosen $`|z|=1`$. [High-order binary subset-sum criterion](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md)

## Finite bounds below the threshold

Let $`b`$ be the largest number of sites in the binary window on which the subset sums are all distinct. For each $`0<a<1`$ there are positive constants $`c_a,C_a,\delta_a`$ and a positive integer $`K_a`$ such that for all sufficiently large eligible primes,
```math
 C_x(a)\le C_a n p\,e^{-c_a b},
 \qquad
 \ln Y\le\delta_a n\quad\Longrightarrow\quad
       C_x(a)\ge\frac{p}{C_a nY^{K_a}}.                                  \tag{3}
```
For the upper bound choose small fixed $`\delta,\lambda>0`$ so that $`1-e^{-(1-\delta)\lambda}>a\lambda`$ and put $`m=\lfloor\lambda n\rfloor`$. On the Fourier starts with $`m^{-1}\sum_{i<m}\cos(2\pi l x^i/p)\le\delta`$ the norm of $`T^m`$ restricted to those input coordinates is at most $`\eta=\exp(-(1-\delta)m/n)`$. Suppose the low left singular subspace of $`zI-T`$ has dimension exceeding the number of other starts. Take a unit vector $`y`$ in that subspace supported on the good inputs. The polynomial $`P_m=\sum_{j<m}z^{-j-1}T^j`$ has norm at most $`m`$. Taking the real part of the inner product of $`(zI-T)P_m y=y-z^{-m}T^m y`$ with $`y`$ gives $`1-\eta\le ma/n`$, contrary to the choice of parameters.

To count the other starts, cover the original sites by a bounded number of intervals of length $`m`$. One interval contains $`b'\gg_\lambda b`$ of the dissociated sites, which can be shifted into the $`m`$-window by rescaling all their powers. Translate this mask against the window over all $`2m-1`$ offsets. Each window position is covered $`b'`$ times, so at a bad start one translated intersection has cosine sum above $`\delta b'/2`$. Each intersection is still dissociated. For any such set of frequencies $`v_i`$ the mean over $`l`$ of $`\prod_i(1+t\cos(2\pi lv_i/p))`$ is one for $`0<t<1/2`$, by expansion and dissociation. The inequality $`e^{tu}\le (1+tu)e^{2t^2}`$ for $`|u|\le1`$ and a sufficiently small fixed $`t`$ proportional to $`\delta`$ give the upper bound in (3).

For the lower bound take an integer $`K=K_a>4\pi/a`$ and put $`m=Kn`$. Two independent binary words of length $`m`$ agree in value with probability $`u\ge Y^{-K}`$, by requiring agreement in each of the $`K`$ blocks. Thus at least $`pu/2`$ Fourier starts have
```math
 F_m(l)=\prod_{i\lt m}\cos^2(\pi l x^i/p)\ \ge\ u/2,
```
since their full-field mean is $`u`$. At each such start the sum of $`1-\cos(2\pi lx^i/p)`$ is at most $`-2\ln F_m(l)\le2\ln(2/u)`$. Choosing $`\delta_a`$ small makes every prefix product of the sparse-noise weights at least $`1/2`$, by $`\prod_i(1-d_i)\ge1-\sum_i d_i`$. On $`m`$ consecutive sites use the first Dirichlet sine vector with zero values at its two exterior sites. For a unit probe, twist its phases so the constant-shift difference has the same norm as at one. Multiply its entry at each site by the preceding prefix product. The norm remains at least half its original norm. Each difference row, including the two exterior boundary contributions, has modulus at most its unweighted value. The unweighted norm ratio is $`2\sin(\pi/(2m+2))`$, so the scaled packet has ratio less than $`a/n`$. Discard zero and greedily select disjoint supports including the residual rows, losing a factor at most $`2m+3`$. This proves (3), taking $`\delta_a`$ small enough that $`pu`$ tends to infinity. Finally $`2^b\le Y\le\sum_{i\le b}\binom ni`$ by binary shattering. This proves (1) in both directions, including subsequences. [Binary shattering bound](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md#an-upper-bound-from-dissociated-positions)

## The limiting count, including its error at one

Write $`K=n^{1/9}`$, $`m=\lfloor Kn\rfloor`$, $`\rho=1-1/n`$ and $`\tau=n^{-2/9}`$. Under the uniform law on $`l\ne0`$, each partial sum of the first $`j\le m`$ cosines has mean square $`O(j)`$. Indeed the complete-field mean square is $`j/2`$ by character orthogonality, since $`x^i\ne\pm x^{i'}`$ for distinct indices in this range. Removing zero preserves the upper bound. Check partial sums on a mesh of spacing $`\lfloor\tau n/4\rfloor`$. Chebyshev's inequality and the union bound show that, except on a fraction
```math
             O\!\left(\frac{K^2}{n\tau^3}\right)=O(n^{-1/9})
```
of starts, every partial sum has magnitude $`O(\tau n)`$. Between mesh points use the bound one per additional cosine. On each good block, all initial products of $`w(x^i l)/\rho`$ are $`1+O(\tau+K/n)=1+O(\tau)`$, by expanding the logarithm.

Cut each frequency cycle into paths of length $`m`$ and one remaining path of length less than $`m`$. Choose the origin on each cycle by averaging over its cyclic offsets. The expected total number of bad full paths is at most $`O(p n^{-1/9}/m)`$, so some choice attains this bound. The cuts cost $`O(p/m+p/q)`$ in the singular-value count, where $`q`$ is the common orbit length. On a good path the diagonal matrix of initial products conjugates the constant-weight path shift $`\rho U_m`$ to its actual shift. This conjugates their differences from $`zI`$ as well. The singular values change by multiplicative factors between $`1-O(\tau)`$ and $`1+O(\tau)`$.

Each bad or remaining path of length $`j\le m`$ contributes $`O_A(1+j/n)`$ low singular values. Its shift differs from the unit-weight path shift by norm at most $`2/n`$, and the latter differs from the periodic unit shift by rank one. The periodic singular values are the distances from $`z`$ to the $`j`$th roots of unity. Thus discarding these paths, and the corresponding terms of the constant model, costs $`O_A(n^{-1/9}+Kn/q)`$ after normalization by $`n/p`$. Passing from the good constant paths to periodic paths adds $`O(1/K)`$.

For a constant periodic path the values are $`|z-\rho e^{2\pi i t/m}|`$, $`0\le t<m`$. At cutoff $`a/n`$ the angle about the probe has half-width
```math
 2\arcsin\!\left(\frac{\sqrt{a^2-1}}{2n\sqrt{\rho}}\right)
```
for $`a\ge1`$. Below one the interval is empty. Counting the equally spaced angles differs from $`m`$ times its arc fraction by at most two, including equality at one. After normalization, replacing $`a`$ by $`a(1+O(\tau))`$ changes the limiting profile by $`O_A(\sqrt{\tau})`$ uniformly across the edge. The discretization, path cuts, bad paths and remainders together give (2), since $`K n/q=o(n^{-1/9})`$ at the stated orders. The constant Fourier mode or deletion of a fixed number of physical vertices changes each count by only $`O(1)`$ by the rank inequality, so both conclusions also apply to the punctured walk.

## The heat integral and removal of its regulator

Put $`M=zI-T`$ on the nonconstant frequencies, $`|z|=1`$. At every sequence of high-order multipliers, for every fixed $`t>0`$ and every $`u\ge0`$,
```math
 \frac np\mathop{\mathrm{Tr}} e^{-t n^2 M^*M}
       \longrightarrow \frac{e^{-t}}{2\sqrt{\pi t}},\qquad
 \frac np\mathop{\mathrm{Tr}}(uI+n^2 M^*M)^{-1}
       \longrightarrow \frac1{2\sqrt{1+u}} .
```
The finite resolvent is the integral of the finite heat trace against $`e^{-ut}\,dt`$. The limiting integrals follow from (2) on compact intervals by writing $`a=\sqrt{1+v^2}`$, for which the limiting counting measure is $`dv/\pi`$ on $`v\ge0`$. For the upper tail uniformly in the prime, the norm distance to the plain permutation shift is at most $`2/n`$. Counting its periodic angles shows $`nC_x(a)/p\ll 1+a`$ for all $`a\ge0`$. Integration on dyadic intervals therefore bounds the resolvent tail above $`R`$ by $`O(1/R)`$ and controls the heat tail as well.

For the inverse at $`u=0`$ take $`m=\lceil(\ln p)^2\rceil`$. At these orders the ordinary fair binary endpoint law has relative pointwise error at most $`1/2`$ by width $`m`$. Further independent digits preserve this bound by convolution. Its Fourier modulus is thus at most $`1/2`$ at every nonzero frequency, so the product of the first $`m`$ squared cosines is at most $`1/4`$. The sum of their deficits from one is at least one minus their product, hence at least $`3/4`$. Each sparse-noise weight equals one minus $`2/n`$ times the corresponding deficit. It follows that $`\|T^m\|\le e^{-3/(2n)}`$ on the nonconstant frequencies. Summing the geometric inverse series in blocks of $`m`$ gives $`\|M^{-1}\|\ll nm`$ uniformly in $`z`$. [Pointwise mixing of fair binary digits](how-much-information-the-next-binary-power-adds.md#pointwise-mixing-and-the-effect-of-a-linear-order-cutoff)

The all-prime lower bound $`b\gg n(\ln\ln n/\ln n)^3`$ in (3) gives $`C_x(1/2)\ll_L p n^{-L}`$ for every fixed $`L`$. This absorbs any fixed polynomial in the inverse norm, so the contribution from $`a\le1/2`$ to the normalized inverse trace tends to zero even at $`u=0`$. Together with the upper-tail bound this also proves the second limit along any sequence $`u=u_p\downarrow0`$. [All-prime rank bound at logarithmic width](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

## The physical puncture at zero

At the real probe $`z=1`$, delete the physical state zero, meaning that $`M_\circ`$ is the principal submatrix of $`I-T`$ on the remaining states. There is exactly one singular value below $`n^{-7}`$ for all sufficiently large primes. Writing $`s_*`$ for it, one has $`pn s_*\to1`$ uniformly at the stated high orders. Put $`a_p=(pn s_*)^2`$. Uniformly for real $`u\ge0`$,
```math
 \frac np\mathop{\mathrm{Tr}}(uI+n^2M_\circ^*M_\circ)^{-1}
    =\frac1{2\sqrt{1+u}}+\frac{np}{p^2u+a_p}+o(1),
       \qquad a_p=1+O\!\left(\frac{\ln n}{n}\right).                     \tag{4}
```
At $`u=0`$ the normalized trace is asymptotic to $`np`$. For $`u\to0`$ with $`pu/n\to\lambda\in(0,\infty]`$ it tends to $`1/2+1/\lambda`$, taking $`1/\infty=0`$. It diverges if $`pu/n\to0`$. The exact $`a_p`$ in (4) keeps the bulk error additive even when the single outlier contribution grows.

Let $`P`$ be the orthogonal projection off constants, $`M_0=(I-T)|_{\mathop{\mathrm{ran}}P}`$ and $`G=M_0^{-1}`$. The preceding block contraction gives $`\|G\|=O(nm)=O(n^3)`$ with $`m=\lceil(\ln p)^2\rceil`$. Write $`e_0`$ for the deleted physical state vector and $`v=Pe_0/\|Pe_0\|`$. In the nonconstant Fourier basis, $`v`$ has every coordinate equal to $`(p-1)^{-1/2}`$. If $`u_j`$ is the probability of a sparse-noise return from zero in $`j`$ steps, the convergent inverse series and Fourier inversion give
```math
 A_p=\langle v,Gv\rangle
 =\sum_{j\ge0}\frac1{p-1}\sum_{l\ne0}\prod_{i\lt j}w(lx^i)
 =\sum_{j\ge0}\frac{pu_j-1}{p-1}.
```
In fact $`A_p=n+O(\ln n)`$. For $`1\le j\le n^5<q`$, the probability of no noise is $`(1-1/n)^j`$. Given $`h\ge1`$ noisy times, sample those times in uniform random order, independently of their signs. Once the signs and all but the last sampled time are exposed, at most one of the remaining $`j-h+1`$ positions can complete a return, since the powers are distinct. If $`X\sim\mathrm{Bin}(j,1/n)`$, the unconditional additional return probability is at most $`\mathbb E[(j-X+1)^{-1}]\le[(j+1)(1-1/n)]^{-1}`$, by integrating the binomial generating function of $`j-X`$ from zero to one. Thus through $`n^5`$ the expected contribution beyond the no-noise probabilities is $`O(\ln n)`$, and omitting the constant Fourier character costs $`O(n^5/p)`$. The remaining nonconstant terms sum to $`o(1)`$ by $`\|T^j|_{\mathop{\mathrm{ran}}P}\|\le\exp[-3\lfloor j/m\rfloor/(2n)]`$. Summing the no-noise probabilities proves the claim.

To see why this scalar controls the puncture, put $`R=P|_{e_0^\perp}`$. Since $`I-T`$ vanishes on constants and preserves their orthogonal complement, $`M_\circ=R^*M_0R`$. Moreover $`RR^*=I-(Pe_0)(Pe_0)^*`$ on that complement. It acts by $`1/p`$ on $`v`$ and as the identity on $`v^\perp`$. By polar decomposition $`M_\circ^{-1}`$ is therefore unitarily equivalent to
```math
 \begin{pmatrix}pA_p&\sqrt p\, b^*\\ \sqrt p\, c&D_0\end{pmatrix},
 \qquad G=\begin{pmatrix}A_p&b^*\\c&D_0\end{pmatrix}
 \quad\text{on }\mathbb C v\oplus v^\perp .
```
The first matrix has norm $`pA_p+O(\sqrt p\,\|G\|)`$. Hence $`pn s_*=1+O(\ln n/n)`$. Subtract the rank-one matrix with column $`(\sqrt p,c/A_p)`$ and row $`(\sqrt p A_p,b^*)`$. The remainder has norm at most $`\|G\|+\|G\|^2/A_p=O(n^5)`$. Every other singular value of $`M_\circ`$ is consequently $`\gg n^{-5}`$.

Finally the small-singular-value counts for $`M_0`$ and $`M_\circ`$ differ by at most an absolute constant at each cutoff, by adjoining one scalar coordinate and using the rank inequality. Capping $`(u+(ns)^2)^{-1}`$ at its value at $`s=1/(2n)`$ gives a bounded monotone function of total variation at most four, so the normalized capped traces differ by $`O(n/p)`$ uniformly in $`u`$. For each operator the count below this cutoff is $`O_L(pn^{-L})`$ for every fixed $`L`$. After removing $`s_*`$ from the punctured trace, the polynomial inverse bounds absorb the cost of undoing the cap, uniformly even at $`u=0`$. The preceding bulk limit is uniform for all $`u\ge0`$ by monotonicity, continuity of the limit and its decay at infinity. Adding the single exact summand proves (4).
