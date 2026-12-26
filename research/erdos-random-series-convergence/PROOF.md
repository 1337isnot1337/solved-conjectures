# Sharpness of the Dvoretzky–Erdős criterion for random power series

OpenAI Codex and Cinna Davis · 26 December 2026

**Answer to Erdős.** Given a positive nonincreasing sequence $`c_n\to0`$, take

```math
a_n=\sqrt{c_n^2+\frac{1}{n\log(n+1)}}\qquad(n\ge1).
```

Suppose

```math
S_n(c):=\sum_{j=1}^n c_j^2=o\big(\log(1/c_n)\big).
\tag{A}
```

For independent fair signs $`\varepsilon_n`$, almost surely every $`w\in\mathbb C`$ is the ordinary sum of $`\sum_{n\ge1}\varepsilon_n a_n z^n`$ on a set of Hausdorff dimension one in every open arc of the unit circle. The choice of coefficients precedes the signs. The points can depend on the signs and on $`w`$.

Dvoretzky and Erdős proved that if (A) fails, then for each fixed complex sequence with $`|a_n|\ge c_n`$ the signed series almost surely diverges everywhere on the circle. They raised the question of sharpness in 1959, Remark 4.1. In 1964 Erdős asked explicitly whether (A) guarantees a majorant giving at least one convergence point almost surely. See the theorem on pp. 343–344 and remark on p. 346 at <https://static.renyi.hu/~p_erdos/1959-04.pdf#page=1>, <https://static.renyi.hu/~p_erdos/1959-04.pdf#page=2> and <https://static.renyi.hu/~p_erdos/1959-04.pdf#page=4>, and the formulation on pp. 693–694 at <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=2> and <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=3>. Condition (A) is the failure of their condition (3), since the ratio is eventually nonnegative. Equation numbers below are local to this proof.

## Reduction to a theorem on signed trigonometric series

Write $`e(t)=\exp(2\pi i t)`$ and use natural logarithms. Fix any sequence of distinct integers $`\lambda_n`$ in any order and deterministic complex coefficients $`a_n\to0`$.

**Theorem.** Suppose

```math
S_n:=\sum_{j=1}^n |a_j|^2\longrightarrow\infty,\qquad
S_n=o\big(\log(1/|a_n|)\big)\quad(n\to\infty,\ a_n\ne0). \tag{1}
```

There is an event of probability one on which, for every $`w\in\mathbb C`$ and every interval $`I\subset[0,1]`$ of positive length,

```math
\dim_H\left\{t\in I:\lim_{m\to\infty}
\sum_{n=1}^m \varepsilon_n a_n e(\lambda_n t)=w\right\}=1. \tag{2}
```

The event may depend on the two deterministic sequences.

To deduce the answer, first observe that (A) is equivalent to $`S_n(c)=o(\log n)`$. Under (A) let $`m`$ be the last $`j\le n`$ with $`c_j\ge1/n`$. Such an index exists for large $`n`$ and $`m\to\infty`$, since every fixed $`c_j`$ is positive. Then $`\log(1/c_m)\le\log n`$, so

```math
S_n(c)\le S_m(c)+1/n=o(\log n).
```

Conversely $`nc_n^2\le S_n(c)=o(\log n)`$ gives $`\log(1/c_n)\ge(\tfrac12-o(1))\log n`$, proving (A).

The displayed majorant is strictly decreasing, exceeds $`c_n`$ and tends to zero. The added squares sum to $`\log\log n+O(1)`$ through $`n`$ by integral comparison. Thus $`S_n\to\infty`$ and $`S_n=o(\log n)`$. Applying the equivalence to $`a_n`$ gives (1). The power series has radius one, since its coefficients tend to zero and their squares have divergent sum. Take $`\lambda_n=n`$ in (2) and use that $`t\mapsto e(t)`$ is bi-Lipschitz on each interval of length less than $`1/2`$. Every open arc contains the image of such a nondegenerate interval.

The same conclusion holds with any fixed phases on these moduli, or on $`c_n`$ itself if $`\sum_n c_n^2=\infty`$. When $`\sum_n c_n^2\lt \infty`$, equality of moduli already gives almost sure convergence at any one fixed point by the square-integrable martingale convergence theorem. It need not give every value, as $`c_n=2^{-n}`$ shows.

## How the proof works

M. Michelen and M. Sawhney proved dimension one for the set of convergence points when $`\lambda_n=n`$ and $`a_n=o(n^{-1/2})`$. We build on their separation of endpoint control from control of the path, sparse sampling, Gaussian comparison and branching argument. See *Convergent points for random power series on the unit circle*, Theorems 1.1–1.2 and §§2–3, <https://arxiv.org/pdf/2509.02729#page=1> and <https://arxiv.org/pdf/2509.02729#page=2>.

A prescribed sum on a set of dimension one was already known for geometric frequencies $`\lambda_n=q^n`$, integer $`q\ge2`$, even for each deterministic signing. Apply Kakaroumpas and Soler i Gibert, Theorem 1, <https://arxiv.org/pdf/2311.02717#page=3>, to the iterates of $`z\mapsto z^q`$. Their condition $`\sum_n|a_n|=\infty`$ follows from (1) and $`a_n\to0`$.

We group consecutive terms by the largest coefficient still to come. Each block can have large total variance, but the probability of following a prescribed path at a typical angle is much larger than the proportion of strongly correlated pairs of angles. We use this difference to control changes in the mass of intervals as we impose one block of conditions at a time. At each stage we test finitely many approximations to the target. Only after all the estimates hold do we select the target and pass to a limiting measure.

Use Lebesgue measure $`dt`$ on $`[0,1]`$ in §§1–7. Scales $`N`$ run through $`1,2,4,\ldots`$. Every scale sum and product below uses this convention. Constants in the exponential estimates are independent of the frequency locations.

## 1. Contiguous blocks in the original order

Put $`b_n=\max_{j\ge n}|a_j|`$, positive and attained since the coefficients tend to zero and infinitely many are nonzero. Use the finite, possibly empty intervals of indices

```math
B_N=\{n:e^{-2N}\lt b_n\le e^{-N}\},\qquad
V_N=\sum_{n\in B_N}|a_n|^2.
```

These blocks partition a tail in the given order, and $`|a_n|\le e^{-N}`$ throughout $`B_N`$. At the last index $`r`$ of a nonempty block, $`b_r=|a_r|>e^{-2N}`$. Indeed a later maximizer would still be in the same block. Thus $`V_N\le S_r=o(N)`$ by (1), since $`N\le\log(1/|a_r|)\lt 2N`$ and $`r\to\infty`$ along nonempty blocks.

Let $`T_N=\sum_{n:b_n>e^{-N}}|a_n|^2`$. Then $`T_{2N}=T_N+V_N`$ and $`T_N\to\infty`$. Call a scale active if $`V_N\ge N^{-1/2}`$. Infinitely many starting scales $`L`$ satisfy

```math
V_L\ge T_L/\sqrt L,\qquad T_L\ge1,\qquad \frac{T_L}{L V_L}\le L^{-1/2}. \tag{3}
```

Indeed $`T_L\ge1`$ eventually. If the first inequality eventually failed, iterating $`T_{2N}\le(1+N^{-1/2})T_N`$ would bound $`T_N`$, since $`\sum_N N^{-1/2}\lt \infty`$ over powers of two. All starts in (3) are active. At an active scale we will correct the error in the current sum. At other scales we will ask the block to end near zero.

## 2. Block tests

Fix a sufficiently large scale $`N`$ and abbreviate $`V=V_N`$. If $`V=0`$ give the block weight one and target increment zero. Otherwise divide $`B_N`$ into consecutive pieces by ending a piece as soon as its variance (sum of squared moduli) reaches $`N^{-5}`$, and include any leftover. There are $`J\le 1+N^5 V=O(N^6)`$ pieces with variances at most $`2N^{-5}`$. Write $`v_j`$ for cumulative variance and $`Y_j(t)`$ for the partial sum from the start of $`B_N`$ through piece $`j`$, with $`v_0=0,Y_0=0`$. Then $`v_J=V`$.

Take

```math
d=d_N=\max\{N^{-1},(V/N)^{1/4}\}.
```

In particular $`d\to0`$ and $`V/d^2\le\sqrt{NV}=o(N)`$. Choose a smooth function $`\psi:\mathbb C\to[0,1]`$ equal to one on $`|z|\le1/2`$ and zero for $`|z|\ge1`$. For a target increment $`h\in\mathbb C`$, form the weight

```math
F_{N,h}(t)=\mathbf 1_{D_N(t)}
\psi\big(N(Y_J(t)-h)\big)
\prod_{j=1}^J\psi\left(\frac{Y_j(t)-(v_j/V)h}{d}\right). \tag{4}
```

Here $`D_N(t)`$ requires every partial sum inside each piece, starting at its left end, to have modulus at most $`N^{-1}`$. At each fixed $`t`$,

```math
\mathbb P(D_N(t)^c)\le 4J\exp(-N^3/8).
```

Indeed for one real coordinate the increments are $`\varepsilon_n x_n`$ with $`|x_n|\le|a_n|`$. The bound $`\cosh(sx_n)\le e^{s^2x_n^2/2}`$ gives a nonnegative supermartingale by exponentiating $`s`$ times the partial sum minus $`s^2/2`$ times the accumulated squared bounds. Stop at the first crossing of $`u=1/(\sqrt2 N)`$ or the end of the piece. With variance budget $`B=2N^{-5}`$ and $`s=u/B`$, the crossing probability is at most $`e^{-u^2/(2B)}`$. Take both signs of both coordinates and a union over the pieces. We will use this estimate inside expectations at one or two fixed angles.

At points of positive weight, the final block sum differs from $`h`$ by at most $`N^{-1}`$, and **every** partial block sum has modulus at most

```math
|h|+d_N+N^{-1}. \tag{5}
```

Indeed a partial sum consists of the sum through a piece boundary plus a partial sum within the next piece. Both the endpoint bound and (5) persist on taking closure whenever $`h`$ varies continuously with $`t`$.

## 3. A one-point and two-point comparison

For a mesh prefix $`P_j`$ (union of the first $`j`$ pieces) set

```math
A_j(u)=\sum_{n\in P_j}a_n^2 e(\lambda_n u),\qquad
C_j(u)=\sum_{n\in P_j}|a_n|^2 e(\lambda_n u).
```

Call $`t`$ good if $`|A_j(2t)|\le e^{-N/2}`$ for every $`j`$. Let $`E_N`$ consist of pairs $`(t,u)`$ for which $`\max\{|A_j(t+u)|,|C_j(t-u)|\}>e^{-N/2}`$ for some $`j`$. For zero variance every point is good and $`E_N`$ is empty. The bad one-point measure and the two-dimensional measure of $`E_N`$ are each at most

```math
2 J e^N \sum_{n\in B_N}|a_n|^4
\le 2 J V e^{-N}\le e^{-3N/4} \tag{6}
```

for all sufficiently large $`N`$. This follows from Parseval for distinct frequencies and preservation of uniform measure modulo one by the displayed arguments. The good one-point sets are closed and deterministic.

Let $`W`$ be planar Brownian motion with independent real coordinates of variance $`v/2`$ at time $`v`$, so $`\mathbb E|W(v)|^2=v`$. Denote by $`q_N(h)`$ the expectation of the smooth part of (4) evaluated on the vector $`W(v_j)`$. Denote the actual expectation of (4) over the current signs by $`p_N(t,h)`$. Uniformly in fixed targets,

```math
\begin{aligned}
|p_N(t,h)-q_N(h)| &\le e^{-N/3},
\\ \left|\mathbb E[F_{N,h}(t)F_{N,g}(u)]-q_N(h)q_N(g)\right|&\le e^{-N/3}.
\end{aligned} \tag{7}
```

The first line requires a good point. The second requires both points good and $`(t,u)\notin E_N`$.

To justify (7), first remove the indicators at the probability cost already bounded. The remaining test on real vectors of dimension at most $`4J`$ has each partial derivative of order $`r\le3`$ bounded by $`C_r N^r`$. Each coordinate appears in at most two factors, and all undifferentiated factors have modulus at most one. A sign enters along a vector of $`\ell^1`$-norm at most $`4J|a_n|`$. Replace signs one by one by independent standard real Gaussians. Taylor expansion through order two in that scalar variable cancels the first two moments, with total cost at most

```math
C N^3 J^3\sum_{n\in B_N}|a_n|^3\le C N^3 J^3 e^{-N} V .
```

For the resulting Gaussian vector the real covariance of two complex coordinates is determined by expectations of their product and their product with conjugation. At one point these are $`A_{\min(j,k)}(2t)`$ and $`v_{\min(j,k)}`$. Between points they are $`A_{\min(j,k)}(t+u)`$ and $`C_{\min(j,k)}(t-u)`$. Thus each real covariance entry differs by at most $`C e^{-N/2}`$ from that for circular Brownian samples, independent between the two points.

Gaussian interpolation costs at most $`C J^2 N^2 e^{-N/2}`$. In detail, interpolate independent centered Gaussian vectors $`X,Z`$ by $`\sqrt s X+\sqrt{1-s} Z`$. For $`0\lt s\lt 1`$, Gaussian integration by parts gives the derivative of the test expectation as half the sum of covariance differences times expected second partials. This uses only the underlying independent standard normals, so singular covariance matrices are allowed. Integrate using continuity at the endpoints. These errors give (7) since $`J=O(N^6)`$.

## 4. Cost of a prescribed increment

For $`V>0`$,

```math
q_N(h)\ \ge\ c\,\min\{1,(N^2 V)^{-1}\}
\exp\!\left(-C V/d^2-C|h|^2/V\right). \tag{8}
```

Indeed the bridge $`U(v)=W(v)-(v/V)W(V)`$ is independent of $`W(V)`$ by zero covariance. Require

```math
\sup_{0\le v\le V}|U(v)|\le d/4,\qquad
|W(V)-h|\le r=\min\{(4N)^{-1},\sqrt V\}.
```

These conditions make every smooth factor one. Integrating the density $`(\pi V)^{-1}e^{-|z|^2/V}`$ on the indicated disk gives the endpoint factor using $`(|h|+r)^2\le 2|h|^2+2V`$.

The bridge probability is at least the probability that $`W`$ stays in the square $`(-b,b)^2`$ for time $`V`$, where $`b=d/16`$, because then $`\sup|U|\le2\sqrt2 b\lt d/4`$. This last probability is at least $`\exp(-\pi^2 V/(8b^2))`$. In fact $`\phi(x,y)=\cos(\pi x/(2b))\cos(\pi y/(2b))`$ vanishes on the boundary, is at most one inside and equals one at the origin. Independent Gaussian increments make $`\exp(\pi^2 v/(8b^2))\phi(W(v))`$ a martingale. Stop it at the first exit or $`V`$, whichever comes first. This proves (8).

Consequently, whenever $`|h|^2/V=o(N)`$ uniformly over the allowed shifts, (8) and $`V\le N`$ give $`q_N(h)\ge e^{-o(N)}`$. On good points the same holds for $`p_N(t,h)`$ by (7). Define the normalized weight

```math
Z_N(t,h)=F_{N,h}(t)/p_N(t,h).
```

Use it only at good points with allowed shifts. It has expectation one, is between zero and $`e^{o(N)}`$, and by (7) on nonexceptional pairs

```math
\left|\mathbb E[Z_N(t,h)Z_N(u,g)]-1\right|\le e^{-N/4}. \tag{9}
```

Indeed the numerator before division differs from $`p_N(t,h)p_N(u,g)`$ by at most $`3e^{-N/3}`$. On exceptional pairs the crude bound for the left side is $`1+e^{o(N)}`$. For zero-variance blocks take $`Z_N=1`$.

## 5. Tracking all targets with finite grids

Fix a closed interval $`I\subset[0,1]`$ with length $`\ell>0`$ and an integer $`R\ge1`$. Work first with the square $`Q=[-R,R]^2`$ in the complex plane. Let $`L\to\infty`$ through the starting scales of (3). Expose all signs before $`B_L`$, and denote the resulting finite sum by $`P_{\lt L}(t)`$. More generally $`P_{\lt N}`$ denotes the sum strictly before a block, and $`P_{\le N}=P_{\lt 2N}`$ the sum through it.

Start with Lebesgue measure restricted to the closed set

```math
K= I\cap\{t:t\text{ is good at every scale }N\ge L\}
      \cap\{t:|P_{\lt L}(t)|\le 2\sqrt{T_L/\ell}\}.
```

It has mass at least $`\ell/2`$ for every sign prefix when $`L`$ is large. Indeed (6) bounds the union of the bad sets and Parseval gives $`\int_0^1|P_{\lt L}|^2=T_L`$, so the last restriction loses at most $`\ell/4`$.

At each active scale $`N\ge L`$, subdivide $`Q`$ into a grid of squares of side $`1/N`$. The partitions are nested because scale ratios are integers. Assign grid boundaries consistently, for instance by half-open intervals with the last edge included. Each square is a node with a unique parent at the preceding active partition, or the root when the scale is $`L`$. At inactive scales simply carry the current nodes forward without splitting. At any scale $`N`$ there are at most $`4R^2N^2`$ nodes. If the current scale is active, let $`w_N`$ be the center of the node's square.

For each node multiply its parent density $`f_-`$ by

```math
Z_N(t,h_N(t)),\qquad
h_N(t)=
\begin{cases}
w_N-P_{\lt N}(t), & N\text{ active},
\\ 0,& N\text{ inactive}.
\end{cases} \tag{10}
```

Here the initial density is $`\mathbf 1_K`$. Set the product to zero wherever $`f_-=0`$, without computing the ratio there. The signs in the block are independent of the earlier choices. All the shifts are fixed conditional on that past. The densities are measurable, since finite sign averages define the denominators and the prefix sums are continuous functions of the parameter.

We verify by induction that all shifts on the positive parent density satisfy the uniform hypothesis of (9).

* At $`L`$, $`|h_L|\le\sqrt2 R+2\sqrt{T_L/\ell}`$, whose square divided by $`V_L`$ is $`o(L)`$ by (3) and $`V_L\ge L^{-1/2}`$.
* At a later active $`N`$, let $`M`$ be the preceding active scale. Where the parent density is positive, (4) at $`M`$ gives $`|P_{\le M}(t)-w_M|\le1/M`$. The intervening inactive increments sum in modulus to at most $`\sum_{J>M}1/J=1/M`$. Since the centers lie in the same square of side $`1/M`$, $`|h_N|\le(2+\sqrt2)/M`$. Hence $`|h_N|^2/V_N\le16\sqrt N/M^2=o(N)`$, even after an arbitrarily long gap.
* On inactive scales with positive variance the shift is zero.

Thus for $`N\ge L`$ all weights are bounded by $`e^{\eta_L N}`$ for some deterministic $`\eta_L\to0`$ along our starting sequence, uniformly over the scales, nodes, signs and points where used. This follows from (7)–(8) by taking the supremum of the bounds for later scales and including the starting bound. In particular

```math
\|f_-\|_\infty\le e^{\eta_L N}, \tag{11}
```

because the previous dyadic scales sum to less than $`N`$. For a **fixed** sufficiently large $`L`$ we also have $`\|f_-\|_\infty\le e^{o(N)}`$ as $`N\to\infty`$. The initial bound is then a fixed factor, and each later exponent is $`o(J)`$ at scale $`J`$, uniformly over paths. For any $`\delta>0`$ the sum of these exponents for $`J\lt N`$ is at most $`C_\delta+\delta\sum_{J\lt N}J\le C_\delta+\delta N`$. Dividing by $`N`$ and letting $`\delta\downarrow0`$ proves the refinement.

## 6. One event controlling every node

For one node write $`\mu_N=f_-Z_N\,dt`$ and $`\mu_-=f_-\,dt`$. For any fixed interval $`H`$ its mass has conditional expectation $`\mu_-(H)`$ and conditional variance at most $`e^{-N/5}`$ when $`L`$ is large. Indeed the conditional variance is the integral over $`H^2`$ of $`f_-(t)f_-(u)`$ times the conditional covariance of the two weights. By (6), (9) and (11) the absolute bound is

```math
e^{2\eta_L N}
\big[e^{-N/4}+e^{-3N/4}(1+e^{2\eta_L N})\big]\le e^{-N/5}.
```

These bounds are conditional on the past since (7)–(9) hold for any fixed admissible targets at the two points. No independence among nodes is assumed.

Set $`m_N=\lceil e^{N/40}\rceil`$. Test all intervals $`[0,j/m_N]`$, $`0\le j\le m_N`$, at every node at this scale. By conditional Chebyshev and a union bound the probability that any tested mass changes by more than $`e^{-N/40}`$ is at most

```math
4R^2N^2(m_N+1)e^{-N/5+2N/40}\le 12R^2N^2 e^{-N/8}.
```

Averaging over the past and summing these bounds over dyadic $`N\ge L`$ gives a bound tending to zero with $`L`$. On the complementary event, of probability $`1-o_L(1)`$, monotonicity of the two cumulative functions extends each estimate to all $`x\in[0,1]`$. For $`a\le x\le b`$ between adjacent grid points, bracket the new cumulative mass at $`x`$ by its values at $`a,b`$. The extra error is bounded by the parent mass of the grid cell, at most $`\|f_-\|_\infty/m_N`$, which by (11) gives

```math
\sup_{0\le x\le1}|\mu_N([0,x])-\mu_-([0,x])|\le e^{-N/50} \tag{12}
```

for every node once $`L`$ is large. Indeed $`e^{-N/40}+e^{(\eta_L-1/40)N}\le e^{-N/50}`$ for large $`L`$ since $`\eta_L\to0`$.

## 7. Passing to every complex value

On the event defined by these countably many tests, take any $`w\in Q`$ and follow its cells. By (12) the cumulative functions converge uniformly to a continuous nondecreasing function starting at zero. The resulting nonatomic measure $`\mu`$ has mass at least $`\ell/2-\sum_{N\ge L}e^{-N/50}\ge\ell/4`$. It is supported on $`K`$ and satisfies all the closed constraints (5) and the endpoint bounds along this path in the sense that every point of the support obeys them. Indeed each later measure is carried by their finite intersection, and weak convergence preserves concentration on each such closed set. Equivalently, every open interval disjoint from a particular closed constraint has zero limiting mass. The zero extension of the density in (10) prevents any later step from restoring an excluded point.

At active scales $`N`$, $`|P_{\le N}-w|\le (1+\sqrt2)/N`$ on that support. At intervening endpoints the accumulated inactive increments after the last active $`M`$ are bounded by $`1/M`$. There are infinitely many active scales by (3). More explicitly, at the beginning of any later nonempty block $`B_N`$, let $`M\lt N`$ be the most recent active scale. The distance to $`w`$ is at most $`(2+\sqrt2)/M`$. Combining (5) with the shift bound of §5 gives

```math
\max_{k\in B_N}\left|\sum_{n\le k}\varepsilon_n a_ne(\lambda_n t)-w\right|
\le (4+2\sqrt2)/M+d_N+1/N.
```

Here $`M\to\infty`$ with $`N`$, even when gaps between active scales are unbounded. This proves ordinary convergence in the given order.

For any interval $`H\subset[0,1]`$ of sufficiently small length $`r>0`$, choose the least dyadic $`N\ge100\log(1/r)`$. Then $`N\lt 200\log(1/r)`$. Compare with the parent just before $`N`$. Taking differences at the two endpoints of $`H`$ costs twice the cumulative discrepancy. By (12) and the fixed-$`L`$ refinement of (11),

```math
\mu(H)\le r e^{o(N)}+2\sum_{J\ge N}e^{-J/50}
\le C_s r^s\qquad(0\lt s\lt 1).
```

Indeed $`r e^{o(N)}=r^{1-o(1)}`$ and the second term is $`O(r^2)`$. By covering its support with intervals and summing this estimate, the support has Hausdorff dimension one. This proof provides such a measure for every path, without taking an uncountable intersection of probability-one events.

For fixed $`I,R`$ the union of the good events from §6 over the permissible starting scales $`L`$ has probability one, since their probabilities tend to one. Intersect over positive integer $`R`$ and closed intervals with rational endpoints of positive length. Every nondegenerate interval contains one of them, proving (2).

## Appendix

The proof of (2) and the answer to Erdős are complete above. The next two sections allow the target to depend on the angle. The last gives a shorter route to existence alone.

### 8. Agreement with every Baire class one function

In (2) one can simultaneously replace $`w`$ by **every** pointwise limit $`g:[0,1]\to\mathbb C`$ of continuous functions. The limit must be finite at every point but may be unbounded, and convergence need only hold pointwise. The choice of $`g`$ may depend on the signs.

Use the same $`K`$, scales and estimates. Replace the subdivision of the target square by the following choices at each active scale. Fix a uniformly dense sequence of continuous functions in $`C([0,1],\mathbb C)`$, beginning with zero, for instance polynomials with rational real and imaginary coefficients. Give each parent a child for each of the first $`N`$ functions whose sup norm is at most $`N^{1/8}`$, retaining the full history. Write $`g_N(t)`$ for the function at that child and replace the center $`w_N`$ by $`g_N(t)`$ in (10). Inactive scales still have one child and zero shift. The node count through $`N`$ is at most $`\prod_{L\le J\le N,\ J\ \mathrm{dyadic}}J=\exp(O((\log N)^2))`$. This count is absorbed in the exponential probability estimate in §6.

At $`L`$ the shift bound becomes $`L^{1/8}+2\sqrt{T_L/\ell}`$. At each later active scale the bound becomes $`2N^{1/8}+2/M`$, with $`M`$ the preceding active scale. Dividing the squared bounds by the respective variances still gives $`o(N)`$, since $`N^{1/4}N^{1/2}=N^{3/4}`$ and (3) holds. All endpoint and block inequalities use continuous functions of $`t`$, so the support argument is unchanged.

For any specified $`g=\lim_i u_i`$ pointwise, with $`u_i`$ continuous, choose list entries $`v_i`$ within $`1/i`$ uniformly of $`u_i`$. Each $`v_i`$ is available at all sufficiently large active scales. Choose strictly increasing finite thresholds tending to infinity and use $`v_i`$ from its threshold to the next. Use zero before the first threshold. Then $`g_N(t)\to g(t)`$ pointwise along active scales. For any $`t`$ in the limiting support,

```math
|h_N(t)|\le |g_N(t)-g_M(t)|+2/M\longrightarrow0
```

along later active scales. This estimate holds pointwise on the support. Thus (5) again controls all intermediate partial sums and gives convergence to $`g(t)`$. The one event controlling all finite nodes was obtained before selecting $`g`$, proving simultaneous agreement of dimension one.

This cannot be extended to **all** Baire class two targets simultaneously. For any outcome let $`P_n`$ be its ordinary partial sums. The set

```math
A=\bigcup_{m\ge1}\bigcap_{n\ge m}\{t:|P_n(t)|\le1/2\}
```

is a countable increasing union of closed sets. Its indicator is of Baire class at most two, since indicators of closed sets are decreasing limits of continuous functions obtained using distance to the set (the empty case is constant). At a convergence point in $`A`$ the limit has modulus at most $`1/2`$, so it cannot equal one. Off $`A`$ a convergent series cannot have limit zero. There is no agreement point at all for this indicator. On the event just proved, it therefore has Baire class exactly two.

### 9. A fixed compact set of positive dimension

Suppose $`\lambda_n=n`$, $`a_n>0`$ decreases to zero and (1) holds. Fix in advance a compact $`E\subset[0,1]`$ with $`\dim_H E>0`$. Almost surely, simultaneously for every Baire class one $`g:E\to\mathbb C`$, its agreement set in $`E`$ has dimension $`\dim_H E`$. This covers the augmented majorant for every $`c`$ satisfying (A), and $`a_n=c_n`$ if also $`\sum_n c_n^2=\infty`$. It does not assert one event for all choices of $`E`$.

Fix $`0\lt \sigma\lt \dim_H E`$ and a Frostman probability measure $`\nu`$ on $`E`$ with $`\nu(H)\le D |H|^\sigma`$ on intervals. Replace Lebesgue measure in the starting density and all mass calculations by $`\nu`$. Here are the changes needed.

1. For any prefix of a block the sums defining $`A_j`$ and $`C_j`$ coincide. Summation by parts and the geometric sum bound give $`|A_j(x)|\le C e^{-2N}/\mathop{\mathrm{dist}}(x,\mathbb Z)`$ when $`x\notin\mathbb Z`$. This uses the nonincreasing weights $`a_n^2`$ and only their first value in the prefix. Hence the bad points require $`2t`$ within $`C e^{-3N/2}`$ of an integer. For bad pairs, at least one of $`t-u,t+u`$ is that close. For each fixed $`t`$ the latter condition restricts $`u`$ to a bounded number of intervals of that order of length. The two exceptional measures in (6), now for $`\nu`$ and $`\nu\otimes\nu`$, are $`O_D(e^{-3\sigma N/2})`$. The pointwise comparisons (7)–(9) are unchanged.

2. Instead of Parseval for the initial prefix, $`\mathbb E\int |P_{\lt L}|^2\,d\nu=T_L`$ by sign independence. Put $`H_L^2=\sqrt{(1+T_L)L V_L}`$. Then $`H_L^2/(L V_L)\to0`$ and $`T_L/H_L^2\to0`$. By Markov and Fubini the $`\nu`$-mass where $`|P_{\lt L}|>H_L`$ exceeds $`1/4`$ with probability at most $`4T_L/H_L^2=o(1)`$. On the complementary event use this cutoff in $`K`$ with $`E`$ in place of $`I`$. The initial mass is at least $`1/2`$ for all sufficiently large $`L`$. The shift estimate is preserved. Condition only on the prefix signs. To get an unconditional failure bound add $`4T_L/H_L^2`$ to the subsequent bounds on good prefixes.

3. Use a dense sequence in $`C(E,\mathbb C)`$ as in §8, with the norm taken on $`E`$. Closed constraints and continuity now hold relative to this compact set. With $`a=\min(1/4,\sigma)`$, the conditional variance bound in §6 is at most $`e^{-aN/2}`$ for large $`L`$. Put $`b=a/16`$, take a grid of $`\lceil e^{bN}\rceil`$ equal intervals and discrepancy threshold $`e^{-bN}`$. The failure probability at each scale is at most $`\exp((-a/2+3b)N+o(N))`$, summable. Between grid endpoints the parent mass is at most $`D e^{\eta_L N-b\sigma N}`$. Thus the cumulative discrepancy is at most $`e^{-\kappa N}`$ with $`\kappa=b\sigma/2`$ for all sufficiently large $`L`$.

   More explicitly, the variance is bounded by $`e^{2\eta_LN}[e^{-N/4}+O_D(e^{-3\sigma N/2})(1+e^{2\eta_LN})]`$, and $`\eta_L\to0`$ for the modified shifts. The nonatomic measure $`\nu`$ ensures continuous cumulative functions.

4. For an interval $`H`$ of length $`r`$, choose $`N`$ least dyadic with $`N\ge (2/\kappa)\log(1/r)`$. Section 7 now gives $`\mu(H)\le D r^\sigma e^{o(N)}+O(r^2)`$, and hence dimension at least every $`s\lt \sigma`$. The same union over starts as in §7 gives probability one for this $`\sigma`$. Intersect the resulting probability-one events along a countable sequence $`\sigma\uparrow\dim_H E`$. The upper bound follows from containment in $`E`$.

### 10. Existence without specifying a value

If only an ordinary convergence point is wanted, use §§1–4 with $`h=0`$ throughout and no active-scale condition. Start at any large dyadic $`L`$ on the deterministic compact set of points of a fixed closed interval $`I`$ of length $`\ell>0`$ that are good at every scale $`N\ge L`$. By (6) this set has measure at least $`\ell/2`$. Use the product of normalized weights against this restricted Lebesgue measure. For the total mass, the conditional variances of the increments are at most $`e^{-N/5}`$ by exactly the integral in §6, now with only one node and no target dependence. The probability that any increment has absolute value greater than $`e^{-N/40}`$ is at most $`\sum_{N\ge L}e^{-3N/20}=o(1)`$ over dyadic scales. Otherwise positive mass persists through every finite stage. The compact sets satisfying all the weak endpoint and within-block inequalities (5) through each stage are therefore nested and nonempty. Their intersection gives one point. The block totals are absolutely summable there since $`\sum_N1/N\lt \infty`$ on dyadic scales, and intervening errors tend to zero. Taking the union over starting scales proves almost sure existence. This deduction uses only the block estimates and compactness.
