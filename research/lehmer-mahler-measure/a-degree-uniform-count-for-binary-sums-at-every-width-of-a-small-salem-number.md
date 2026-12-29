# A degree-uniform count for binary sums at every width of a small Salem number

Let $`1\lt\beta\le 2^{1/3}`$ be a Salem number, with degree $`d`$, $`H=\ln\beta`$ and $`u=d-2=2s`$. Put $`S_n(t)=\{\sum_{i=0}^{n-1}e_i t^i:e_i\in\{0,1\}\}`$. For every $`n\ge1`$, every prime $`p`$ and every root $`x\in\mathbb F_p`$ of its minimal polynomial, with absolute implied constants,

```math
 \begin{split}
 \ln |S_n(\beta)| &= nH+u\ln n+O(d\ln(2d)),
 \\ \ln |S_n(x)| &=\min\{\ln p,nH+u\ln n\}+O(d\ln(2d)).
 \end{split}                                                         \tag{1}
```

The constants are independent of the angles, the width, and the order of the reduction. The [fourth-moment steering estimate](a-degree-uniform-steering-radius-for-binary-sums-at-a-small-salem-number.md) gives a larger neutral target ball with an error depending on a four-angle denominator. Here each neutral coordinate has its own final error.

## A block with three choices of the balancing residue

Choose one root $`z_j`$ from each neutral conjugate pair. Let $`\delta_j`$ be the minimum of one and its distances to all other neutral roots, including its inverse. The inverse has the same nearest-neighbor distance. Use the real Euclidean structure on $`\mathbb C^s`$. Signs will be assigned at all positions. In Horner order a block with local polynomial $`F`$ of width $`W`$ sends the real state to $`\beta^W y+F(\beta)`$ and the neutral vector to $`z^W Z+F(z)`$, coordinatewise.

Put $`G=\lceil(\ln4)/H\rceil`$ and $`R=\beta^2`$. Fix a nonempty set of active conjugate pairs with $`\delta_j\ge\delta`$ and an integer $`b\ge1000d(G+\delta^{-1})`$. Use $`W=3b+G`$ consecutive sites. For a residue $`j\in\{0,1,2\}`$, freely assign all signs at exponents below $`3b`$ outside residue $`j`$. Reserve the bulk exponents of residue $`j`$ and the entire top $`G`$ sites for real balancing. Write $`B`$ for the sum of the weights $`\beta^i`$ at the reserved sites and $`A`$ for the sum at all the other sites. Then

```math
 B-A\ge\frac{\beta^W(1-2\beta^{-G})}{\beta-1}
       \ge R\beta^W,\qquad R(\beta-1)\le2-2^{2/3}\lt1/2.              \tag{2}
```

The first inequality counts only the top sites positively and bounds the entire bulk negatively. The second uses $`\beta^3\le2`$ and monotonicity of $`\beta^2(\beta-1)`$. The reserved weights start at $`\beta^j\le R`$ and have successive ratios at most $`\beta^3\le2`$, including the transition to the top sites. Their signed sums fill $`[-B,B]`$ to within $`R`$. Indeed if the ordered weights are $`a_i`$, then $`a_{i+1}-\sum_{h\le i}a_h\le a_i-\sum_{h\lt i}a_h\le a_1`$. Inductively the two sign translates of the previous finite sumset have no gap larger than $`2a_1`$, including a possible gap between their convex hulls. The extreme endpoints are attained. By (2), from any $`|y|\le R`$ and **every** freely assigned bulk signed sum $`v`$, the target $`-\beta^W y-v`$ lies in $`[-B,B]`$. Choose the reserved signs to finish in $`[-R,R]`$. All positions now have exactly one sign. Individual signs between full blocks also preserve this interval since $`(\beta-1)R\le1`$.

For a unit vector $`w`$ in the active coordinates let $`f_h=\langle w,z^h\rangle`$ on those coordinates. Its exponential expansion over the active roots and their inverses has coefficient square sum $`1/2`$ and absolute coefficient sum at most $`\sqrt d`$. The ratio of any distinct frequencies has distance at least $`\delta`$ from one. Geometric summation of the cross terms gives

```math
 \frac1{3b}\sum_{h=0}^{3b-1}|f_h|^2\ge\frac12-\frac{2d}{3b\delta}
 \ge .49,\qquad
 \frac1{3b}\sum_{h=0}^{3b-1}|f_h|\ge\frac{.49}{\sqrt d}.              \tag{3}
```

For each choice of reserved residue set the two free signs in every bulk triple to minimize their final projection onto $`w`$. Choose the reserved signs by the preceding real balancing rule and bound their projections by their absolute values. Averaged over the three choices, the free signs contribute $`-(2/3)\sum_{0\le h\lt3b}|f_h|`$. The reserved signs in the bulk contribute at most $`(1/3)\sum_{0\le h\lt3b}|f_h|`$, and the top guard contributes at most $`G\sqrt d`$. By (3) some choice gives the active displacement $`U=F(z)`$ with

```math
 \langle w,U\rangle\le-g,\qquad g=b/(4\sqrt d),\qquad
 \|U\|\le K=4b\sqrt d .                                                \tag{4}
```

This holds from every real starting state in the interval. Select $`w=z^W Z/\|Z\|`$ when the active residual $`Z`$ at the start of a block is nonzero, and any unit direction otherwise. Squaring the new norm gives a decrease by at least $`g/2`$ whenever $`\|Z\|\ge T=K^2/g=64 b d^{3/2}`$. Below $`T`$ the increase is at most $`K`$. Thus the ball of radius $`T+K`$ is invariant at block ends.

## Successively ending the control of individual coordinates

Take targets $`|\theta|\le R\beta^n`$ and $`|\eta_j|\le n/(1000d)`$. Initialize at $`y=-\beta^{-n}\theta`$ and $`Z_j=-z_j^{-n}\eta_j`$. At a stage with $`N`$ remaining sites put $`N'=\lfloor N/2\rfloor`$. Use the next $`N-N'`$ sites and retain at this stage exactly the pairs satisfying

```math
       N\ge 10^{13}d^3(G+\delta_j^{-1}).                              \tag{5}
```

These sets decrease. At the start of each stage their Euclidean residual norm is at most $`N/(1000\sqrt d)`$, initially by the target radii. To see the induction, if the set is nonempty choose $`b=\lfloor N/(10^9d^2)\rfloor`$ and let $`\delta`$ be its smallest gap. The block size hypothesis holds by (5). Fill the remainder of length below $`W`$ first with individual signs balancing the real state. This adds at most $`K`$ to the active norm. There are at least $`N/(9b)`$ complete blocks since $`W\le4b`$ and $`N/b\ge10^9d^2`$. Unless the invariant ball is reached, the total decrease is at least $`N/(72\sqrt d)`$, larger than the available initial norm plus $`K`$. At the stage end the active norm is at most $`68 b d^{3/2}\le N'/(1000\sqrt d)`$. Restrict to the next active coordinates to continue. Once none remain active, fill the remaining sites by ordinary real balancing.

When a pair first fails (5), its residual magnitude is at most $`N/(1000\sqrt d)`$ by the preceding stage, also valid initially from the target. Later digits rotate that coordinate without mixing it with any other coordinate, and each remaining sign increases its magnitude by at most one. Its final error therefore satisfies

```math
       |Z_{j,\mathrm{final}}|\le E_j=2\cdot10^{13}d^3(G+\delta_j^{-1}). \tag{6}
```

The final real error is at most $`R`$. These are the errors in the target coordinates since the initial residual evolves by exactly $`n`$ Horner steps. All positions carry one sign, so signed endpoints are an affine image of binary endpoints by multiplication by two and a single fixed translation. Comparing the product volume of the target interval and discs with its cover by the error interval and discs gives

```math
       |S_n(\beta)|\ge\beta^n\prod_{j=1}^s
                      \left(\frac{n}{1000d E_j}\right)^2.              \tag{7}
```

## The product of the errors and reduction modulo a prime

Each unit-circle root has a nearest unit-circle neighbor adjacent to it around the circle. Keep the adjacent edges of length below one. They split into at most three matchings, and a chosen nearest edge is counted at most twice by its endpoints. For any such matching $`\mathcal M`$ take the Vandermonde matrix of all $`d`$ conjugates. For each edge $`a,b`$ subtract the column at $`b`$ from the column at $`a`$. This makes a column of norm at most $`d^{3/2}|a-b|`$. Every other column at $`z`$ has norm at most $`\sqrt d\max(1,|z|)^{d-1}`$. The absolute determinant is at least one by the nonzero integer discriminant. Hadamard's inequality gives

```math
 \sum_{\{a,b\}\in\mathcal M}\ln\frac1{|a-b|}
    \le (d/2+|\mathcal M|)\ln d+(d-1)H .
```

Consequently $`\sum_j\ln(1/\delta_j)\ll d\ln(2d)+dH`$. Dobrowolski's lower bound for nontorsion algebraic integers gives $`\ln(2/H)\ll\ln(2d)`$ with an absolute constant. Since $`G+\delta_j^{-1}\le(1+G)/\delta_j`$, (6) now gives $`\sum_j\ln E_j=O(d\ln(2d))`$. Equation (7) proves the native lower bound. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

Finally any nonzero difference of binary endpoints has contracting absolute value at most $`2/H`$ and neutral absolute values at most $`n`$. If it vanishes at a reducing root $`x`$, its nonzero integral norm is divisible by $`p`$. The expanding values in one residue fiber are thus separated by at least $`pH/(2n^u)`$ in an interval of length at most $`\beta^n/H`$. The maximum fiber size is at most $`1+2\beta^n n^u/(pH^2)`$. Using one in place of $`p`$ gives the native upper bound $`1+2\beta^n n^u/H^2`$. These two inequalities, the trivial finite upper bound $`p`$, (7), and $`\ln(2/H)\ll\ln(2d)`$ give (1).

## A factorial and discriminant bound at each finite width

Let $`P`$ be the minimal polynomial and put $`D=|\mathrm{disc}(P)|`$. For $`n\ge d`$ we have the additional upper bound

```math
 |S_n(\beta)|\le
 \min\!\left\{2^n,
 \frac{2^d\beta^{n+1}n^u}{(\beta-1)^2\sqrt{u!D}}\right\}.               \tag{8}
```

Every prime-field reduction satisfies the same upper bound, also capped at $`p`$. Thus at each width starting at the degree the upper estimate carries the factorial and discriminant of the [large-width geometric coefficient](how-many-order-points-inside-the-salem-binary-zonotope-are-represented.md#evaluating-the-geometric-factor-to-exponential-order), with an additive loss of at most $`d\ln2`$ in the logarithm.

Use the real embedding coordinates of $`O=\mathbb Z[\beta]`$ with one complex plane per conjugate pair, so its covolume is $`\Delta=2^{-u/2}\sqrt D`$. The zonotope $`B_n`$ is the sum of the segments from zero to its $`n`$ embedding columns. The first $`d`$ columns form an integral power basis. Their half-open parallelepiped lies in $`B_n`$ and its translates by distinct binary endpoints have disjoint interiors. All these translates lie in $`B_n+B_n=2B_n`$. It follows that $`|S_n(\beta)|\Delta\le 2^d\mathrm{vol}(B_n)`$. The factor $`2^d`$ is exact in this step when $`n=d`$.

The volume is the sum of all absolute $`d`$-column determinants. Expand in the two real rows and sum their weights over their distinct assigned sites. The sum is at most $`(\sum_{i=0}^{n-1}\beta^i)(\sum_{j=0}^{n-1}\beta^{-j})\le \beta^{n+1}/(\beta-1)^2`$. At any such pair of sites the remaining sum of absolute neutral minors is bounded by the sum over all choices of $`u`$ neutral columns. Let $`V`$ be the real $`u`$ by $`n`$ matrix of these columns. Each has squared length $`u/2`$, so $`\mathrm{tr}(VV^{\mathsf T})=nu/2`$. Cauchy–Schwarz, Cauchy–Binet and the arithmetic-geometric mean bound give

```math
 \sum_{|J|=u}|\det V_J|
 \le \sqrt{\binom nu\det(VV^{\mathsf T})}
 \le \frac{n^u}{2^{u/2}\sqrt{u!}} .
```

Dividing the resulting volume bound by $`\Delta`$ proves (8). Reduction can only identify endpoints.

At every $`1\le n\le d`$ the powers are linearly independent over the rationals, so the native size is exactly $`2^n`$. At $`n=d`$ this gives the exact raw discrepancy $`dH+(d-2)\ln d-d\ln2`$ in (1). Thus on any unbounded-degree family within the stated range no uniform replacement of that raw error by $`O(d)`$ is possible. Even at large width, the factorial in (8) alone costs $`\tfrac12d\ln d-O(d)`$ in the logarithm, using $`D\ge1`$ and $`\ln(2/H)\ll\ln(2d)`$. Conversely an unmodified two-sided formula with the factorial and discriminant subtracted cannot hold at every width with error $`O(d)`$ on such a family since already at $`n=1`$ its proposed main term tends to minus infinity at least as fast as $`\tfrac12 d\ln d-O(d)`$, whereas the actual count is two.

All these bounds concern roots of the specified Salem polynomials. At fixed $`\beta`$ and original width $`n=\lceil\log_2 p\rceil`$, distinct native values remain distinct at every sufficiently large reducing prime since the absolute norm of a nonzero difference is $`O_\beta(\beta^n n^u)\lt p`$. Equation (1) gives the resulting exponent $`\ln|S_n(x)|/\ln p\to H/\ln2`$. A normalized error uniform in the degree for these prescribed sources would still require a positive uniform lower bound for their heights to force a positive exponent here. It would also leave the other high-order multipliers in the prime-field criterion untreated.

## An irreducible cyclotomic obstruction at linear width

A uniform lower bound $`\exp(-Cd)`$ for the represented fraction of the order points in the actual binary zonotope would require an extra hypothesis on the source. For each fixed $`b>1`$ there are primitive roots of unity of orders $`q`$ and degrees $`d=\varphi(q)`$ such that, at the single width $`n=q=(b+o(1))d`$, their sums and their convex hull $`B_q`$ satisfy

```math
 \frac{|S_q(\zeta_q)|}{|\mathbb Z[\zeta_q]\cap B_q|}
   \le \exp\!\left[-\left(\frac{1-1/b}{2}+o(1)\right)d\ln\ln d\right].
                                                                         \tag{9}
```

These are irreducible unit polynomials with simple roots and minimum chordal separation at least $`2\sin(\pi/q)\gg_b1/d`$.

Take $`q=\prod_{y\lt\ell\le y^b}\ell`$ over primes. Write the columns $`1,\zeta_q,\ldots,\zeta_q^{q-1}`$ in the integral power basis of the order, making a real $`d`$ by $`q`$ matrix $`A`$. In these coordinates the order lattice has covolume one. Evaluating the columns at all primitive conjugates gives $`V=V_d A`$ with $`V_d`$ the square Vandermonde on the first $`d`$ powers. Fourier orthogonality gives $`VV^*=qI_d`$. With $`D=|\mathrm{disc}(\Phi_q)|`$, Cauchy–Binet and the zonotope volume formula imply

```math
 \mathrm{vol}(B_q)=\sum_{|J|=d}|\det A_J|
  \ge\sqrt{\det(AA^{\mathsf T})}
  =q^{d/2}/\sqrt D
  =\prod_{\ell\mid q}\ell^{d/(2(\ell-1))}.
```

For the last equality use the cyclotomic discriminant formula, which also follows by differentiating $`\Phi_q(T)=\prod_{m\mid q}(T^m-1)^{\mu(q/m)}`$ at $`\zeta_q`$ and taking the norm. For $`m\lt q`$ the norm of $`1-\zeta_q^m`$ is $`\Phi_{q/m}(1)^{d/\varphi(q/m)}`$, and for squarefree $`q/m>1`$ this is one except when $`q/m`$ is prime.

The columns sum to zero, so $`B_q=-B_q`$. Averaging the number of order points in translates of $`B_q/2`$ over a fundamental cell produces a translate with at least $`2^{-d}\mathrm{vol}(B_q)`$ points. Subtracting one such point puts all these points in $`B_q`$. On the other hand at most $`2^q`$ binary words are available. Mertens' product theorem gives $`q/d\to b`$. The prime number theorem and partial summation give $`\ln q\sim y^b`$ and $`\sum_{y\lt\ell\le y^b}\ln\ell/(\ell-1)=(b-1+o(1))\ln y`$. Hence $`\ln\ln d\sim b\ln y`$, proving (9). The example shows that irreducibility and well-separated angles alone allow a loss larger than exponential in the degree. Whether every Salem source in (1) has occupied fraction at least $`\exp(-Cd)`$ at every width remains open here.

## Two finite-width estimates that would force a Salem gap

The preceding counting theorem does not provide a positive lower bound independent of $`d`$ for $`H`$. A sufficient next target can be stated entirely at widths proportional to the degree. Let $`K_m=|O\cap B_m|`$, and let $`F_m=(\sigma(\beta)^i)_{\sigma,\,0\le i<m}`$ use all $`d`$ complex embeddings. Suppose there are absolute constants $`L\ge1`$, $`C_1,C_2\ge0`$ such that every Salem source in (1) has some integer $`d\le m\le Ld`$ satisfying both

```math
 |S_m(\beta)|\ge e^{-C_1d}K_m,\qquad
 \det(F_mF_m^*)\ge d^d e^{-C_2d}.                                      \tag{10}
```

Then Salem numbers have a uniform gap above one. Both estimates in (10), at a common width, remain unproved here. The second controls the product of all Gram eigenvalues; a bound on only a fixed number of eigenvalues does not supply it.

Here is the full implication. Write $`A_m`$ for the integral power-coordinate matrix, so $`F_m=F_d A_m`$ and $`|\det F_d|^2=D`$. Every nonsingular $`d`$-column parallelepiped of $`A_m`$ lies in $`B_m`$. Its half-open version contains exactly its integer determinant in order points. Cauchy–Binet therefore gives

```math
 K_m\ge\max_{|J|=d}|\det (A_m)_J|
 \ge\sqrt{\frac{\det(F_mF_m^*)}{D\binom md}}.
```

Using (10), $`|S_m|\le2^m`$, and $`\binom md\le(eL)^d`$, we obtain

```math
 \ln d-\frac{\ln D}{d}
 \le 2L\ln2+2C_1+C_2+\ln(eL).                                        \tag{11}
```

Conversely, suppose $`d/D^{1/d}`$ is uniformly bounded on these sources. At $`m=d`$ the closed zonotope is the unit cube in the integral power basis, so $`K_d=|S_d(\beta)|=2^d`$. Also $`\det(F_d F_d^*)=D`$. Thus (10) holds with $`L=1`$, $`C_1=0`$ and an absolute $`C_2`$. Together with (11), this identifies (10) with a uniform bound on $`d/D^{1/d}`$, up to the choice of constants. Whether a Salem gap would imply this discriminant bound is open here.

[Matveev's discriminant refinement of Dobrowolski's theorem](https://doi.org/10.1007/BF02308541) states that for each fixed $`0<\epsilon<2`$ there is $`\delta_0(\epsilon)>e`$ such that

```math
 H\ge(2-\epsilon)\left(\frac{\ln\ln\delta}{\ln\delta}\right)^3,
 \qquad \delta=\max\{d/D^{1/d},\delta_0(\epsilon)\},
```

provided every prime power of the algebraic number retains its degree. A Salem number satisfies this hypothesis: among its conjugates only $`\beta`$ has modulus greater than one, so the conjugate $`\beta^r`$ has only one preimage under any positive power $`r`$. The common multiplicity of the powered conjugates is therefore one. Equation (11) bounds $`\delta`$ above by an absolute constant, so Matveev's theorem gives the asserted positive lower bound for $`H`$. Equivalently, a hypothetical Salem sequence with $`H\to0`$ must make at least one of the two finite-width estimates in (10) fail for every fixed choice of their constants. This criterion addresses the Salem gap; the full Lehmer conjecture also includes other reciprocal signatures. A separate criterion would imply a gap for all nontorsion algebraic units from an occupied-fraction bound at width $`2d`$ in one fixed positive interval of logarithmic measures. [Single-interval occupancy criterion](how-binary-occupancy-in-one-interval-controls-mahler-measure.md).
