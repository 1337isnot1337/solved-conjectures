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
