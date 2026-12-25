# The leading confinement cost for high-dimensional self-avoiding walk

**Partial result, 25 December 2026.** Two independent model reviews examined the written argument. Priority remains unsettled. See https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/CONFINEMENT-AUDIT.md for the record.

Consider strict nearest-neighbor self-avoiding walks on the integer lattice in dimension $`d\ge5`$. Write $`c_n`$ for the number of walks of length $`n`$ from the origin and $`\mu`$ for their connective constant. Let $`\sigma^2>0`$ be the variance **per coordinate** at time one in the Brownian limit of a uniform walk scaled by $`1/\sqrt n`$.

Confine the last $`k`$ coordinates to $`wD`$, where $`1\le k\lt d`$, $`w`$ is a positive integer and $`D`$ is a bounded, connected Lipschitz domain in $`\mathbb R^k`$. Take $`w`$ large enough that the cross section contains a lattice point. Write $`a_n(wD)`$ for the maximum over starting points of the number of walks remaining in the region. Submultiplicativity gives the limit $`\mu(wD)`$ of $`a_n(wD)^{1/n}`$. There is always a straight walk in an unrestricted direction.

**Theorem.** If $`\lambda_1(D)`$ denotes the first Dirichlet eigenvalue of $`-\Delta`$ on $`D`$, then

```math
 \lim_{w\to\infty} w^2\log\frac{\mu}{\mu(wD)}
   =\frac{\sigma^2}{2}\lambda_1(D).
 \tag{1}
```

All logarithms are natural. In particular, confining $`k`$ coordinates to $`w`$ consecutive lattice sites costs $`k\pi^2\sigma^2/(2w^2)+o(w^{-2})`$ in log growth per step. Indeed the open unit cube gives $`w-1`$ sites per coordinate, and shifting $`w`$ by one leaves the limit unchanged.

This is a partial result on the growth constants in https://www.erdosproblems.com/528. It gives the leading error in replacing the lattice by a slab or tube in dimensions at least five. It leaves the exact value of $`\mu`$ and the planar question open.

## The inputs

Write $`c_j(x)`$ for the number of walks from zero to $`x`$ in $`j`$ steps, including the trivial walk. Set

```math
 q_j(x)=\mu^{-j}c_j(x),\qquad
 G(x)=\sum_{j\ge0} q_j(x),\qquad
 G_{>r}(x)=\sum_{j>r} q_j(x).
```

We use three facts about the unrestricted walk.

1. For a constant $`A`$, $`1\le c_n\mu^{-n}\le A`$ for all $`n`$.
2. The uniform walk, linearly interpolated on $`[0,1]`$ and divided by $`\sqrt n`$, converges in law in the uniform topology to Brownian motion with covariance $`\sigma^2 I`$ per unit time.
3. The bubble sum $`\sum_x G(x)^2`$ is finite. In particular $`\|G_{>r}\|_2\to0`$ by dominated convergence.

For the high-dimensional results in items 1 and 2 see Hara and Slade, https://doi.org/10.1007/BF02099530 and https://doi.org/10.1142/S0129055X9200008X. See also Markering, Theorem 1.2, https://arxiv.org/pdf/2410.01507#page=3. The lower bound follows from submultiplicativity. Hara's Theorem 1.1, https://arxiv.org/pdf/math-ph/0504021#page=3, gives $`G(x)=O(|x|^{2-d})`$ at infinity, which suffices for item 3. The proof uses no rate of convergence to Brownian motion.

For a domain $`E`$ as above put $`b(E)=\sigma^2\lambda_1(E)/2`$. Write $`B`$ for the $`k`$-dimensional Brownian motion with that same variance parameter and $`\tau_E`$ for its first exit from $`E`$. We use

```math
 \sup_{x\in E}\Pr_x(\tau_E>T)\le C_E e^{-b(E)T},
 \qquad
 \Pr_y(\tau_E>T,\ B_T\in U)\ge c_{E,y,U}e^{-b(E)T}
 \tag{2}
```

for $`T\ge1`$, fixed $`y\in E`$ and any nonempty open $`U\subset E`$. For the upper estimate, apply the killed heat semigroup for one unit of time after its $`L^2`$ decay for $`T-1`$ units. Its kernel is bounded by the free Gaussian kernel, so the last step is bounded from $`L^2`$ to $`L^\infty`$. For the lower estimate, apply the same smoothing to the spectral expansion of the indicator of $`U`$. The first eigenfunction is positive on the connected domain and the first eigenvalue is simple. The remaining terms decay faster because of the spectral gap. Positivity and continuity for bounded positive times give the remaining constant.

## One block gives the lower bound on the cost

First fix an integer $`T\ge1`$ and let $`w`$ tend to infinity. Put $`m=Tw^2`$. On the time interval $`[0,T]`$ we scale space by $`1/w`$ and time by $`1/w^2`$. For any fixed $`E`$ as above,

```math
 \limsup_{w\to\infty}\mu^{-m}a_m(wE)
 \le A\sup_{x\in E}\Pr_x(\tau_E>T)\le A C_E e^{-b(E)T}.
 \tag{3}
```

Indeed, along a subsequence the maximizing transverse starting points divided by $`w`$ converge in the closure of $`E`$. Convergence of the interpolated walks bounds the limiting probability by that of staying in the closed set $`\overline E`$. Each interpolated segment is within $`1/w`$ of a permitted vertex after scaling, even for a nonconvex domain. Apply the closed-set bound for weak convergence to the paths staying in each fixed closed $`\varepsilon`$-neighborhood of $`\overline E`$, then let $`\varepsilon`$ decrease to zero. A Brownian motion started at a Lipschitz boundary point enters the exterior immediately by the exterior cone condition and Blumenthal's zero-one law. By the strong Markov property the closed-set probability is zero for a boundary start and equals the survival probability for an interior start. The boundary has Lebesgue measure zero, so hitting it first at time $`T`$ contributes nothing.

Now $`\mu(wD)^m\le a_m(wD)`$. Taking logs in (3), dividing by $`T`$ and then letting $`T\to\infty`$ gives the lower bound $`b(D)`$ for the limit inferior in (1).

## Blocks that can follow one another

From here on take $`T\ge2`$. Choose a smooth bounded connected domain $`E`$ with closure inside $`D`$ and fix $`y\in E`$. Choose $`\delta>0`$ small enough that

```math
 y+[-2\delta,2\delta]^k\subset E,\qquad
 \overline E+[-2\delta,2\delta]^k\subset D .
```

Write $`P`$ for projection onto the last $`k`$ coordinates. In each of the $`2^k`$ open orthants choose an open box $`U_s`$ of displacements in that orthant with each absolute coordinate between $`\delta/2`$ and $`\delta`$. For each sign vector $`s`$ let $`\mathcal B_s`$ consist of unrestricted $`m`$-step self-avoiding walks $`\omega`$ from zero satisfying

```math
 \begin{aligned}
 y+P\omega(i)/w&\in E &&(0\le i\le m),
 \\ P\omega(m)/w&\in U_s,
 \\ |\omega_1(i)-i/\sqrt m|&\lt \sqrt m/8 &&(0\le i\le m).
 \end{aligned}
 \tag{4}
```

Let $`\mathcal B`$ be their union. Give each block mass $`\mu^{-m}`$ and write $`\nu`$ for this counting measure. Put $`\rho=e^{-b(E)T}`$. There is a constant $`p>0`$ independent of $`T`$ such that for each fixed $`T`$ and all sufficiently large $`w`$,

```math
 \nu(\mathcal B_s)\ge p\rho\qquad\text{for every }s.
 \tag{5}
```

The transverse Brownian event has probability at least a constant times $`\rho`$ by (2) with endpoint set $`y+U_s`$. The independent first coordinate has a fixed positive probability, by Brownian scaling, of following the open band in (4). Staying in the open domain for a compact time interval, ending in the open box and staying in the open band define an open path event. Apply the lower bound for weak convergence and item 1.

Start at a nearest transverse lattice point to $`wy`$. For $`w\ge1/(2\delta)`$ the scaled rounding error in each coordinate is at most $`\delta`$. If the current scaled displacement from $`y`$ is in $`[-\delta,\delta]^k`$, choose the next orthant opposite its coordinate signs, breaking ties arbitrarily. Adding any displacement from the chosen box keeps the endpoint in this same cube. Translating the whole block by the current displacement keeps it inside $`wD`$.

Place consecutive blocks end to start. Blocks with at least one intervening block are disjoint. In fact their first-coordinate starts differ by at least $`2(7/8)\sqrt m`$, whereas each block stays between $`-\sqrt m/8`$ and $`9\sqrt m/8`$ relative to its own start.

## Intersections near a join

For $`0\le i\le m`$ let $`L_i(x)`$ be the mass of blocks in $`\mathcal B`$ with $`\omega(m-i)-\omega(m)=x`$. Let $`R_i(x)`$ be the mass with $`\omega(i)=x`$. Each is at most $`Aq_i(x)`$ by splitting off the indicated segment and dropping avoidance across the cut. For $`i\le w^2`$ we have the stronger bound

```math
 L_i(x),R_i(x)\le C\rho q_i(x),
 \tag{6}
```

for each fixed $`T`$ and all sufficiently large $`w`$, with $`C=2A^2 C_E e^{b(E)}`$ independent of $`T`$. In the remaining $`m-i`$ steps retain the confinement to $`w(E-y)`$ for the first $`(T-1)w^2`$ steps and drop the other restrictions. The initial point of this part is fixed once the split segment is specified, or is the origin when the split segment is a suffix read backwards. For $`R_i(x)`$ the first retained vertex is $`x`$, so the count vanishes unless $`Px\in w(E-y)`$. For $`L_i(x)`$ the remaining path starts at zero. If it ends at $`z`$, translate the reversed suffix from $`0`$ to $`x`$ by $`z-x`$, matching its endpoint to $`z`$. The maximal normalized count of the confined part is at most $`2AC_E e^{b(E)}\rho`$ by (3) applied for time $`T-1`$. The remaining $`w^2-i`$ steps cost at most $`A`$. This proves (6), also for the translated domain.

Call an ordered pair of blocks bad if, after placing the second at the end of the first, some common vertex occurs $`i`$ steps before the end of the first and $`j`$ steps after the start of the second with $`\max(i,j)>M`$. Here $`M`$ is a fixed integer. Its choice must work for arbitrarily large $`T`$.

For either $`L`$ or $`R`$, the sum over all indices is bounded pointwise by $`C\rho G+A G_{>w^2}`$, and the sum over indices greater than $`M`$ by $`C\rho G_{>M}+A G_{>w^2}`$. Count common vertices by their displacement $`x`$ from the join. Summing over the offending index pairs and applying Cauchy–Schwarz bounds the product mass of bad pairs by

```math
 2\big(C\rho\|G_{>M}\|_2+A\|G_{>w^2}\|_2\big)
  \big(C\rho\|G\|_2+A\|G_{>w^2}\|_2\big).
 \tag{7}
```

Choose $`M`$ so large that $`2C^2\|G_{>M}\|_2\|G\|_2\lt p^2/32`$. For each fixed $`T`$ the expression in (7) is then at most $`p^2\rho^2/16`$ for all sufficiently large $`w`$. The factor $`\rho`$ in both estimates in (6) is what lets $`M`$ stay fixed as $`T`$ increases.

Delete each block whose bad successors have mass greater than $`p\rho/4`$ in the original family. The deleted mass is at most $`p\rho/4`$. Each surviving block has good surviving successors of mass at least $`p\rho/2`$ in **every** orthant, by (5). This also bounds below the available mass for the first block. Thus for every integer $`r\ge1`$ there are at least

```math
 (p\rho\mu^m/2)^r
 \tag{8}
```

ordered sequences of $`r`$ blocks obeying the transverse rule with all consecutive pairs good.

## Trimming and counting

Take $`m>2M`$. At each join choose the first vertex along the earlier block that belongs to the later one. Keep the earlier block up to that vertex and the later block from that vertex on. At most $`M`$ steps are lost on either side. Both cuts on any one block occur in the correct order. The choice of the first meeting on the earlier block excludes any other intersection of the retained pieces. Nonconsecutive pieces are disjoint by (4). We obtain one confined self-avoiding walk of length at most $`rm`$.

Record for each block its two deleted lengths and the ordered step directions deleted at each end. This costs at most

```math
 H=(M+1)^2(2d)^{2M}
```

possibilities per block. The records specify the lengths of the consecutive retained pieces. Reading their steps in the output and restoring the recorded steps recovers the entire ordered sequence of blocks. The initial point is fixed. Consequently

```math
 (p\rho\mu^m/(2H))^r\le\sum_{j=0}^{rm} a_j(wD).
```

For fixed $`w,T`$, take $`r`$th roots and let $`r\to\infty`$. The right side after taking roots tends to $`\mu(wD)^m`$, since $`\mu(wD)\ge1`$. It follows that

```math
 \limsup_{w\to\infty} w^2\log\frac{\mu}{\mu(wD)}
 \le b(E)+\frac{\log(2H/p)}{T}.
```

Let $`T\to\infty`$. Finally choose $`E`$ with $`\lambda_1(E)`$ arbitrarily close to $`\lambda_1(D)`$ from above. The Rayleigh quotient permits smooth compactly supported test functions in $`D`$, and a smooth connected subdomain compactly contained in $`D`$ can contain any one such support. Cover the support by finitely many closed balls inside $`D`$ and join them by paths in $`D`$. Take a smooth cutoff supported in $`D`$ and equal to one on this connected compact set, then the component containing the set above a regular level between zero and one. This proves (1).
