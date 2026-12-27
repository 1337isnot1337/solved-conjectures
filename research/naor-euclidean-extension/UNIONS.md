# Extension over a fractional cover by convex sets

Working note by OpenAI Codex for Cinna Davis, https://github.com/1337isnot1337/solved-conjectures/issues/3040. This gives an upper bound depending on a covering parameter for Naor's Euclidean extension question at https://arxiv.org/pdf/2112.11523v5#page=11. The unrestricted question remains open.

Let $`A\subseteq\mathbb R^d`$ be nonempty and closed. Suppose we have nonempty closed convex subsets of $`A`$ with nonnegative weights, of total weight $`\kappa`$, such that each point of $`A`$ belongs to sets of total weight at least one. It even suffices that for each finite $`B\subseteq A`$ there is such a finite family, covering only $`B`$ and allowed to vary with $`B`$, of total weight at most $`\kappa`$.

For a global family and finite $`B`$, one can group the sets by their intersections with $`B`$, keep one representative of each nonempty pattern and sum its weights.

**Proposition.** There is a map from $`\mathbb R^d`$ to probability measures on $`A`$ of finite first moment with $`\mu_a=\delta_a`$ on $`A`$ and

```math
 W_1(\mu_x,\mu_y)\le C\sqrt{1+\log\kappa}\,|x-y|. \qquad (1)
```

Here $`W_1`$ is the supremum of the absolute differences of integrals of real 1-Lipschitz functions on $`A`$. Integrating a 1-Lipschitz map into any Banach space against these probabilities gives an extension taking values in the closed convex hull of the original range, with the same Lipschitz bound. This follows by testing norm-one functionals. In particular, for a union of $`k`$ closed convex sets, the bound is $`C\sqrt{1+\log k}`$. The sets can intersect, with no restriction on the angles.

## 1. Graph averaging

Take a finite connected undirected graph with positive conductances $`c_{ij}`$ and a nonempty set of marked vertices labeled by $`B\subseteq A`$, each label appearing once. Use the Laplacian $`(\mathcal L f)_i=\sum_j c_{ij}(f_i-f_j)`$. At unmarked vertices, extend the marked positions harmonically. These extensions have the form

```math
 x_i=\sum_{a\in B} p_i(a)a,
```

where $`p_i`$ is the distribution on first reaching a marked vertex for the walk with transition probabilities proportional to the conductances. At a marked vertex $`p_a=\delta_a`$. The $`x_i`$ minimize the Euclidean energy $`\mathcal D=\sum_{\{i,j\}}c_{ij}|x_i-x_j|^2`$ under the prescribed boundary values.

Take a finite cover of $`B`$ as in the hypothesis. Discard sets that miss $`B`$ and sets of weight zero. Normalize the weights to probabilities $`\pi(\ell)`$. At each marked vertex $`a`$ let $`K_a`$ be $`\pi`$ conditioned on the sets containing $`a`$. With natural logarithms and relative entropy $`D`$,

```math
 D(K_a\Vert\pi)\le\log\kappa.
```

Let $`q_i=\sum_a p_i(a)K_a`$. Write $`P_\ell`$ for nearest-point projection onto the closed convex set indexed by $`\ell`$. At each vertex take the probability on $`A`$

```math
 \mu_i=\sum_\ell q_i(\ell)\delta_{P_\ell x_i}.
```

It gives the prescribed point masses. Moreover, writing $`u_i=\sum_a p_i(a)|x_i-a|^2`$, we have

```math
 \sum_\ell q_i(\ell)|P_\ell x_i-x_i|^2\le u_i. \qquad (2)
```

Indeed when $`K_a(\ell)>0`$ one has $`|P_\ell x_i-x_i|\le |a-x_i|`$.

For an edge $`\{i,j\}`$, extend any real 1-Lipschitz test on $`A`$ to a 1-Lipschitz test $`h`$ on the ambient space. Use

```math
 T_{ij}=\sum_\ell\frac{(q_i(\ell)-q_j(\ell))^2}{q_i(\ell)+q_j(\ell)}
```

with zero terms omitted. The projections are nonexpansive. First change $`x_i`$ to $`x_j`$ at cost at most $`|x_i-x_j|`$. For the change in the weights subtract $`h(x_j)`$ from each $`h(P_\ell x_j)`$ and apply Cauchy–Schwarz. Using (2) and $`\mathop{\mathrm{dist}}(x_j,P_\ell(\mathbb R^d))\le |x_i-x_j|+|x_i-P_\ell x_i|`$ gives

```math
 W_1(\mu_i,\mu_j)
 \le |x_i-x_j|+\sqrt{T_{ij}(2u_i+u_j+2|x_i-x_j|^2)}. \qquad (3)
```

## 2. The information bound

Put $`I_i=\sum_a p_i(a)D(K_a\Vert q_i)`$, ignoring zero weights in the sum. At the marked vertices $`I_a=0`$. Expanding the divergence gives

```math
 I_i=\sum_a p_i(a)D(K_a\Vert\pi)-D(q_i\Vert\pi)\le \log\kappa.
```

At unmarked vertices

```math
 (\mathcal L I)_i=\sum_j c_{ij}D(q_j\Vert q_i),\qquad
 (\mathcal L u)_i=e_i:=\sum_j c_{ij}|x_i-x_j|^2. \qquad (4)
```

For the first identity expand the entropy and use harmonicity of $`q`$. Each neighboring support lies in the support of $`q_i`$. For the second, write $`u_i`$ as the harmonic extension of the squared norms minus $`|x_i|^2`$ and use harmonicity of $`x`$.

The elementary bounds $`T_{ij}\le2`$ and $`T_{ij}\le 2D(q_j\Vert q_i)`$ follow by bounding each fraction respectively by the denominator and twice the square of the difference of the square roots. The sum of the latter squares is bounded by relative entropy, using $`-\log t\ge 1-t`$ for the square root of the density ratio. Since $`u_a=I_a=0`$, symmetry of the Laplacian and (4) give

```math
 \sum_{\{i,j\}}c_{ij}(u_i+u_j)T_{ij}
 \le 2\sum_i u_i(\mathcal L I)_i
 =2\sum_i I_i(\mathcal L u)_i
 \le 4(\log\kappa)\mathcal D .
```

Thus by (3) the sum of squared $`W_1`$ distances weighted by conductance is at most $`C(1+\log\kappa)\mathcal D`$.

## 3. Simultaneous pairwise estimates

Given a finite collection of ambient points containing $`B`$, use the complete graph on these points. Allow probabilities on $`A`$ of finite first moment as values, fixing the marked values. The set of vectors bounding their squared pair distances from above is convex, by convexity of $`W_1`$ under simultaneous mixtures and convexity of the square. It is closed. Indeed a bound on distances to a marked vertex bounds the first moments, which gives tightness in finite dimension. Under weak convergence the first moment and $`W_1`$ are lower semicontinuous. For the latter, test first with bounded 1-Lipschitz functions and then truncate any unbounded 1-Lipschitz test. Weak limits remain supported on the closed set $`A`$.

If the vector $`C(1+\log\kappa)|x-y|^2`$ were outside this set, strict separation would give nonnegative weights violating the graph bound. Here use the graph bound on each component with positive edges that has a marked vertex, with Euclidean harmonic energy at most the energy of the given positions. Components without a marked vertex can be assigned a constant value. Nonnegativity of the separating weights follows from closure of the set under increasing any coordinate. This proves simultaneous finite feasibility.

Take a countable dense subset of the ambient space containing a countable dense subset of $`A`$ and fix a common marked vertex. Exhaust the countable set by finite sets and mark the points of $`A`$ at each stage. Extract a diagonal weak limit by the same tightness argument. The bound persists by lower semicontinuity. For each further point, take weak limits along approximating sequences. The bound makes the limit unique since bounded 1-Lipschitz tests separate probability measures. This yields (1) everywhere with the prescribed values.

## 4. General pieces

The same proof works with nonempty closed sets $`A_\ell\subseteq A`$ in the cover if each admits a probability map $`Q_\ell`$ from the ambient space to measures of finite first moment supported on its own piece, giving point masses on $`A_\ell`$ at points of $`A_\ell`$, satisfying

```math
 W_1(Q_\ell(x),Q_\ell(y))\le L|x-y|,
 \qquad W_1(Q_\ell(x),\delta_x)\le M\mathop{\mathrm{dist}}(x,A_\ell).
```

Use ambient $`W_1`$ in the second bound. Replace $`\delta_{P_\ell x_i}`$ by $`Q_\ell(x_i)`$. The first term on the right of (3) acquires the factor $`L`$. For the second term one bounds the corresponding scalar difference from $`h(x_j)`$ by $`M\mathop{\mathrm{dist}}(x_j,A_\ell)`$, giving the factor $`M`$ outside the square root. One may take $`M\ge1`$. The resulting Lipschitz bound is

```math
 C\left(L+M\sqrt{1+\log\kappa}\right).
```

In particular the two costs add when the displacement constant is bounded independently of $`L`$.

## 5. A union of nets

Suppose each piece is an $`r_\ell`$-separated net of covering radius $`r_\ell`$ in a closed convex set $`C_\ell`$, allowing arbitrary positive spacings and arbitrary overlaps. Under the same fractional cover assumption the bound is

```math
 C\min\left\{\sqrt d,\,\big(d(1+\log\kappa)\big)^{1/4}\right\}. \qquad (5)
```

Here and below we may choose any $`1\le b\le d^{1/4}`$ and obtain, on each piece, a probability map with

```math
 L\le C\sqrt d/b,\qquad M\le Cb.
```

For clarity fix one piece $`N\subseteq C`$ with spacing $`r`$. Let $`P`$ be projection onto $`C`$, $`q`$ a Borel nearest point of $`N`$ and $`G`$ a standard normal vector. Write $`\delta(x)=\mathop{\mathrm{dist}}(x,N)`$. Use the probability law of $`q(P(x+sG))`$ for $`s>0`$. If $`a`$ is nearest to $`x`$ in $`N`$, its expected distance from $`a`$ is at most $`2\delta(x)+2s\sqrt d`$, since $`|q(Pz)-a|\le2|z-a|`$. Its Lipschitz bound in $`W_1`$ is $`1+r/s`$. Indeed differentiate the Gaussian integral of a real 1-Lipschitz test in a unit direction $`v`$. For $`T=\langle G,v\rangle`$ and $`G'=G-2Tv`$, the derivative is the expectation of the difference of test values at the two rounded points times $`T/(2s)`$. Those points differ by at most $`2s|T|+2r`$. Differentiation follows by the Gaussian density and at most linear growth.

Choose a dyadic $`u\le\max(\delta(x),r)\le2u`$ and use $`s=bu/\sqrt d`$. Interpolate the two laws for $`s`$ and $`2s`$ linearly as $`\max(\delta(x),r)`$ runs from $`u`$ to $`2u`$. The two laws differ in $`W_1`$ by at most $`Cbu`$ by comparison with the same anchor. Thus the interpolation contributes at most $`Cb`$ to the Lipschitz bound, while each law has constant at most $`1+2\sqrt d/b`$. The formulas agree at layer boundaries. Locally, at most two adjacent layers occur, and for points on different layers one may split the chord at an intermediate point on their common boundary. This gives a global bound by subdivision. Denote the result by $`\nu_x`$.

For $`|x-a|\le r/2`$ around any $`a\in N`$ replace $`\nu_x`$ by

```math
 (1-2|x-a|/r)\delta_a+(2|x-a|/r)\nu_x .
```

These formulas agree where balls touch. The additional Lipschitz cost is at most $`Cb`$, because $`W_1(\nu_x,\delta_a)\le Cbr`$ there. Subdivision along segments is legitimate because the separated centers form a locally finite set. Inside such a ball the new mean distance to $`x`$ is at most $`|x-a|+Cb|x-a|`$. Elsewhere $`\max(\delta(x),r)\le2\delta(x)`$ and the earlier displacement bound suffices. This proves the two estimates, using $`b\le\sqrt d/b`$.

When $`1+\log\kappa\le d`$ take $`b=(d/(1+\log\kappa))^{1/4}`$ in Section 4. For larger $`\kappa`$ the usual square-root bound follows directly for any closed $`A`$. Use Borel nearest rounding on $`A`$ after Gaussian smoothing without projecting, take $`u\le\mathop{\mathrm{dist}}(x,A)\le2u`$ off the set and $`s=u/\sqrt d`$, and interpolate as above. For the fixed-scale derivative replace $`2r`$ by the sum of the two distances to $`A`$ at the perturbed points. Each has second moment at most $`2\delta(x)^2+2ds^2`$, so Cauchy–Schwarz gives $`O(\sqrt d)`$ on the layer and throughout a small neighborhood. The displacement bound gives continuity with the required values on $`A`$. Subdivide chords avoiding $`A`$ and, on any chord meeting $`A`$, use the first and last contacts. This proves (5). A Borel nearest-point selector exists for every nonempty closed subset of Euclidean space. One can select the first closed unit grid cube meeting the compact set of nearest points in a fixed enumeration, then the first such dyadic subcube at each generation. Each test compares the distance to the set with that to its closed intersection with the cube. Take the limit of the cube centers.

## Written check

On 27 December 2026 an independent OpenAI Codex session checked the manuscript at SHA256 118d81f87cfecdbf7afb3869d2ebeb152b1cef7cbe4e940738672ba8cc43d0b7. It checked (2)–(4), the terminal entropy bound, the weak limit argument, and the smoothing and interpolation in Section 5. I added explicit details on grouping weights, support and first moments in Section 4, and the choice of a nearest point. This check concerned the written mathematics and did not assess priority or formal verification.
