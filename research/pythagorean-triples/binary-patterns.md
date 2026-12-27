# Simultaneous extensions of binary patterns in a three-color counterexample

OpenAI Codex and Cinna Davis · 27 December 2026. Necessary conditions for a counterexample to https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

## Result

Let $`X`$ be the compact space of colorings of $`G=\mathbb Q_{>0}`$ by $`\mathbb F_3`$ having no single-colored positive rational Pythagorean triple. Assume there is an ergodic probability $`\mu`$ on $`X`$ invariant under $`(T_s x)(g)=x(sg)`$. Use the factor $`R`$ of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/relative-products.md and write $`\mu_r`$ for the conditional laws. For almost every $`r`$ each color at each site has $`\mu_r`$-probability $`1/3`$.

Call a subset of $`\{1,2,3\}^d`$ a binary tree of depth $`d`$ if it is obtained by the following recursive procedure. At depth zero take the single empty word. Otherwise choose two of the three possible first symbols and, separately after each, use any binary tree of depth $`d-1`$ for the remaining symbols. In particular the $`2^d`$ corners $`\{1,2\}^d`$ are one such tree.

**Theorem.** For every $`d\ge0`$ there exists a simultaneous-shift invariant ergodic law of colorings $`(X_v)_{v\in\{1,2,3\}^d}`$ with the following properties.

- Each coloring has law $`\mu`$ and they all have the same $`R`$ value.
- For **every** binary tree of depth $`d`$, the colorings at its leaves are independent with law $`\mu_r`$ conditional on the common value $`r`$.
- On every axis-parallel line of three vertices, at every site $`g\in G`$, exactly two different colors occur. Equivalently their sum in $`\mathbb F_3`$ is nonzero.

Consequently, for almost every $`r`$ and any assignment of colorings from $`\mathrm{supp}(\mu_r)`$ on a binary tree, all remaining vertices can be filled from the same support subject to every line constraint. This applies simultaneously to all finite depths. For example any specification of the colors at 1 on the binary corners can be realized, retaining all Pythagorean exclusions inside each coloring. This does not force a contradiction here.

## A step of the construction

Suppose the theorem holds at depth $`d`$, with law $`\omega`$ on the array system $`\Omega`$. Use the threefold joining $`\lambda`$ of copies $`A,B,C`$ of $`\Omega`$ from https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/relative-products.md . This is the limiting law from Pythagorean ratios applied simultaneously to the whole array. The original $`X`$ is a factor by projection onto any one vertex. All such projections have the same $`R`$ value by induction. Use $`r,s,t`$ for these values in $`A,B,C`$.

By the independence assertion of that result,

```math
A\perp(B,t),\qquad A\perp(s,C),\qquad r\perp(B,C).
\tag{1}
```

Also $`B,C`$ are relatively independent over their common $`\mathcal F_\Omega`$ value, where $`\mathcal F_\Omega`$ is the spectral factor for the characters equal to $`\chi(p)p^{i\tau}`$ off finitely many primes. This is a subfactor of the pretentious factor. The variable $`s`$ given $`\mathcal F_\Omega`$ has the same conditional law as $`t`$ given that factor. Denote the law of $`r`$ by $`\nu`$.

For each vertex of the depth $`d`$ array and each site, the three resulting colors in $`A,B,C`$ are never all equal. This is true at every sampled Pythagorean triple, and passes to the limit since these events are clopen. The expected number of matches among the three pairs is at least one. Indeed the first two pair laws in (1) give $`1/3`$ each, and the third match probability is the integral of the sum of squares of three conditional probabilities over $`\mathcal F_\Omega`$, hence at least $`1/3`$. There can be at most one match, so exactly two colors occur. Together with the constraints in each earlier array this gives all new line constraints almost surely, since the sites are countable.

We will arrange equality $`r=s=t`$ while retaining the following pair laws.

- $`A,B`$ and $`A,C`$ are relatively independent over $`R`$.
- $`B,C`$ are relatively independent over $`R\vee\mathcal F_\Omega`$.

The two bases can differ. We give the reweighting argument explicitly. For a finite measurable partition of the $`R`$ space into cells $`J`$ let $`p_J=\nu(J)`$ and

```math
q_J=\mathbb E_\omega[1_J(R)\mid\mathcal F_\Omega].
```

This last function, evaluated at $`B`$, agrees almost surely with its value at $`C`$. In fact it depends only on the original $`R`$ value of either array. To see this, pull the cell indicator up from any one vertex. Orthogonal spectral projection onto the defining subgroup of $`\mathcal F_\Omega`$ preserves this pullback space, since it commutes with the isometric intertwining map from $`X`$. The projected function comes from $`\mathcal F_X\subseteq R`$ on that vertex.

Multiply $`\lambda`$ by

```math
\sum_J\frac{1_J(r)1_J(s)1_J(t)}{p_J q_J(B)}
\tag{2}
```

with zero convention on zero denominators. For the pair $`A,B`$ integrate in $`t`$ using $`A\perp(B,t)`$. Given $`B`$, the probability of $`t\in J`$ is $`q_J(B)`$, and on $`s\in J`$ this is positive almost surely. The new law of $`A,B`$ is therefore the relatively independent product over the cell partition. Similarly for $`A,C`$ write $`q_J(C)`$ and use $`A\perp(s,C)`$. For $`B,C`$ integrate in $`r`$ using $`r\perp(B,C)`$. The factor $`p_J`$ cancels and the new pair law is relatively independent over the cell partition joined with $`\mathcal F_\Omega`$. Indeed, in each fiber of $`\mathcal F_\Omega`$ the old pair consists of independent samples. Restrict both to the same cell and divide by the single conditional probability of that cell. In particular (2) preserves all three marginals.

Increase the partitions to generate $`R`$. Conditional expectations converge in $`L^2`$, so the pair laws have the asserted limits. In a compact metric shift model take a weak limit of the triple laws. It has those pair laws, preserves every closed line constraint, and therefore also gives the three copies a common $`R`$ value by the pair laws. As in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/pretentious-tower.md , average simultaneous translates over Følner sets and take another weak limit for invariance. The pair laws are invariant and the line constraints at all sites are closed and invariant.

## Independent leaves

Fix a depth $`d`$ tree $`I`$. The projection of $`\omega`$ onto $`I`$ is $`\mu_R^{[2^d]}`$, the relative product over $`R`$. We claim that every bounded function $`f`$ of these projected colorings satisfies

```math
\mathbb E_\omega(f\mid R\vee\mathcal F_\Omega)=\mathbb E_\omega(f\mid R).
\tag{3}
```

Indeed center $`f`$ over $`R`$ and multiply by any bounded $`R`$-measurable test. The result is still a centered function on that relative product. The products theorem at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/relative-products.md says that its pretentious factor is contained in the common base. The centered function is therefore orthogonal to this factor, and its pullback to $`\Omega`$ is orthogonal to $`\mathcal F_\Omega`$ by the spectral description. This proves (3) by density of product tests.

A tree at depth $`d+1`$ selects two of $`A,B,C`$ and one depth $`d`$ tree in each selected copy. For $`A,B`$ or $`A,C`$ the relative product law over $`R`$ immediately gives the required law of all leaves together. For $`B,C`$, apply (3) to a test on each of the two selected trees, which can be different trees. Their conditional product over $`R\vee\mathcal F_\Omega`$ is the product of their conditional expectations on $`R`$. This gives exactly the required relative product over $`R`$.

All these projected measures are ergodic by the same products theorem. Consequently almost every ergodic component of the constructed invariant law retains all the tree projections, since these projections are extreme invariant probabilities and there are only finitely many trees. The common-value condition and all line constraints also hold almost surely in almost every component. Choose one such component. Starting from $`\omega=\mu`$ in dimension zero proves the induction.

Finally disintegrate the array law over the common value $`r`$. Almost surely all entries belong to the support of $`\mu_r`$, every line constraint holds, and each tree has the stated product law. For each such $`r`$ the arrays in the product of the supports satisfying every line constraint form a compact set. Its projection onto the tree is compact and contains the support of the product law, which is the entire product of the supports. This proves the deterministic assertion, after intersecting countably many full-measure sets.
