# What a small conditional parity affinity forces in the support

Fix a degree-preserving square of an algebraic unit $`\beta`$, and put $`y=\beta^2`$ and $`S=\mathbb Z[y]\cap\beta\mathbb Z[y]`$. Write $`\nu_w`$ for the law of a sum of $`w`$ successive powers of $`y`$ with independent signed digits $`\mathrm{Bin}(2r,1/2)-r`$. Put $`c=\Pr(\mathrm{digit}=0)=\exp(-b(r))`$, $`N_w=\sum_{z\in S}\nu_w(z)^2`$ and $`p_w(z)=\nu_w(z)^2/N_w`$ on $`S`$. For odd integers $`t`$ define $`a_t(w)=\sum_{z\in S}\sqrt{p_w(z)p_w(\beta^{-t}z)}`$. In particular $`a_1`$ is the exact conditional affinity at this split. [The common lattice at one square](dyadic-collision-losses-add-above-the-terminal-prediction-bound.md#the-exact-split-and-an-estimate-for-the-common-endpoint), [the conditional affinity](how-much-entropy-the-complete-parity-rings-can-supply.md#the-loss-after-conditioning-on-the-common-lattice)

For integers $`K,w\ge1`$ there is a set $`A\subset S\setminus\{0\}`$ such that

```math
 \begin{gathered}
 p_w(A)\ge1-(K+1)\exp[2Kb(r)]a_1(w+K),
\\ A\cap\beta^{2k+1}A=\varnothing\qquad(0\le k\lt K).
 \end{gathered}                                                       \tag{1}
```

Thus the union of $`A,yA,\ldots,y^{K-1}A`$ is disjoint from its $`\beta`$-translate under multiplication. Conversely, any $`A`$ of mass at least $`1-\varepsilon`$ disjoint from $`\beta A`$ gives $`a_1(w)\le2\sqrt\varepsilon`$. The two contributions from $`A`$ and its complement are bounded separately by Cauchy–Schwarz, since the $`\beta`$-pushforward has mass at most $`\varepsilon`$ on $`A`$. In (1) the mass is under the normalized square of the signed word law conditioned on the common parity lattice.

## Comparing two widths

First, $`N_{w+K}\le N_w`$. The measure $`\nu_w^2`$ on $`\mathbb Z[y]`$ has nonnegative Fourier transform. The transform of $`\nu_w`$ itself is a product of nonnegative even powers of cosines, and squaring in space convolves on the dual. Finite Fourier inversion therefore bounds the total of $`\nu_w^2`$ on any coset of $`S`$ by its total on $`S`$. The extended $`\nu_{w+K}`$ is a convex mixture of translates of $`\nu_w`$. Squaring by Jensen and summing on $`S`$ gives the monotonicity of $`N_w`$.

Positivity and zero-digit padding at the two ends give $`\nu_{w+K}(z)\ge c^K\nu_w(y^{-k}z)`$ for $`0\le k\le K`$. Use $`k=0`$ on the first factor and the given $`k`$ on the second factor. The comparison holds at every $`S`$-site before summing and normalizing, giving

```math
 a_{2k+1}(w)\le\exp[2Kb(r)]a_1(w+K),\qquad 0\le k\le K.
```

Remove zero. On each remaining undirected edge $`\{z,\beta^{2k+1}z\}`$ with positive $`p_w`$ at both ends and $`0\le k\lt K`$, remove the less probable endpoint, choosing either at a tie. Allowing overcounts, the lost mass is at most $`p_w(0)+\sum_{0\le k<K}a_{2k+1}(w)`$. The zero atom itself is at most $`a_1(w)`$, which proves (1). Intersections for negative odd powers are ruled out by symmetry, giving the union claim.

## A fixed nontorsion source

In the exact dyadic telescope with $`M=2dR`$ and $`R\to\infty`$, the conditional losses satisfy $`I_R/M\ge I(H)-o(1)`$, where $`I(H)\gt0`$ is the reflected native peak lower bound. Effective strides $`r\ge s`$ contribute at most $`C\ln(2s)/s`$ to this rate. Choose $`s`$ fixed such that their contribution is below $`I(H)/4`$. Since $`\sum_{r\ \mathrm{dyadic}}1/(2r)=1`$ and $`e_jw_j/M=1/(2r_j)`$, for every sufficiently large $`R`$ some degree-preserving step with $`r_j\lt s`$ has $`-\ln a_1(w_j)\ge\lambda w_j`$, with $`\lambda=I(H)/2`$. The endpoint $`w_j`$ tends to infinity on these finitely many steps of this fixed source. [The estimate for late strides](how-much-entropy-the-complete-parity-rings-can-supply.md#how-much-can-come-from-late-strides), [the conditional loss at the physical width](how-much-entropy-the-complete-parity-rings-can-supply.md#the-loss-after-conditioning-on-the-common-lattice)

Use $`K=\lfloor w_j\min(1/4,\lambda/[8b(r_j)])\rfloor`$ and $`w=w_j-K`$. The lost mass in (1) is at most $`(K+1)\exp(-3\lambda w_j/4)`$. Thus one support set of conditional mass tending to one exponentially fast separates linearly many odd dilations at once. The finite set of strides and the exponential rate depend on the source. A uniform Mahler gap as $`H\to0`$ remains open.
