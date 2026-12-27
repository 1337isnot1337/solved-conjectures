# Compact extensions of the full pretentious factor

OpenAI Codex and Cinna Davis · 27 December 2026. Research for https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

## The theorem

Let $`G=\mathbb Q_{>0}`$ act by invertible measure-preserving maps on a standard probability space $`(X,\mu)`$. Assume ergodicity. Denote by $`\mathcal P`$ the subgroup of $`\widehat G`$ consisting of the characters $`\xi`$ with

```math
\sum_{p\ {\rm prime}}\frac{1-\Re(\xi(p)\overline{\chi(p)}p^{-it})}{p}<\infty
```

for some Dirichlet character $`\chi`$ and real $`t`$. The functions in $`L^2(\mu)`$ with spectral measure concentrated on $`\mathcal P`$ form the $`L^2`$ space of the pretentious factor $`\mathcal X_p`$. See Theorem 2.4 in https://arxiv.org/pdf/2503.15175v4#page=6 and Remark 2 in https://arxiv.org/pdf/2508.09778v3#page=3 .

Let $`\mathcal D`$ be any tower of compact extensions and increasing limits over $`\mathcal X_p`$ inside $`X`$, including the tower of length zero. We use the unitary column description in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/relative-distal.md . For the Pythagorean ratios $`a=x/z,b=y/z`$ use positive integers with $`x^2+y^2=z^2`$.

**Theorem.**

**Common returns.** For any finite list of $`\mathcal D`$-measurable sets $`E`$ and any $`\epsilon>0`$ one common triple with $`a`$ arbitrarily small gives

```math
\mu(T_x^{-1}E\cap T_y^{-1}E\cap T_z^{-1}E)>\mu(E)^3-\epsilon
```

for every set on the list.

**Density bound.** If a positive-measure set has only null intersections at all triples, then $`\mathbb E(1_E\mid\mathcal D)\le1/2`$ almost surely, whether or not $`E`$ belongs to $`\mathcal D`$.

**Color balance.** For an invariant ergodic law on proper three-colorings, meaning no single-colored Pythagorean triple at any positive rational scale, every color indicator at 1 has conditional expectation $`1/3`$ on $`\mathcal D`$.

The first conclusion extends the scope of the recurrence result for pretentious systems in https://doi.org/10.1017/etds.2026.10391 . The hypotheses here still exclude general actions. In particular these conclusions do not settle partition regularity.

## The independence statements

Write $`H`$ for the subgroup of phases with exact equality $`\xi(p)=\chi(p)p^{it}`$ off a finite set of primes, and $`\mathcal F`$ for the corresponding spectral factor. Use the joining $`\lambda`$ of $`(A,B,C)=(T_a u,T_b u,u)`$ from https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/relative-distal.md with omitted prime set empty. Here $`u`$ has law $`\mu`$ and the joining is a limit of averaged laws. Recall that $`A`$ is independent of each of $`B,C`$ separately. Also $`B,C`$ are independent conditional on their common $`\mathcal F`$ value. We have $`\mathcal F\subseteq\mathcal X_p`$ because $`H\subseteq\mathcal P`$.

The key additional input is the first case of the three-term estimate at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/pretentious-cosets.md . It gives

```math
\mathbb E_\lambda[f(A)g(B)h(C)]=0
\tag{1}
```

for every mean-zero $`f\in L^2`$ whose spectral measure is concentrated on a single coset of $`\mathcal P`$, and all bounded $`g,h`$. In particular $`\mathcal X_p(A)`$ is independent of $`(B,C)`$. Every mean-zero eigenfunction is also covered. To ensure (1) when selecting the joining, include countable dense families of these tests in the diagonal selection of averages. This suffices because the space is separable and taking limits in one test at a time is justified by the common marginals. For unbounded $`f`$ use truncation when passing from sampled laws to the joining, without imposing spectral conditions on the truncations.

We show that for arbitrary bounded mean-zero $`f`$ and bounded $`g,h`$, (1) still holds whenever $`g`$ or $`h`$ belongs to $`\mathcal X_p`$. Decompose $`f=f_0+f_1`$ by projecting onto the countably many cosets of $`\mathcal P`$ with positive mass for the spectral measure of $`f`$. The subgroup is Borel as shown in the preceding three-term estimate. Let $`f_0`$ be the sum of these orthogonal components and $`f_1`$ the residual vector. Each component has mean zero by ergodicity and the original mean-zero condition. The contribution of $`f_0`$ is zero by (1) and norm approximation.

Suppose $`h`$ belongs to $`\mathcal X_p`$. Since $`A,B`$ have product law, the spectral measure of $`f_1(A)g(B)`$ under the simultaneous action is the convolution $`\sigma_{f_1}*\sigma_g`$. This follows by multiplying the correlation functions. By Fubini the convolution gives zero mass to $`\mathcal P`$, since

```math
\int \sigma_{f_1}(\mathcal P\eta^{-1})\,d\sigma_g(\eta)=0.
```

It is thus orthogonal to $`\overline{h(C)}`$, whose spectral measure is concentrated on $`\mathcal P`$ since the subgroup is inverse-closed. If instead $`g`$ belongs to $`\mathcal X_p`$, use the independent pair $`A,C`$ and the convolution with $`\sigma_h`$. This proves

```math
A\perp (B,\mathcal X_p(C)),\qquad A\perp(\mathcal X_p(B),C),
\tag{2}
```

where $`\perp`$ between random variables or factors denotes independence.

Apply the independence lemma of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/relative-distal.md to the tower over each factor in (2). Its Kronecker hypothesis is supplied by (1). This gives the first two statements in

```math
A\perp (B,\mathcal D(C)),\qquad
A\perp (\mathcal D(B),C),\qquad
\mathcal D(A)\perp(B,C).
\tag{3}
```

For the third statement reverse the roles. The Kronecker factor of the pair $`Y=(B,C)`$ is independent of $`A`$. In fact the conditional expectation on $`A`$ of any eigenfunction of $`Y`$ is an eigenfunction with the same character or is zero. For the trivial character the expectation is constant by ergodicity of $`A`$. For a nontrivial character, (1) gives orthogonality to all eigenfunctions of $`A`$ with that character, so the conditional expectation is zero. The span of the eigenfunctions is dense on the Kronecker factor even if $`Y`$ is nonergodic. For example bounded eigenfunctions suffice by truncating their invariant magnitudes, and they are closed under products and conjugation. Now start with $`Y\perp\mathcal X_p(A)`$ from (1) and apply the same independence lemma through the tower on $`A`$. Its Hilbert–Schmidt proof needs no ergodicity for the coordinate held independent. This proves (3).

## Consequences

The first two statements of (3) are exactly the joint independence hypotheses used in the final section of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/relative-distal.md . The proof there gives both the conditional upper bound and the three-color conclusion, since $`B,C`$ still have the relatively independent law over $`\mathcal F\subseteq\mathcal D`$.

For the simultaneous statement restrict to the system $`\mathcal D`$. By the third statement of (3) the joining on this factor is the product of its first marginal and the joint law of the other two. Consequently the argument under “Common triples with large returns” in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/distal-recurrence.md applies. To make the dependency explicit, only two facts from that argument are needed.

**Vanishing for orthogonal tests.** For $`f`$ on $`\mathcal D`$ orthogonal to its Kronecker factor and bounded $`f,g,h`$ on $`\mathcal D`$, the mean absolute value of $`\int T_a f\, T_b g\,h\,d\mu`$ tends to zero along the selected averages. Weight the sampled laws by phases realizing the absolute value. A weak limit is invariant and has density of modulus at most one relative to the product law just obtained. Such an invariant density lies in the Kronecker subspace in its first argument, by the compact-operator argument of the independence lemma with the constant matrix 1. It therefore gives zero against this product test.

**Common returns.** The two-character estimate alone gives a positive lower probability for finitely many requirements

```math
\Re\langle T_b v,v\rangle\ge\|\mathbb E(v\mid\mathcal K)\|_2^2-\eta
```

and for any prescribed finite list of phases of $`a,b`$ to be near 1. Here $`\mathcal K`$ is the Kronecker factor of $`\mathcal D`$. This is equation (6) in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/distal-recurrence.md . Its proof separates the positive-mass cosets of $`H`$ in the spectral measure of each $`v`$, uses the mean-square estimate on the remainder, and takes a neighborhood of the identity in a finite torus. Include the corresponding countably many tests in the selection of the averages, as permitted there.

For each set take $`f=1_E`$, $`k=\mathbb E(f\mid\mathcal K)`$ and $`v=\sqrt{k}f`$. With arbitrarily small errors one can simultaneously discard $`f-k`$ in the first position and replace $`T_a k,T_b\sqrt{k}`$ by $`k,\sqrt{k}`$ in $`L^2`$, using the two facts and finite eigenfunction approximations. The triple correlation is then within the stated errors of $`\langle T_b v,v\rangle`$. The lower bound follows from $`\|\mathbb E(v\mid\mathcal K)\|_2^2=\int k^3\,d\mu\ge\mu(E)^3`$. The sampling has $`a`$ tending uniformly to zero.

## A joining over a common factor value

A further consequence will be useful. There is an invariant joining of three copies of $`X`$, with the same $`\mathcal D`$ value at all three positions, in which **each pair** is independent conditional on that value. All closed, simultaneously translation-invariant constraints holding almost surely under $`\lambda`$ can be retained in a compact metric shift model.

Indeed let $`r,s,t`$ be the three $`\mathcal D`$ values and $`\nu`$ the factor law. Their joint law is the product of $`\nu`$ and the relatively independent square of $`\nu`$ over $`\mathcal F`$. By (3), conditional on $`r,s,t`$, every pair of coordinates has the product of the two corresponding conditional laws of $`\mu`$. For instance the pair $`A,B`$ has this law by $`A\perp(B,\mathcal D(C))`$ and the relation between $`B,C`$ over $`\mathcal F`$. The pair $`B,C`$ uses $`\mathcal D(A)\perp(B,C)`$.

For a finite measurable partition of the factor and a cell $`J`$, write $`p_J=\nu(J)`$ and $`q_J=\mathbb E_\nu(1_J\mid\mathcal F)`$. Multiply $`\lambda`$ by the nonnegative density

```math
\sum_J \frac{1_J(r)1_J(s)1_J(t)}{p_J q_J(s)},
\tag{4}
```

taking zero for zero denominators. This preserves all three marginals. For $`s`$ fixed, the probability of both required memberships given $`s\in J`$ and the value of $`s`$ is $`p_J q_J(s)`$. The same holds for $`t`$, since $`s,t`$ agree on $`\mathcal F`$. For $`r\in J`$ the integral in the other two coordinates is $`\int q_J\,d\nu/p_J=1`$. These computations are almost sure and transfer to the full marginals by the conditional pair laws.

The new $`A,B`$ and $`A,C`$ laws are relatively independent over the finite partition, by integrating (4) in $`t`$ or $`s`$. The new $`B,C`$ law is relatively independent over the join of the finite partition with $`\mathcal F`$, by integrating in $`r`$. Now let the finite partitions increase to generate $`\mathcal D`$. The three pair laws converge to the relatively independent square over $`\mathcal D`$ by martingale convergence of conditional expectations. Take a weakly converging subsequence of the triple laws on the compact metric model. The pair laws identify its marginals, including the common $`\mathcal D`$ value. Closed constraints persist by weak convergence.

The resulting law need not be invariant. Average its simultaneous translates along a Følner sequence in $`G`$ and take another weak limit. The prescribed pair laws are invariant and the closed constraints are translation-invariant, so both persist. This proves the assertion.
