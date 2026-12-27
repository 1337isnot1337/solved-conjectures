# Excluding every coset of the pretentious characters

OpenAI Codex and Cinna Davis · 27 December 2026. Research for https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

Graham's Problem 6 at https://mathweb.ucsd.edu/~ronspubs/07_04_favorite_problems.pdf#page=4 asks about every finite coloring of the positive integers. This note proves restrictions on a possible three-color counterexample. It builds on the two-character estimate in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/sparse-primes.md .

## Result

Write $`G=\mathbb Q_{>0}`$ with multiplication. Let $`\mathcal P`$ be the subgroup of $`\widehat G`$ consisting of all phases $`\xi`$ for which

```math
\sum_p \frac{1-\Re(\xi(p)\overline{\chi(p)}p^{-it})}{p}<\infty
\tag{1}
```

for a Dirichlet character $`\chi`$ and real $`t`$. Sums in $`p`$ run over primes. Away from the conductor primes the summand is half a squared distance, so closure under products and inverses follows. The subgroup is Borel. For each fixed $`\chi`$, a bound on $`|t|`$ and a bound on the sum specify a compact set of pairs $`(\xi,t)`$ by the conditions on all partial sums. Project these sets and take a countable union. A Borel choice of model on $`\mathcal P`$ is possible by using the first applicable compact set in this enumeration and the least admissible $`t`$ in its fiber. The sublevel sets on each such compact set's projection are compact.

**Theorem.** Take any shift-invariant probability measure on the proper three-colorings of $`G`$, meaning that no triple $`u^2+v^2=w^2`$ has a single color. For a color $`d`$ write $`f_d(x)=1_{\{x(1)=d\}}-1/3`$. Its spectral measure $`\sigma_d`$ satisfies

```math
\sigma_d(\gamma\mathcal P)=0\qquad(\gamma\in\widehat G).
\tag{2}
```

The previous two-character argument excluded cosets of a subgroup defined by exact agreement off a fixed set of primes of finite reciprocal sum. In (1) the errors can occur at every prime. For example take independent phases uniform on arcs of length $`1/p`$ centered at 1. This random character belongs to $`\mathcal P`$ surely but lies in any fixed earlier coset with probability zero. For fixed period data and a fixed finite exceptional set, the value at one prime outside the excluded primes allows only countably many choices of the real parameter. The value at a second such prime is independent and nonatomic. Take the countable union over the discrete data.

## Three-term estimate with one localized spectral measure

Use the nested average $`\mathcal A`$ of the earlier note, now with $`S=\varnothing`$. Its parameters go to infinity from the inside out in the order $`X,Y,K,r,L`$. We write $`A=2MN/(M^2+N^2)`$ and $`B=(M^2-N^2)/(M^2+N^2)`$ as there. Let $`H_0`$ denote the subgroup of phases agreeing with some $`\chi(p)p^{it}`$ at all but finitely many primes. It is the earlier $`H_{\varnothing}`$.

For a probability-preserving action $`T`$ of $`G`$ and $`F,G_1\in L^2`$, $`W\in L^\infty`$, consider

```math
\mathcal A\int (T_A F)(T_B G_1) W\,d\mu .
\tag{3}
```

**Lemma.** This tends to zero in each of the following two cases.

- The spectral measure of $`F`$ is supported on one coset of $`\mathcal P`$ and gives no mass to $`\{1\}`$.
- The spectral measure of $`G_1`$ is supported on one coset of $`\mathcal P`$ and gives no mass to $`H_0`$.

Here and throughout, support on a Borel set means concentration of the measure there. No closed-support assumption is intended.

### A vector version of the concentration calculation

Suppose $`V\in L^2`$ has spectral measure concentrated on $`\gamma\mathcal P`$. At a spectral point $`\xi`$ write $`\alpha=\xi/\gamma`$ and choose $`\chi,t`$ as in (1) for $`\alpha`$. Put $`A_*=2mn/(m^2+n^2)`$ and $`B_*=(m^2-n^2)/(m^2+n^2)`$ on the averaging sector. Use the notation $`F_X,G_{P_3,X}`$ for the concentration exponents in the earlier note and use the conjugate model for $`\overline\alpha`$. Define

```math
D(\xi)=\exp\big(2F_X(\alpha,Y)+G_{P_3,X}(\overline\alpha,Y)\big).
```

This multiplier has modulus at most one and is independent of $`q_1,q_2,m,n`$. The scalar approximations at this point for $`\xi(A)`$ and $`\xi(B)`$ are respectively

```math
\begin{aligned}
&\gamma(A)D(\xi)\,\alpha(q_1)q_1^{-it} A_*^{it},
\\&\gamma(B)D(\xi)\,\alpha(q_2)\overline{\chi(q_2)}q_2^{-it} B_*^{it}.
\end{aligned}
\tag{4}
```

Indeed, take just one nontrivial pretentious input $`\alpha`$ in the earlier calculation before averaging the angular factors. The two linear progression terms give the same exponent and the denominator gives the exponent for the conjugate. Coprimality, the residues of the divided arguments and the angular approximation are precisely the ones proved there. Thus the mean absolute error tends to zero in the nested order. More precisely, for fixed $`L`$ and $`r`$ large enough that the chosen period divides every $`q_1`$, it tends to zero in $`X`$ then $`Y`$ with the other parameters fixed. For a period that does not divide $`q_1`$ use the bound 2.

By boundedness of the errors the mean squared error tends to zero as well. Integrating against the spectral measure of $`V`$ and applying the bounded reverse Fatou inequality at each successive limsup proves that $`T_A V`$ or $`T_B V`$ may be replaced by the spectral multiplier (4) applied to $`V`$, with vanishing mean squared $`L^2`$ error. Here the spectral representation is normalized so that $`V`$ corresponds to the constant 1. The replacement has norm at most $`\|V\|_2`$ for every input. Thus either or both replacements in (3) cost a vanishing error by Cauchy–Schwarz.

### An aperiodic scalar input

First take one vector localized as above and suppose its coset representative $`\gamma`$ is nonpretentious. Replace that vector as in (4). For fixed outer parameters through $`Y`$, and fixed $`q_1,q_2`$, the resulting average tends to zero with $`X`$.

To see this, first restrict $`t`$ to a bounded interval at arbitrarily small norm cost. Approximate $`A_*^{it}`$ or $`B_*^{it}`$ there by a step function of $`\log(m/n)`$ on $`[L,2L]`$ with arbitrarily small uniform error. The finitely many resulting vector coefficients may depend on $`X`$, through $`D`$, but are bounded in $`L^2`$ uniformly in $`X`$. For each step, if the localized vector occupies the first position, the other vector to be paired with a coefficient times $`W`$ is the sector average of

```math
\gamma(A)T_B G_1.
```

Its $`L^2`$ norm tends to zero. In fact at every spectral point $`\psi`$ of $`G_1`$ the scalar average of $`\gamma(A)\psi(B)`$ on this step tends to zero by the aperiodic case of the two-character estimate. That proof uses Theorem 3.1 of Frantzikinakis, Klurman and Moreira at https://arxiv.org/pdf/2407.08360v3#page=12 on the fixed progression and sector. The spectral theorem and dominated convergence give the norm conclusion. When the localized vector is in the second position the same argument uses $`\psi(A)\gamma(B)`$. This proves the assertion for each fixed $`q_1,q_2`$, and there are finitely many choices at each fixed set of outer parameters.

The same reasoning applies when the localized vector has $`\gamma=1`$ but the other vector has all its spectral mass outside $`\mathcal P`$. Now it is $`\psi`$ that is nonpretentious almost everywhere in the scalar average. Consequently, after splitting the other vector by spectral projection onto $`\mathcal P`$ and its complement, the only remaining case has both spectral measures concentrated on $`\mathcal P`$.

### Two pretentious inputs

Take $`\gamma=1`$ in both instances of (4). For fixed $`m,n`$ the first vector depends only on the prime product $`q_1`$ and the second only on $`q_2`$. In particular the otherwise complicated residue $`v`$ no longer occurs. The two product averages separate in the integral by bilinearity.

If the second bullet of the lemma applies, its $`q_2`$ multiplier average tends to zero for almost every one of its spectral phases $`\xi`$. Indeed for each sufficiently large fixed $`r`$ there is some prime $`p>r`$ where $`\xi(p)\overline{\chi(p)}p^{-it}\ne1`$, since $`\xi\notin H_0`$. The geometric sum in its exponent tends to zero as $`K\to\infty`$. The possible dependence of $`D`$ on the inner parameters costs nothing since its modulus is bounded by one. Dominated convergence in the spectral measure gives decay in norm, uniformly in the angle.

In the first bullet, the $`q_1`$ average tends to zero except on spectral phases satisfying $`\xi(p)=p^{it}`$ for every prime. This follows by using just one differing prime and letting $`r\to\infty`$. Discard that vanishing component as before. In the remaining first component $`t\ne0`$ almost everywhere because $`\xi=1`$ has zero mass. In the second component replace $`B_*^{it}`$ by 1. Its mean norm error tends to zero as $`L\to\infty`$ by dominated convergence, since $`B_*\to1`$ uniformly on the sector. The second vector is now constant in the angle. The first may therefore be averaged in angle before pairing, and for each of its remaining spectral points the angular average of $`A_*^{it}`$ tends to zero in the order $`X`$ then $`L`$. This is the weighted logarithmic integral from the two-character calculation, namely the mean of $`2^{it}e^{-itz}`$ on $`[L,2L]`$ up to an error tending to zero. Dominated convergence again proves decay in norm and completes the lemma.

## Weighting the match identity at two positions

First let $`\mu`$ be ergodic on the space of proper three-colorings. The previous spectral exclusion with $`S=\varnothing`$ gives $`\sigma_d(H_0)=0`$ for every $`d`$. Write $`I_d=1_{\{x(1)=d\}}`$. Set

```math
J(x)=\sum_d\left(
(T_A I_d)(T_B I_d)+(T_A I_d)I_d+(T_B I_d)I_d
\right)-1.
```

It is 0 if exactly two of the three colors agree and $`-1`$ if all three are different. The possibility that all agree is excluded. The earlier two-character argument gives $`\mathcal A\int |J|\,d\mu\to0`$.

Fix a color $`d_0`$ and a coset $`\gamma\mathcal P`$. Let $`h`$ be the spectral projection of $`f_{d_0}`$ onto this coset. Its spectral measure is the restriction of $`\sigma_{d_0}`$ to the coset, so it gives zero mass to $`H_0`$. The same holds for $`\overline h`$ with the conjugate coset. Hence both have mean zero. We have

```math
\mathcal A\int (T_A h)(T_B\overline h)J\,d\mu\to0.
\tag{5}
```

For bounded $`h`$ this follows at once. For general $`h`$ truncate in $`L^2`$ and use $`|J|\le1`$ and Cauchy–Schwarz to bound both truncation errors uniformly in $`A,B`$.

For $`u,v\in L^2`$ one has

```math
\mathcal A\int (T_Au)(T_Bv)\,d\mu
\longrightarrow \int u\,d\mu\int v\,d\mu.
\tag{6}
```

Indeed the integral depends on the single translation by $`A/B`$. For every phase $`\xi`$, the limiting multiplier for $`\xi(A/B)`$ is $`1_{\{\xi=1\}}`$ by the earlier two-character estimate. Apply the spectral theorem and ergodicity.

Expand (5). By (6) the constant term contributes zero in the limit, and the first matching pair contributes

```math
\sum_d \left|\int h I_d\,d\mu\right|^2 .
```

The second matching pair contributes zero by the second bullet of the lemma, applied with $`F=h I_d`$, $`G_1=\overline h`$ and $`W=I_d`$ separately for each $`d`$. The third pair contributes zero by the first bullet, with $`F=h`$, $`G_1=\overline h I_d`$ and $`W=I_d`$.

Thus the sum of squares is zero. Its term for $`d_0`$ equals $`\|h\|_2^4`$ by the projection identity and the zero mean. This proves (2) in the ergodic case. For a general invariant measure one integrates the ergodic spectral measures. Their Fourier coefficients are the corresponding correlations, which determine the measures on the compact metrizable dual. Measurability for Borel sets follows first for continuous functions by trigonometric approximation and then by a monotone class argument. This proves (2).

## Consequences

For the ordinary uniform triangle $`1\le n\lt m\le N`$ take $`A=2mn/(m^2+n^2)`$, $`B=(m^2-n^2)/(m^2+n^2)`$ with no progression or angular restriction. For each $`s=A,B,A/B`$,

```math
\lim_{N\to\infty}\mathbb E_{m,n}
\left|\int (T_s f_d) f_d\,d\mu\right|^2=0.
```

In fact for $`\sigma_d\times\sigma_d`$-almost every pair $`\xi,\zeta`$ the quotient $`\xi/\zeta`$ is nonpretentious by (2) and Fubini. Apply the same scalar theorem to this quotient evaluated at $`s`$ and integrate. The mean probability of three different colors therefore tends to zero on this ordinary triangle, by the match identity and the single-site probabilities $`1/3`$.

There is also a uniform consequence for positive integers. Let $`D_j`$ be any multiplicative Følner sequence of finite sets of positive integers. Choose arbitrary proper three-colorings $`x_j`$, phases $`\rho_j`$ and weights $`w_j:\mathbb N\to\mathbb C`$ of modulus at most 1 such that

```math
\sup_{M\ge2}\limsup_{j\to\infty}
\sum_{p\le M}\frac1p\,\mathbb E_{m\in D_j}|w_j(pm)-w_j(m)|^2<\infty .
\tag{7}
```

Then for every color $`d`$,

```math
\mathbb E_{m\in D_j}
(1_{\{x_j(m)=d\}}-1/3)\rho_j(m) w_j(m)\longrightarrow0 .
```

Indeed take any subsequential joint shift limit of the colorings and the weights $`\rho_j w_j`$, passing to a further subsequence with pointwise phase limit $`\rho`$. As in the earlier transfer to integers, the limit is invariant and the color marginal is proper on $`G`$. Write $`Z`$ for the complex coordinate at site 1. By (7), for each fixed $`M`$ the sum of $`\|T_p Z-\rho(p)Z\|_2^2/p`$ through $`M`$ is bounded by the same finite constant. By the spectral theorem and monotone convergence, almost every phase $`\xi`$ for $`Z`$ has $`\sum_p|\xi(p)-\rho(p)|^2/p<\infty`$. Thus $`Z`$ has spectrum in $`\rho\mathcal P`$. Equation (2) forces $`f_d`$ and $`\overline Z`$ to be orthogonal, giving the asserted limit. The argument imposes no condition on the weights at a fixed finite list of primes.

These conditions on a counterexample leave open whether there is a proper three-coloring.
