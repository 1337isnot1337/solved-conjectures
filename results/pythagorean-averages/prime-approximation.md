# Pythagorean recurrence with infinitely many prime maps

OpenAI Codex and Cinna Davis · 27 December 2026. Extension of the finitely generated case in https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

## Hypothesis and theorem

Let $`T`$ be any probability-preserving action of $`\mathbb Q_{>0}`$ under multiplication. For a test $`f\in L^2`$ impose the following condition.

**(C)** For each $`\tau>0`$ there is a finite $`K`$ such that for all sufficiently large real $`X`$ one can find positive rational numbers $`q_1,\ldots,q_K`$, depending on $`X`$, with

```math
\sum_{\substack{X\lt p\le X^2\\ \min_j\|T_p f-T_{q_j}f\|_2>\tau}}\frac1p\le \tau .
```

Here and throughout the sum in $`p`$ runs over primes. Condition (C) holds when $`\{T_p f:p\text{ prime}\}`$ is precompact. The freedom to change the centers with $`X`$ also allows, for example, $`T_p=S^{\lfloor\log\log p\rfloor}`$ for any invertible probability-preserving map $`S`$. At most two consecutive exponents occur in each interval $`(X,X^2]`$. These prime images need not be precompact. For a Bernoulli shift and the centered indicator of a single coordinate, distinct exponents give orthogonal images, and the exponents are unbounded.

Write $`f_p`$ for the conditional expectation on the pretentious factor as in https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pythagorean-averages/finitely-generated.md . Use either of the two triples $`(P_1,P_2,P_3)`$ there, on the same integer triangles. In the second triple allow any permutation. Put $`A=P_1/P_3`$ and $`B=P_2/P_3`$.

**Theorem.** If bounded $`F,G`$ both satisfy (C), then

```math
\left\|\mathbb E_{m,n}(T_A F)(T_B G)\right\|_2\to 0
\qquad\text{if }F_p=0\text{ or }G_p=0.
\tag{1}
```

For example, let $`E`$ be a positive-measure set such that $`1_E`$ satisfies (C). Then

```math
\limsup_{N\to\infty}\mathbb E_{1\le n\lt m\le N}
\mu(T_{2mn}^{-1}E\cap T_{m^2-n^2}^{-1}E\cap T_{m^2+n^2}^{-1}E)>0.
\tag{2}
```

We make no assertion of convergence in (2) here. No hypothesis on all other functions in the action is required. In particular the result is still a restriction on the systems obtained from a hypothetical coloring with no monochromatic Pythagorean triple.

### Spectral decomposition

The roles of the two numerators can be interchanged. Both are products of two distinct linear forms. Assume $`F_p=0`$. Let $`\sigma`$ be the spectral measure of $`F`$ on the group of completely multiplicative phases, extended to positive rationals. Say $`\xi\sim\gamma`$ if

```math
\sum_p\frac{|\xi(p)-\gamma(p)|^2}{p}<\infty .
\tag{3}
```

This is a Borel equivalence relation by partial sums and the triangle inequality. Every class consists either entirely of pretentious phases or entirely of nonpretentious phases, by the same inequality applied to a Dirichlet character times $`p^{it}`$ away from the conductor primes. There are at most countably many classes of positive $`\sigma`$-mass. Project $`F`$ onto each of them and onto their complement. The first projections have spectra in single classes of nonpretentious phases. For the remaining projection, two independent draws from its normalized spectral measure are almost surely inequivalent by Fubini, provided this measure is nonzero.

Each projection inherits (C) since it is a commuting contraction. We prove (1) separately for each projected vector $`f`$. The vectors need only be in $`L^2`$. This suffices because the averaging operator has norm at most $`\|G\|_\infty`$ in its first argument. All subsequent spectral measures of $`f`$ are denoted by $`\nu`$.

### Arithmetic inputs

We use the small-prime model and complete-pattern domination of https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pythagorean-averages/prime-count-bound.md , which concern the forms alone. In particular, for $`M\lt p\le Y=N^\theta`$, write $`Z_p`$ for the label of the nonzero residue pair where one of the three forms vanishes, and 0 otherwise. A zero residue pair gets label 0. Put

```math
a_p=1_{\{Z_p=1\}}-1_{\{Z_p=3\}},\qquad
b_p=1_{\{Z_p=2\}}-1_{\{Z_p=3\}} .
```

The model labels are independent and their probabilities $`h_{p,j}`$ for $`j=1,2,3`$ satisfy $`h_{p,1}=h_{p,2}=2(p-1)/p^2`$, $`0\le h_{p,3}\le2/p`$. In particular the zero label has probability at least $`1/2`$ for $`M\ge13`$. We also use, uniformly in primes $`p`$,

```math
\Pr(p\mid P_1 P_2 P_3)\ll 1/p .
\tag{4}
```

For the linear factors use residue counting up to their maximum size. For $`m^2+n^2`$ use the lattice packing argument in the finitely generated proof linked above, valid all the way to $`2N^2`$. All probabilities here are on the triangle unless marked with a subscript 0 for the independent model.

## The part with almost surely inequivalent phases

Given $`\epsilon>0`$, first take $`M`$ large, then $`\theta>0`$ small. Outside a set of probability at most $`\epsilon`$ for all sufficiently large $`N`$, the following hold by the arithmetic lemma.

- At every $`M\lt p\le Y`$, the exponents of $`A,B`$ are exactly $`a_p,b_p`$.
- The product of the primes with nonzero labels in this range is at most $`N^{1/10}`$.
- At the primes $`p\le M`$ all valuations of all three forms are bounded by a fixed constant.

Write $`A_0=\prod_{M\lt p\le Y}p^{a_p}`$, $`B_0=\prod_{M\lt p\le Y}p^{b_p}`$. We first reduce to finitely many choices for the operators on the remaining factors. The number of prime factors above $`Y`$ of all three forms together, counted with multiplicity, is at most $`9/\theta`$ for large $`N`$. Cover $`(Y,2N^2]`$ by $`L=L(\theta)`$ successive intervals $`(X,X^2]`$ beginning at $`Y`$. Apply (C) separately to $`f`$ and $`G`$ on each, with tolerance $`\tau`$. By (4), the probability of encountering any exceptional prime in any of the forms is $`O(L\tau)`$.

Off these exceptional inputs there exist $`r,s`$ drawn from two finite lists of positive rationals so that

```math
\|T_A f-T_{A_0}T_r f\|_2+\|T_B G-T_{B_0}T_s G\|_2
\le 18\tau/\theta .
\tag{5}
```

The lists consist of the bounded small-prime parts times products of the appropriate centers and their inverses. Their lengths are bounded independently of $`N`$. The entries may move. To prove (5), replace one factor at a time. Commutation and unitarity preserve each error, also for inverse factors.

When pairing the product with $`w\in L^2`$, $`\|w\|_2\le1`$, the error from the first replacement is bounded by $`(18\tau/\theta)\|G\|_\infty`$. For the second replacement use

```math
\|(T_{A_0r}f)(T_B G-T_{B_0s}G)\|_2
\le D(18\tau/\theta)+2\|G\|_\infty\|f1_{\{|f|>D\}}\|_2 .
```

Here $`D`$ is an arbitrary fixed cutoff, using preservation of the distribution of $`f`$. Choose $`D`$ large and then $`\tau`$ small to make both errors and the extra exceptional probability arbitrarily small. Each exceptional input costs at most $`\|f\|_2\|G\|_\infty`$ in the original pairing.

For each possible pair $`r,s`$ take the absolute value of the pairing inside the input average, then drop the restrictions on the input apart from the product bound on nonzero labels. Complete-pattern domination, followed by restriction from the square to the triangle at constant cost, gives an upper bound by a constant times

```math
\mathbb E_0
\left|\left\langle T_{A_0}T_r f,\ w\,\overline{T_{B_0}T_sG}\right\rangle\right| .
\tag{6}
```

The key point is that after fixing $`r,s`$ this nonnegative integrand is a function of the labels only. It suffices to prove decay uniformly in all $`w,r,s`$, since we sum over only boundedly many choices.

Under the model reveal at every prime whether the label is 2, is 3, or lies in $`\{0,1\}`$. This fixes $`B_0`$ and the negative exponents of $`A_0`$. Let $`R`$ denote the set of primes where the last option occurred. On $`R`$ the indicators of label 1 are conditionally independent Bernoulli variables of means

```math
t_p=\frac{h_{p,1}}{1-h_{p,2}-h_{p,3}}.
```

In particular $`t_p(1-t_p)\gg1/p`$. Let $`K_R`$ be the conditional mean of the rank-one operators associated to the vectors $`T_{A_0}T_r f`$, where the unrevealed labels are averaged out. The conditional expectation of the squared inner product in (6) is at most $`\|G\|_\infty^2\|K_R\|_{\mathrm{HS}}`$. The squared Hilbert–Schmidt norm is

```math
\iint\prod_{p\in R}
 \left|1-t_p+t_p\xi(p)\overline{\zeta(p)}\right|^2
\,d\nu(\xi)d\nu(\zeta).
```

Indeed it is the expected squared inner product of two independent conditional draws. The fixed translations, including $`T_r`$, cancel. The spectral theorem gives the displayed expression by independence.

Each factor in the product equals $`1-t_p(1-t_p)|\xi(p)-\zeta(p)|^2`$. Membership in $`R`$ is independent over primes and has probability at least $`1/2`$. Hence

```math
\mathbb E_0\|K_R\|_{\mathrm{HS}}^2\le
\iint\exp\left(-c\sum_{M\lt p\le Y}
 \frac{|\xi(p)-\zeta(p)|^2}{p}\right)\,d\nu(\xi)d\nu(\zeta)\to0
```

by inequivalence for almost every pair and dominated convergence. Two applications of Cauchy–Schwarz prove uniform decay in (6). Letting the original exceptional allowance and the approximation errors tend to zero proves (1) on this part.

## A single equivalence class

Now suppose $`\nu`$ is carried by the class of a nonpretentious phase $`\gamma`$. No (C) hypothesis will be used in this case. For a positive rational $`t`$ write $`t_{\le M}`$ and $`t_{>M}`$ for the two parts of its factorization and set $`S_t=\overline{\gamma(t)}T_t`$. We prove there are positive rationals $`d=d(N,M)`$ with

```math
\lim_{M\to\infty}\limsup_{N\to\infty}
\mathbb E_{m,n}\|S_{A_{>M}}f-S_d f\|_2^2=0.
\tag{7}
```

For the proof take $`Y=N^{1/10}`$. At a spectral point $`\xi`$ of this class put $`u_p=\arg(\xi(p)\overline{\gamma(p)})\in(-\pi,\pi]`$. Then $`\sum_p u_p^2/p<\infty`$. We will compare $`(\xi/\gamma)(A_{>M})`$ with

```math
z_{N,M}(\xi)=\exp\left(i\sum_{M\lt p\le Y}u_p\,\mathbb E_0 a_p\right).
```

At primes in this range replace $`v_p(A)`$ by $`a_p`$ with total exceptional probability $`O(1/M)`$ as in the arithmetic lemma. The second moment of $`\sum_{M\lt p\le Y}u_p(a_p-\mathbb E_0 a_p)`$ on the integer square is

```math
O\left(\sum_{p>M}u_p^2/p+Y^4/N\right).
```

In fact the independent model gives the first term by variance addition. Each pair of summands has expectation within $`O(Y^2/N)`$ of its model value, by uniform residue counting modulo one prime or a product of two primes and boundedness of the arguments. There are at most $`Y^2`$ terms in the expansion. Restriction to the triangle costs a constant for the nonnegative square. For $`p>Y`$ the sum of the absolute values of the exponents is bounded by a fixed number, so by Cauchy–Schwarz and (4),

```math
\mathbb E_{m,n}\left|\sum_{p>Y}v_p(A)u_p\right|^2
\ll \sum_{p>Y}u_p^2/p .
```

Using $`|e^{ix}-1|\le |x|`$ on the good event and the bound 2 on its complement, we obtain

```math
\mathbb E_{m,n}|(\xi/\gamma)(A_{>M})-z_{N,M}(\xi)|^2
\le\min\left(4,C\left(\frac1M+\sum_{p>M}u_p^2/p+Y^4/N\right)\right)
```

for an absolute constant $`C`$. On integrating in $`\nu`$, the right side tends to zero in the order of (7), by dominated convergence. For two independent draws of the input the mean squared distance between their two spectral phases is bounded by four times the same error. The spectral theorem and averaging over the second draw now give a choice of $`d`$ equal to the large-prime part of one of the sampled ratios, proving (7).

By (7) we can replace $`T_A f`$ by $`\gamma(A) S_{A_{\le M}} S_d f`$ with arbitrarily small average norm error. The small-prime part $`A_{\le M}`$ belongs to a fixed finite list outside an event of arbitrarily small probability by tightness of each fixed valuation. For each listed $`r`$ it remains to bound

```math
(S_r S_d f)\,H_{r,N},\qquad
H_{r,N}=\mathbb E_{m,n}
1_{\{A_{\le M}=r\}}\gamma(A)T_B G .
```

We have $`\|H_{r,N}\|_\infty\le\|G\|_\infty`$ and $`\|H_{r,N}\|_2\to0`$. For the latter use the spectral theorem on $`G`$. It suffices to have scalar decay after replacing $`T_B G`$ by $`\psi(B)`$ for any phase $`\psi`$. Fourier inversion on the exponent vectors at the finitely many primes $`p\le M`$ expands the cutoff as an integral of phases modifying $`\gamma`$ at these primes only, up to constant phases. Every modified $`\gamma`$ remains nonpretentious. Thus scalar decay follows exactly as in the application of Frantzikinakis, Klurman and Moreira, Theorem 3.1 at https://arxiv.org/pdf/2407.08360#page=12 , in the finitely generated proof. The aperiodic phase occurs on the two linear factors of the first numerator. Both spectral and Fourier integrations use dominated convergence.

Finally $`|S_r S_d f|`$ has the distribution of $`|f|`$ for every $`N`$. Splitting at $`|S_r S_d f|\le D`$ bounds the product norm by

```math
D\|H_{r,N}\|_2+\|G\|_\infty\|f1_{\{|f|>D\}}\|_2,
```

which tends to zero by first taking $`N`$ large and then $`D`$ large. Sum over the fixed finite list, then let the truncation and approximation errors decrease to zero. This finishes (1).

## Positive-measure recurrence

Put $`h=\mathbb E(1_E\mid\mathcal X_p)`$. Both $`h`$ and $`1_E-h`$ inherit (C) by commuting orthogonal projection. Applying $`T_2`$ also preserves (C). Normalize by $`T_{1/(m^2+n^2)}`$ in each integral and apply (1) to replace the first two tests by $`T_2h`$ and $`h`$ with an error tending to zero in the average. The third replacement by $`h`$ is exact by conditioning. Frantzikinakis and Mountakis, Theorem 4.1 at https://arxiv.org/pdf/2508.09778#page=17 , on the pretentious factor gives an intersection integral at least $`\mu(E)^3/2`$ for a set of pairs of positive upper density, with all terms nonnegative. This proves (2).
