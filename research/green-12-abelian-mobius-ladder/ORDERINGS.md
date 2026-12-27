# One ordering, all sizes

Let $`G`$ range over finite abelian groups of orders $`N\to\infty`$. Order each group uniformly at random. For each $`1\le m\le N`$ let $`A_m`$ consist of the first $`m`$ elements, put $`p=m/N`$ and write $`L_m`$ for the number of labelled tuples of [Green's Problem 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9) for $`A_m`$. There are no restrictions on orders of elements.

**Theorem.** With probability tending to one,

```math
 L_m\ge p^{15}N^{10}\qquad (1\le m\le N)
```

simultaneously. For any $`b_N\to\infty`$ with $`b_N\le N`$, the following maximum tends to zero in probability.

```math
 \max_{b_N\le m\le N}
 \left|\frac{L_m}{p^{15}N^{10}+2Nm^5}-1\right|.
```

In particular at $`m\sim cN^{3/5}`$, for fixed $`c>0`$, the ratio to Green's lower bound tends in probability to $`1+2c^{-10}`$. The theorem also gives the two conclusions for a random subset of any prescribed size tending to infinity.

We use the two deterministic estimates in [the sparse count](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/green-12-abelian-mobius-ladder/COUNT.md) and prove one more for densities bounded away from zero. All symbols below refer to $`A=A_m`$ at the size under consideration.

## The original matrices when all have small norm after centering

Use the [walk identity](https://github.com/1337isnot1337/solved-conjectures/blob/cdd61a749b8ed4d72c79f067ebcf6237dc62eb90/research/green-12-abelian-mobius-ladder/EXTERIOR.md). Write

```math
 E_s=P_s-J,\qquad a_0=\max_{s\in G}\|E_s\|_{\rm op},\qquad
 H_0=\mathbb E_s\operatorname{tr} E_s^6.
```

Suppose $`a_0\le1/16`$ and $`\kappa\le1/64`$. Then

```math
 1+x/2-2\kappa H_0\le D
 \le (1+a_0)^6+32\kappa(1+a_0^4(1/p-1)),\qquad
 H_0\le a_0^4(1/p-1).
```

Here $`D=L_m/(p^{15}N^{10})`$, $`x`$ is the variance of the normalized difference counts and $`\kappa`$ is the norm of the covariance operator. The bound for $`H_0`$ follows from the mean squared Hilbert–Schmidt norm $`1/p-1`$. For the upper bound use Cauchy–Schwarz in the walk identity, then the covariance bound and the triangle inequality for the Schatten norm of order six, just as on the exterior in the sparse count.

For the lower bound take $`Q_s=P_s`$ throughout the [punctured proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/green-12-abelian-mobius-ladder/PUNCTURED.md). Write $`V_0,Z_0`$ for the corresponding mean squares of $`\|E_s1\|`$ and $`\langle1,E_s1\rangle`$. There are no deletions or terms to restore. The projection $`JP_s\xi_{st}`$ is exactly symmetric, so the subtracted square is at most $`2V_0+3Z_0+2\kappa H_0`$. Also $`\mathbb E_s\langle1,E_s1\rangle=0`$. The retained square is at least

```math
 1+x+(4-2a_0)V_0+2Z_0-\frac{13}2\sqrt{\kappa V_0x}.
```

Subtract and use $`Z_0\le V_0`$ and $`x/2+7V_0/8\ge(13/16)\sqrt{V_0x}`$.

## Uniform estimates along the ordering

Write $`d=m^2/N`$. We first control the largest nonzero difference count $`\lambda`$ for all $`m\le N^{53/100}`$. At a given size the probability of including any specified $`2j`$ distinct points is at most $`p^{2j}`$, by sampling without replacement. The disjoint-pair bound in the sparse count therefore gives

```math
 \Pr(\lambda\ge 3j)\le N(ed/j)^j.
```

Use $`j=4`$ at $`m=\lfloor N^{1/4}\rfloor`$ and monotonicity to bound $`\lambda`$ by a constant at every smaller size with probability tending to one. For larger sizes up to $`N^{53/100}`$, take $`j=\lceil 4e(d+\log N)\rceil`$ and use a union bound over at most $`N`$ sizes, with failure probability at most $`N^2 4^{-4e\log N}`$. Thus $`\lambda=o(m^{1/5})`$ uniformly for $`b_N\le m\le N^{53/100}`$ on these events. The few-representations estimate yields $`L_m=(2+o(1))Nm^5`$ in this range. Moreover $`\gamma=m/d^3=N^3/m^5`$ tends to infinity uniformly up to $`N^{53/100}`$. For every such size, even below $`b_N`$, the single family of tuples with all rows equal gives the inequality because its ratio to the target is $`\gamma^2`$.

For the remaining sizes $`d>N^{3/50}`$. Take $`\epsilon=1/1000`$ and a fixed integer $`k`$ with $`2k\epsilon>6`$. For a single size first use the independent inclusion model with parameter $`p=m/N`$. The Fourier and three-colour matrix moment bounds of [the separation proof](https://github.com/1337isnot1337/solved-conjectures/blob/cdd61a749b8ed4d72c79f067ebcf6237dc62eb90/research/green-12-abelian-mobius-ladder/EXTERIOR-CHECKS.md#two-matrix-estimates) apply uniformly, including when $`p`$ stays large. In each expectation the contribution from each distinct repeated label is bounded by $`p`$. The exceptional support term $`2N^{2k}(e/4)^m`$ is negligible uniformly. Summing the Markov bounds over all characters and all shifts costs at most $`O_k(N^{2-2k\epsilon})`$ in failure probability for that size.

Condition on getting exactly $`m`$ elements. This multiplies the failure bound by at most $`N+1`$, since $`m`$ is a mode of the binomial law. The conditional law is exactly that of $`A_m`$. A union bound over sizes gives, with probability tending to one, the simultaneous estimates

```math
 \kappa=O(N^{2\epsilon}/d),\qquad
 \alpha=O(N^\epsilon/\sqrt d).
```

Here $`\alpha`$ uses the punctured matrices, with the missing row and column handled as in the sparse count. These union bounds require no independence between different sizes.

## Applying the three estimates

When $`p\le 1/64`$, the punctured criterion applies since $`\kappa\alpha^4d^{5/2}=O(N^{6\epsilon}/\sqrt d)=o(1)`$. Along any sequence with $`p\to0`$ in this range, the first deterministic estimate in the sparse count gives the claimed asymptotic formula, because $`(\alpha^6+\kappa\alpha^4)/p=O(N^{6\epsilon}\gamma/d)=o(1+\gamma^2)`$.

For any fixed lower bound $`p\ge c>0`$ we have $`d\ge c^2 N`$ and $`a_0\le\alpha+(1+\sqrt m)/d=O_c(N^\epsilon/\sqrt N)`$ by restoring the star. Thus $`D\le1+o(1)`$ by the first section. When $`p<1`$, the lower bound there gives $`D\ge1`$ for all sufficiently large orders, since $`x\ge (1-p)^2/d`$ and

```math
 \frac{2\kappa H_0}{x}
 \le\frac{2\kappa a_0^4 d}{p(1-p)}
 =O_c(N^{-1+6\epsilon}).
```

We used $`1-p\ge1/N`$. At $`p=1`$ equality holds. In this whole range $`\gamma=o(1)`$.

This proves the simultaneous inequality by taking $`c=1/64`$. The asymptotic estimates are uniform as well. Otherwise one could choose offending orderings and sizes on the displayed events along a subsequence with an error bounded away from zero. Passing to a further subsequence, the sizes stay in one of the two ranges separated by $`N^{53/100}`$ and the densities converge. The estimate for that range and limiting density gives a contradiction.
