# Atoms of the limiting polynomial matrix law

[Main argument](PROOF.md) · [Commuting matrices on trees](TREES.md)

Let $`I=[-2\sqrt z,2\sqrt z]`$ with $`z\ge2`$. Suppose $`L_n(t)`$ is a real symmetric matrix of order $`n`$ with entries in $`\mathbb Z[t]`$, degree bounded independently of $`n`$ and operator norm at most $`C`$ throughout $`I`$, where $`C\ge1`$. Suppose $`n^{-1}\mathop{\mathrm{tr}}L_n(t)^k`$ converges coefficientwise to $`p_k(t)`$ for every $`k\ge0`$.

At each $`t\in I`$ the eigenvalue laws converge weakly to a probability $`\nu_t`$ on $`[-C,C]`$ with moments $`p_k(t)`$. This follows by compactness and polynomial approximation. The family is weakly continuous, since all its moments are continuous.

**Lemma.** After passing to a subsequence, there are countably many monic irreducible factors $`F(t,Y)\in\mathbb Z[t,Y]`$ of positive $`Y`$-degree with weights $`c_F>0`$. Outside a Lebesgue null set in $`I`$, the atomic part of $`\nu_t`$ is
```math
\sum_F c_F\sum_{F(t,y)=0}\delta_y.
```
At these parameters the roots for a given factor are real and simple, and different factors have disjoint roots. In particular each branch for the same factor has exactly the **same constant mass** $`c_F`$.

## 1. Factors and their limiting weights

Factor the characteristic polynomial over $`\mathbb Q(t)`$ into powers of monic irreducibles $`F`$. The factors have coefficients in $`\mathbb Z[t]`$ by Gauss's lemma and monicity. Every specialization on $`I`$ has all roots in $`[-C,C]`$. A factor of $`Y`$-degree $`s`$ has its coefficient of $`Y^{s-j}`$ bounded by $`\binom{s}{j}C^j`$ there. That coefficient has degree at most $`jR`$ in $`t`$ if the entries have degree at most $`R`$.

To see the degree bound, for each fixed $`n`$ the operator norm for real $`t`$ is $`O_n((1+|t|)^R)`$. Apply the elementary symmetric function bound to the roots as $`|t|\to\infty`$. It follows that only finitely many different factors of bounded $`Y`$-degree are possible across the sequence. Indeed interpolation at a fixed set of distinct points in $`I`$ bounds every integer coefficient.

Write $`m_n(F)`$ for the exponent, zero when the factor is absent. Pass to a subsequence where $`m_n(F)/n\to c_F`$ for every factor ever appearing. Then $`\sum_F c_F\deg_Y F\le1`$. Outside the countable set of zeros of the nonzero discriminants and pairwise resultants, all roots are simple and disjoint as stated. Each factor makes the claimed contribution to the limit. It remains to show that the residual measure has no atoms almost everywhere.

## 2. A logarithmic estimate for the residual measure

Delete all factors of $`Y`$-degree at most $`D`$, keeping all powers of the rest. Denote the remaining eigenvalue measure at $`t`$ by $`\sigma_{n,D,t}`$, still normalized by $`n`$. This converges weakly for every $`t`$ to the measure $`\sigma_{D,t}`$ obtained by subtracting the finitely many corresponding limiting contributions from $`\nu_t`$.

Take the product of the differences for all ordered pairs of **distinct** roots of the remaining polynomial over $`\mathbb Q(t)`$, each pair raised to the product of the two multiplicities. The result $`H_n(t)`$ is a nonzero integer polynomial, up to a sign a product of discriminants and resultants to integer powers. The empty product is one.

Let $`\omega`$ be the law of $`2\sqrt z\cos\theta`$ for uniform $`\theta\in[0,\pi]`$. Then every nonzero integer polynomial $`H`$ satisfies
```math
\int_I \log|H(t)|\,d\omega(t)\ge0.
```
Indeed for each complex root $`a`$, write $`t-a=\sqrt z\,u^{-1}(u^2-a u/\sqrt z+1)`$ on $`u=e^{i\theta}`$, taking the whole circle. The mean of $`\log|u-b|`$ there is $`\log\max(1,|b|)`$ by the power series of the logarithm and continuity of its integrable circle mean. Thus each root contributes at least $`\log\sqrt z`$, and the leading coefficient has absolute value at least one.

For $`B>0`$ set $`K_B(y,y')=\max(-B,\log|y-y'|)`$, with value $`-B`$ on the diagonal. At a generic real $`t`$ the diagonal mass of $`\sigma_{n,D,t}^{\otimes 2}`$ is at most $`1/(D+1)`$ since each remaining multiplicity divided by $`n`$ is at most that large. The other pairs give at least $`n^{-2}\log|H_n(t)|`$ in the truncated integral. Consequently
```math
\int_I\iint K_B\,d\sigma_{n,D,t}\,d\sigma_{n,D,t}\,d\omega(t)
\ge -B/(D+1).
```
First take $`n\to\infty`$, then $`D\to\infty`$ at fixed $`B`$. Bounded convergence applies both times, the first time by continuity of the truncated kernel. For the residual family $`\sigma_t`$ the resulting integral is nonnegative. But it is at most
```math
\log(2C)-B\int_I (\sigma_t\otimes\sigma_t)(\{(y,y):y\in\mathbb R\})\,d\omega(t).
```
Letting $`B`$ grow shows that the diagonal mass vanishes almost everywhere, which proves the lemma.
