# An infinite two-representation set of exponent $`\sqrt6-2`$

[Question](README.md) · [Source comparison and self-review](power-review.md) · [Integer checks](check_power.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1136)

[Plasma AI’s October construction](https://github.com/plasma-ai/erdos/blob/bdb2d5d5baaee57fc2dfe588810e501d6063c745/wiki/research/leads/balanced_auxiliary_prime_density/loss_refinement.md#L13-L31) already gives the exponent $`\sqrt6-2`$ at every sufficiently large cutoff. The [improvement here](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/priority-20261228.md#two-representations) replaces the factor $`\exp(-C\sqrt{\log x\log\log x})`$ by $`\exp(-C\sqrt{\log x})`$.

**Theorem.** Put $`\alpha=\sqrt6-2=0.4494897\ldots`$. There is a set $A$ of positive integers such that every integer has at most two representations as $a+b$ with $`a,b\in A`$ and $`a\le b`$, and for all sufficiently large real $x$,

```math
 x^\alpha\exp(-C\sqrt{\log x})\ \le
 A(x)=\#(A\cap[1,x])\ \le\ x^\alpha
```

for some absolute $C$. In particular $`A(x)=x^{\alpha+o(1)}`$ throughout the tail.

The question of [Erdős, Sárközy and Sós, Problem 9](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18) concerns a lower bound by a **positive constant times the square root**. Our set still has $`A(x)/\sqrt x\to0`$. This is a partial result.

We use [Cilleruelo's encoding of primes by discrete logarithms](https://arxiv.org/pdf/1209.0326). We change each digit by a rounded random linear combination of earlier digits. Small guards ensure that equality of sums still decodes the original digit sums in the positions common to both summands. In the higher positions present in only one summand, equality of three representations imposes **two independent conditions**. To ensure independence for every triple we take a sphere in a short prefix of each block.

## 1. Blocks of primes

Use natural logarithms. For each $`i\ge1`$ take a prime $`2^i\lt q_i\lt 2^{i+1}`$ by Bertrand's postulate. Write

```math
 Q_0=1,\qquad Q_k=\prod_{i=1}^k q_i,\qquad
 U_k=Q_k^\alpha e^{-10k}.
```

Then $`\log Q_k=\tfrac12(\log2) k^2+O(k)`$. Start at a sufficiently large fixed $k_0$ that for $`k\ge k_0`$ the intervals $`(U_k/2,U_k]`$ are disjoint and increasing and $`U_k/2>q_k`$. For each prime $p$ in this interval take its raw digits

```math
 0\le b_i(p)\le q_i-2,\qquad
 g_i^{b_i(p)}\equiv p\pmod {q_i},\qquad 1\le i\le k,
```

for a fixed primitive root $g_i$ at each position. The same roots are used in every block.

Let $t=t(k)$ be the first index with $`Q_t\ge\sqrt{Q_k}`$. Since $`p\le U_k\lt Q_t`$, the first $t$ raw digits distinguish all the primes of the block by the Chinese remainder theorem. Keep a largest class $`\mathcal P_k`$ of primes with the same value of

```math
 \sum_{i=1}^{t} b_i(p)^2 .
```

This integer has $`O(4^k)`$ possibilities. By the prime number theorem, for all sufficiently large $k$,

```math
 |\mathcal P_k|\ge c_0\frac{U_k}{4^k\log U_k}\ge U_k e^{-2k}.
 \tag{1}
```

Here $c_0>0$ is an absolute constant. Three distinct retained primes have noncollinear prefixes, since a line intersects a Euclidean sphere in at most two points.

## 2. The encoding

Independently at each $i$ take a uniform vector $`\theta_i\in[0,1)^{i-1}`$, **shared across all blocks**. The vector at $i=1$ is empty. Put $`M_i=4q_i`$ and set

```math
 d_i(p)=\left(
     2b_i(p)+\left\lfloor M_i\sum_{h\lt i}\theta_{ih} b_h(p)\right\rfloor
           \right)\bmod M_i
```

with least nonnegative residue. Use mixed radices $`4M_i`$ and write $`W_j=\prod_{i=1}^j4M_i=16^j Q_j`$, with $W_0=1$. The encoded integer is

```math
 a(p)=\sum_{i=1}^k (M_i+d_i(p)) W_{i-1}.
```

It lies in $`[W_k/4,W_k)`$. Each digit of a sum is below $`4M_i`$, so there are no carries. At a given position zero, one or two present summands give disjoint digit ranges, respectively

```math
 \{0\},\quad [M_i,2M_i),\quad [2M_i,4M_i).
```

Thus a sum determines the unordered pair of block lengths. The encoding is injective within a block as well. At the first differing raw digit the two shifts agree, and doubling the distinct raw values gives distinct residues. All encoded integers are therefore distinct.

### Low positions

Suppose two encoded sums agree and both summands are present up to position $l$. Their **raw digit sums** agree up to $l$. To prove this inductively, assume equality for earlier raw digits. Then the two real inputs to the floors on one side have the same sum as those on the other side. Adding the floors can change this comparison by at most one. Equality of the encoded digit sums modulo the even integer $M_i$ implies that this difference of floor sums is even, hence zero. The two doubled raw digit sums are now congruent modulo $M_i$. They both lie in $`[0,4q_i)`$, so they agree as integers.

Consequently all representations of one integer by block lengths $`k\ge l`$ have prime products congruent modulo $Q_l$. If $k=l$ every product is below $`Q_k`$ because $`2\alpha<1`$. Unique factorization leaves only one unordered representation, including the case of a repeated prime.

### High positions

Now let $`k>l`$. Three distinct representations of one sum must have three distinct primes $`p_1,p_2,p_3\in\mathcal P_k`$ in the larger block, since fixing one summand fixes the other. Their high digits $d_i$ must agree for all $`l\lt i\le k`$.

Fix these three primes and let $`i>\max(l,t(k))`$. For $`r=2,3`$ write

```math
 v_r=(b_h(p_r)-b_h(p_1))_{h\lt i}.
```

These two integer vectors have rank two by the sphere condition. The pair $`(\theta_i\cdot v_2,\theta_i\cdot v_3)`$ modulo one is uniform on the two-dimensional torus. Indeed every nonconstant integer Fourier character has zero integral since the corresponding integer combination of the vectors is nonzero.

If $`d_i(p_r)=d_i(p_1)`$, the coordinate $`\theta_i\cdot v_r`$ modulo one is within $`1/M_i`$ of $`-2(b_i(p_r)-b_i(p_1))/M_i`$ modulo one, by subtracting the two floors. Both conditions can therefore hold with probability at most $`4/M_i^2`$. This uses a necessary condition on the two differences, with no independence assumption on the individual floors. The conditions use independent rows across $i$, because the vectors are built from the **raw** digits. Writing $`s=\max(l,t(k))`$, the probability of the required high coincidences is at most

```math
 \prod_{s\lt i\le k}\frac4{M_i^2}
 \ \le\ \left(\frac{Q_s}{Q_k}\right)^2 .
 \tag{2}
```

## 3. Counting the triples

Fix $`k>l\ge k_0`$ and abbreviate $`X=Q_k,\ Y=Q_l,\ U=U_k,\ V=U_l`$. Let $`Z_{kl}`$ count ordered triples of distinct representations of a common sum with these lengths before any deletions, always putting the larger block first in each representation.

The prime products are distinct by unique factorization and disjointness of the prime intervals. They are at most $UV$ and must be congruent modulo $Y$. There are no triples unless $`Y\le UV`$. In that case, each of $Y$ residue classes contains at most $`2UV/Y`$ possible products, and a product determines the two primes. Thus there are at most $`8(UV)^3/Y^2`$ possible triples before imposing the high conditions. The low product test is deterministic, so we can apply (2) to this entire list.

**Case $`l\ge t(k)`$.** Here

```math
 \mathbb E Z_{kl}\le 8(UV)^3/X^2.
```

In the nonempty case $`Y\le UV\le (XY)^\alpha`$ implies $`Y\le X^{\alpha/(1-\alpha)}`$. Hence

```math
 \frac{\mathbb E Z_{kl}}U
 \le 8 e^{-20k-30l}
 X^{2\alpha-2+3\alpha^2/(1-\alpha)}
 =8 e^{-20k-30l},
```

where the power vanishes because $`\alpha^2+4\alpha=2`$.

**Case $`l\lt t(k)`$.** We have $`Q_t\le 2^{k+1}\sqrt X`$ by minimality. The estimate becomes

```math
 \frac{\mathbb E Z_{kl}}U
 \le 8 U^2 V^3 Y^{-2}(Q_t/X)^2
 \le 8 e^{-20k-30l} 4^{k+1}
        X^{2\alpha-1}Y^{3\alpha-2}.
```

Both powers are negative. The factor multiplying $`8e^{-20k-30l}`$ tends to zero uniformly in $l$ since $`\log X\gg k^2`$.

## 4. A single set at all scales

Write $`Z_k=\sum_{l=k_0}^{k-1}Z_{kl}`$. By (1) and the two estimates,

```math
 \sum_{k\ge k_0}\frac{\mathbb E Z_k}{|\mathcal P_k|}<\infty .
```

Choose one realization with $`\sum_k Z_k/|\mathcal P_k|<\infty`$, possible by finite expectation. In every block $k$ delete each larger-block summand appearing in any counted triple. This removes at most $`3Z_k`$ elements, hence at most half the block for all sufficiently large $k$. Every potential triple has been destroyed. The markers preclude triples mixing different length pairs, and the equal-length case was already excluded. Deletion cannot create representations.

For $`W_k\le x\lt W_{k+1}`$ the surviving set $A$ includes at least $`|\mathcal P_k|/2`$ integers up to $x$, while blocks beyond $`k+1`$ have yet to begin. Thus

```math
 \tfrac12 Q_k^\alpha e^{-12k}\ \le\ A(x)
 \le\sum_{j=k_0}^{k+1} U_j\le 2Q_{k+1}^\alpha e^{-10(k+1)}
```

for all sufficiently large $k$, since $`U_{j+1}/U_j\to\infty`$. We have $`\log x=\log Q_k+O(k)`$ and $`k\asymp\sqrt{\log x}`$. As $`Q_{k+1}/Q_k\lt2^{k+2}`$, the upper bound is eventually at most $`Q_k^\alpha\le x^\alpha`$. The lower bound gives the claimed estimate for every sufficiently large $x$.

[Source comparison, limitations and checks](power-review.md)
