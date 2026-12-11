# Choosing the parameters and changing the masks

Here is the schedule for [the construction](setup.md). We adapt the [schedule for two-sided bounds](https://github.com/1337isnot1337/solved-conjectures/blob/b761a7693667046d20cca164b7c4ae3227a3a133/research/ruzsa-slow-bases/schedule.md). There is now no need to split or merge extension fields in the masks.

## 1. Periods, denominators and lifetimes

Use epochs $`[N,AN)`$ on the stage index axis with $`A=2^{20}`$ and $`N`$ running through large powers of $`A`$. At each epoch introduce an ordinary prime $`p`$ and an auxiliary prime $`\sigma`$, and retire the previous ones in that epoch. Choose

```math
 \log p=z_N+O(1),\qquad \log\sigma=z_N d_N^{0.60}+O(1).
```

The subscript means evaluation at $`N`$. We specify the congruences on both primes below. No prime used in these two roles is reused. Set $`K_p=\lceil d_N^{0.80}\rceil`$, $`k_\sigma=\lceil d_N^{0.01}\rceil`$. For $`m_\sigma`$ take the least power of three at least $`d_N^{0.01}`$ in alternate epochs, and use powers of five in the others. This makes overlapping auxiliary moduli coprime. Ordinary and auxiliary primes exceed five.

Put $`e=\lfloor d_N\rfloor`$. The following are **finite preparations at each fixed level** $`e`$.

1. Allocate $`A^3(e+1)`$ distinct periods for the prospective digit pairs at the prime. Use primes in $`[B_e,2B_e]`$, $`B_e=2^{2^{e^2}}`$. Use four disjoint lists at this level according to the epoch number modulo four. The prime number theorem permits this for all large levels. Periods in overlapping lifetimes are pairwise coprime. The allocation suffices because the contribution of a prime born at $`N`$ never exceeds $`A^2N`$ in log size and each pair accounts for $`2\log p`$.
2. At each period $`s`$ choose signs $`\epsilon_1,\ldots,\epsilon_s`$ so that for all integer sums $`m`$ we have $`\left|\sum_{1\le a,b\le s,\ a+b=m}\epsilon_a\epsilon_b\right|\le 2s^{3/4}`$. With independent fair signs the terms from distinct unordered off-diagonal pairs on an anti-diagonal are independent fair signs. Each occurs twice and there is at most one diagonal term. The exponential bound for sums of independent signs gives failure probability $`O(s\exp(-c_1\sqrt s))`$ over all sums.
3. Choose positive integer shifts $`\tau_b`$ for all coordinates of this list so that each member $`u=\tau_b+i`$ ($`1\le i\le s_b`$) has an odd prime divisor to exponent one dividing none of the other members. Assign a different prime greater than all periods to each member. At its assigned prime $`q`$ prescribe $`\tau_b+i\equiv q\bmod q^2`$. For each other coordinate prescribe a shift avoiding divisibility by $`q`$ for all its members. Apply the Chinese remainder theorem.
4. Require the quadratic character modulo $`p`$ of each member to be its assigned sign. To do this take $`p\equiv1\bmod8`$. Prescribe its quadratic character modulo each distinguished prime to be the assigned sign and take $`p\equiv1`$ modulo all other odd prime divisors of the members. Quadratic reciprocity gives the requirement in a fixed reduced residue class of primes. The prime number theorem in arithmetic progressions furnishes such a prime in $`[2^{z_N},2^{z_N+1}]`$ for large enough $`N`$ at fixed level. In particular it can exceed twice every member and all thresholds in [the coloring lemma](colors.md), including its last size estimate.

Apply steps 3 and 4 also to the $`k_\sigma`$ consecutive denominators in [the auxiliary construction](rows.md), with its chosen signs and with $`\sigma`$ in place of $`p`$. At fixed level there are only finitely many possible $`k_\sigma`$ and this adds finitely many thresholds for the prime number theorem in arithmetic progressions.

Here are explicit conventions for taking $`d`$ sufficiently slow. Let it be continuous, nondecreasing and unbounded, with slope in $`[0,1]`$ as a piecewise linear function of $`\log j`$. Hold each integer level as long as needed before increasing to the next. Require $`d(j)\le\sqrt{\log\log j}`$ and, at any stage of level $`e`$, require even the product of **all** allocated periods at levels $`e-2,\ldots,e+2`$ to be at most $`\log j`$. Take the first index at level $`e`$ sufficiently large for the prime and coloring choices for that level to work thereafter, including enough primes to avoid the earlier epochs. These are finitely many eventual requirements at each level, involving only fixed data. One can arrange the increase into the next level on a log interval of length one after its thresholds hold. For a fixed ratio of indices the values of $`d`$ differ by a bounded amount and are asymptotic. For the period product in a lifetime we use the bound at **birth** for each prime separately. Hence the product of all periods in any nearby comparison is at most $`(\log j)^{O(1)}`$. Also the smallest active $`\log s_b`$ exceeds $`2^{C d}`$ eventually for every fixed $`C`$. The function $`h=j d^{-0.30}`$ is increasing on a tail and has derivative $`O(h/j)`$ where defined.

The new auxiliary prime enters at one third of the epoch, with zero shifts and marked, while the previous one stays live. At the midpoint make the new prime live and freeze the old one with zero shifts. Unmark the new one before this exchange and mark the old one afterwards, with separate steps at fractions $`5/12`$ and $`7/12`$ of the epoch. Drop the old one at two thirds. Thus if an auxiliary coordinate is present at just one of two stages at distance at most $`10h`$, it is marked at that stage. At every stage there is one live prime. No live prime is marked.

We may run the schedule beginning one epoch before the first stage used in the set, preparing the preceding primes there. All assertions concern sufficiently late stages.

Take $`R`$ to be the largest power of two at most $`8j/9`$. This delays each doubling to $`9/8`$ of its nominal index, away from the other reserved times. All reserved times in an epoch are then separated by at least a fixed multiple of $`N`$. Round scheduled times to integer indices.

## 2. The exponent of each ordinary prime

Ignore the small term $`\log R`$ when choosing exponents. At the start of each epoch let the previous prime carry the whole prescribed ordinary log size $`N-h_N`$, rounded down to a multiple of $`2\log p_{\mathrm{prev}}`$. At the end let the new prime do so for $`AN-h_{AN}`$. In between, decrease the previous contribution linearly to zero, rounded to the same lattice. For the new prime take $`j-h_j`$ minus the **unrounded** linear interpolation of the ideal previous contribution $`N-h_N`$ to zero, rounded down to a multiple of $`2\log p`$. This is increasing with derivative, wherever defined, between $`1/2`$ and $`2`$ before rounding for large $`N`$. Each individual change adds or drops one digit pair. Before adjustments the two lists of changes separately have spacing at least $`c_A z`$. The total absolute change in any interval of length $`t\le 10h`$ is $`O(t+z)`$, and the **decreases alone** total at most

```math
 \frac{2t}{A-1}+O(z).
```

Here and below an interval that meets an epoch boundary is split there.

Space the ordinary changes also from each other and from the reserved times. We need gaps $`\gg_A z`$ between ordinary changes and gaps $`\gg_A z d^{0.60}`$ about the auxiliary insertions and removals. One implementation removes intervals of radius $`10(1+\log\sigma)`$ around the auxiliary modulus changes and of radius $`z_N`$ around other reserved times and at the ends of the epoch. Map the ideal epoch by increasing constant speed onto the remaining length, skipping the removed intervals. This changes times by $`O(z d^{0.60})`$ and the speed on the retained pieces is between $`1/2`$ and one. The two lists still separately have gaps $`\gg_A z`$. Divide the retained pieces into bins of length between $`c z_N`$ and $`2c z_N`$ for a sufficiently small fixed $`c`$. Each bin has at most two events. Put them at the trisection points in their original order. This gives the required gaps and keeps the endpoint prescriptions. To avoid a rounding change right at an endpoint, include any change assigned to the endpoint in the last bin of its own epoch.

Consequently $`\log W=j-h+O(z d^{0.60})`$ and $`\log H=h+O(z d^{0.60})`$. In intervals of length $`t\le10h`$, total absolute changes of log moduli are $`O(t+z d^{0.60})`$, and the sum of decreases is at most

```math
 2t/(A-1)+O(z d^{0.60})\le h/100
```

for all sufficiently large indices. The auxiliary and row changes are included here. All exponents are $`O(d)`$. In particular a pair of stages at distance at most $`10h`$ differs in each ordinary prime's length by $`O(d^{0.70})`$ pairs.

The difference $`h_j-h_k`$ for $`0\le j-k\le10h`$ is $`O(h^2/j)=O(z d^{0.40})`$. Thus $`\log H_i=h+O(z d^{0.60})`$ at both indices. Each difference in exponent is confined to the marked suffix.

## 3. Matrices and separation of changes

Keep the diagonal zero. At each prime refresh the off-diagonal entries of $`B_p`$ one at a time by independent uniform elements of $`\mathbb F_p`$. Keep the last row and column zero during the addition or deletion of their pair. Set them to zero one entry at a time before deletion and sample them one entry at a time after insertion. At each stage there is at most one exceptional row and column per prime. All off-diagonal entries in the remaining square submatrix are independent and uniform, also conditional on the exceptional entries. Recompute the marked suffix at each size change, without changing the common denominators or colors.

Space these elementary changes and all the reserved events by at least $`T^3`$ stages, using the largest local $`T`$ in the epoch and its neighbors. Within each gap between reserved events or size changes, run repeated complete passes through the off-diagonal entries. Allow buffers of $`O((d+1)^2 T^3)`$ stages at each end for insertion or deletion preparations and for rounding to a whole number of passes. These lengths are $`o(z)`$, so all gaps between complete refreshes are $`o(z)`$. Consequently we have the following two properties.

- stages at distance at most $`T`$ differ by at most one structural change,
- matrices used at stages with $`j/3\le k\le j`$ and $`j-k\ge z d^{0.65}`$ use disjoint random draws.

The actual values of live auxiliary shifts can change independently every stage. The following corrections have their own timing too.

## 4. Passing between moduli

At a change from $`L`$ to $`PL`$ or back, use $`L`$ for the smaller modulus. For an ordinary change take $`P=p^2`$ and let $`\ell`$ be the entire power of $`p`$ already in $`L`$, possibly one. For an auxiliary change take $`P=P_\sigma`$ and $`\ell=1`$. For a row doubling take $`P=2`$ and $`\ell`$ the smaller row modulus. Set $`U=L/\ell`$. In every case $`U`$ is invertible modulo $`P`$. For $`0\le l\lt L`$ put

```math
 C(l)=[U^{-1}\lfloor l/\ell\rfloor]_P .
```

The extra residue of the integer $`l+L a`$ is

```math
 [\lfloor l/\ell\rfloor+U a]_P=[U(a+C(l))]_P.
```

Take $`C_j(l)=C(l)`$ on the smaller side close to this change, with zero correction on the larger side. Use zero throughout for row doublings.

To enter and leave a corrected range without a modulus change, use $`C_j(l)=[C(l)]_{2^v}`$ with $`v`$ running between zero and $`\lceil\log P\rceil`$. Change $`v`$ by at most a fixed number per stage. Keep a plateau of length at least $`T^3`$ right by the modulus change and a zero interval of at least that length between runs. This fits since the available gaps are $`\gg_A\log P`$ on either side and $`T^3=o(z)`$, taking the fixed speed sufficiently large. Now $`C_j(l)\le 2^{O(z d^{0.60})}`$. Within distance $`T`$ on a common modulus, both corrections use the same $`C`$ with exponents differing by $`O(1+j-k)`$, allowing exponent zero.
