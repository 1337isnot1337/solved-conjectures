# Full rays of rearranged dot products without the Erdős–Weiss subsequences

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. Two questions of Erdős and Weiss

Let $`a_n\uparrow\infty`$ and $`x_n\downarrow0`$ be positive real sequences, indexed from 1. Write

```math
C(\pi)=\sum_{j\ge1}a_jx_{\pi(j)},\qquad
D=\sum_{j\ge1}a_jx_j.
```

Let $`S(a,x)`$ consist of the values of $`C(\pi)`$ for all bijections of the positive integers, and $`I(a,x)`$ of the values for which we can take $`\pi^2=\mathrm{id}`$. Thus fixed points and infinitely many disjoint swaps are allowed in $`I(a,x)`$. Sums may be infinite.

In Theorem 1 of *Dot product rearrangements*, Paul Erdős and Gary Weiss prove that the following condition implies $`S(a,x)=[D,\infty]`$.

**Condition (2).** There are positive integers $`n_1\lt n_2\lt\cdots`$ and $`m_1\lt m_2\lt\cdots`$ such that

```math
a_{n_k}x_{m_k}\longrightarrow 0,\qquad
\sum_{k\ge1}a_{n_k}x_{m_k}=\infty.
```

Question 1 asks whether the full ray, condition (3), implies (2) for the given pair. The preceding Note asks whether $`I(a,x)=S(a,x)`$ always holds. See Theorem 1 on p. 412 and both questions on p. 417. <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=4> · <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=9>

**Theorem.** Both answers are negative. The constructions in §§3 and 4 each give a pair of strictly monotone positive sequences with integer $`a_n`$ and $`D\lt\infty`$ for which (2) fails and $`I(a,x)\ne S(a,x)=[D,\infty]`$. Every value in the ray occurs using only finite cycles.

* In §3 at most one three-cycle in addition to disjoint swaps suffices for every value. Involutions miss the interval $`(D+5/2,D+3)`$.
* In §4 exactly one permutation gives $`D+1`$. It has one cycle of each length $`n\ge2`$ and infinitely many fixed points. For each fixed positive integer $`r`$, permutations with all cycle lengths at most $`r`$ miss an interval ending at $`D+1`$.

Robert Young's example on p. 411 already gives a negative answer to the Note by a short deduction in §2. His pair has a gap above the minimum. To answer Question 1 we fill the ray while bounding the sum of the products below 1 in any selection with distinct column indices.

## 2. The cost of crossing a cut

For strictly monotone sequences as above, put

```math
d_i=a_{i+1}-a_i,\qquad b_i=x_i-x_{i+1},\qquad w_i=d_i b_i.
```

Use $`\sigma=\pi^{-1}`$, so column $`x_m`$ is paired with row $`a_{\sigma(m)}`$. For $`[i]=\{1,\ldots,i\}`$ put

```math
H_i=\sum_{m\le i}a_{\sigma(m)}-\sum_{m\le i}a_m.
```

The first $`i`$ rows have the smallest sum among all sets of $`i`$ rows, so $`H_i\ge0`$. Using $`x_m=\sum_{i\ge m}b_i`$ and changing the order of summation of nonnegative terms gives

```math
C(\pi)=\sum_{i\ge1}b_i\sum_{m\le i}a_{\sigma(m)}
      =D+\sum_{i\ge1}b_i H_i.
```

The last equality splits each finite inner sum into the sum of the first $`i`$ rows and $`H_i`$. It holds even at infinity and proves that $`D`$ is the minimum. We call $`\sum_i b_iH_i`$ the excess.

A cut $`i`$ is preserved if $`\sigma([i])=[i]`$. Otherwise at least one row of index at most $`i`$ is replaced by one of index at least $`i+1`$, so $`H_i\ge d_i`$. Crossing the cut costs at least $`w_i`$. If $`\sigma(i)\ge i+2`$, the other $`i-1`$ rows cost at least $`\sum_{j\lt i}a_j`$, so

```math
H_i\ge a_{i+2}-a_i\ge d_{i+1}.
```

An adjacent swap at $`i`$ crosses just cut $`i`$ and costs exactly $`w_i`$ in excess. More generally the swap of $`i\lt j`$ costs $`(a_j-a_i)(x_i-x_j)`$. For disjoint swaps these excesses add, even for infinitely many swaps, by grouping nonnegative costs on the pairs and singletons. When permutations act separately on consecutive finite blocks, all cuts between blocks are preserved and the contributions inside each block depend only on that block.

### What follows from Young's example

Erdős and Weiss credit Robert Young with the pair $`a_i=2^{2^i}`$, $`x_i=1/a_{i+1}`$ as an example where the ray fails. The comparison with involutions below is a further deduction from this pair. <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=3>

Here $`a_{i+1}=a_i^2`$, so $`D=\sum_i 1/a_i\lt\infty`$ and

```math
w_i=(1-1/a_i)(1-1/a_{i+1})
```

increases strictly to 1. Every nonidentity permutation crosses some cut, hence costs at least $`D+w_1`$. For the three-cycle $`(\sigma(1),\sigma(2),\sigma(3))=(2,3,1)`$ fixing all later indices, the excess is

```math
T=w_1+(a_3-a_1)b_2
 =w_1+(1-4/256)(1-1/256).
```

Thus $`1\lt T\lt w_1+w_3\lt2`$, since $`w_1=45/64`$ and $`w_3=(1-1/256)(1-1/65536)`$. A single adjacent swap costs less than 1. Two disjoint adjacent swaps cost at least $`w_1+w_3`$ together, since the later one starts at 3 or beyond. A nonadjacent swap starting at $`i`$ costs at least

```math
(a_{i+2}-a_i)b_i=(a_i^2-1)(1-a_i^{-3})\gt2.
```

No involution therefore gives $`D+T`$. The gap $`(D,D+w_1)`$ in $`S(a,x)`$ leaves Question 1 untouched.

## 3. A full ray with swaps and one three-cycle

### How to exclude condition (2)

For both constructions set

```math
a_1=1,\qquad d_i=2^{i^2},\qquad a_{i+1}=a_i+d_i,\qquad
b_i=\frac{w_i}{d_i},\qquad x_m=\sum_{i\ge m}b_i.
```

We will choose the weights $`0\lt w_i\le3`$ separately in each example. Then $`a_i`$ are strictly increasing integers tending to infinity. Since $`d_{i+1}/d_i=2^{2i+1}\ge8`$, we have $`x_m\le24/(7d_m)`$ by geometric summation. The sequence $`x_m`$ decreases strictly to zero. For $`m\ge2`$,

```math
a_m\le1+\frac87 d_{m-1}\le2d_{m-1},\qquad
a_mx_m\le\frac{48}{7}\,2^{1-2m}.
```

In particular $`D\lt\infty`$. We claim that (2) fails whenever

```math
d_{i+1}b_i\ge1\quad\text{for every }i,\qquad
W=\sum_{i\,:\,w_i\lt1}w_i\lt\infty.
```

Take any selection of products $`a_jx_i\lt1`$ with distinct column indices $`i`$. For $`j\ge i+2`$ we would have $`a_jx_i\ge d_{i+1}b_i\ge1`$. For $`j\le i`$ use $`a_jx_i\le a_ix_i`$. The remaining case satisfies

```math
a_{i+1}x_i=a_ix_i+w_i+d_ix_{i+1}
          \le a_ix_i+w_i+a_{i+1}x_{i+1},
```

and can occur only when $`w_i\lt1`$. Summing these bounds gives at most $`2D+W`$. Any sequence of products tending to zero has only finitely many terms at least 1. With distinct column indices its sum is therefore finite, even with no restriction on the row indices.

### Attaining the ray

Choose

```math
w_1=w_2=1,\qquad w_{4k}=\frac32\,2^{-k}\quad(k\ge1),\qquad
w_i=3\quad\text{otherwise}.
```

Here $`W=3/2`$ and $`d_{i+1}b_i=2^{2i+1}w_i\ge8`$, since at $`i=4k`$ this product is $`3\cdot2^{7k}`$. Thus (2) fails.

On the first three positions use the identity, the swap of 1 and 2, or the rotation $`(\sigma(1),\sigma(2),\sigma(3))=(2,3,1)`$. The first two choices have excesses 0 and 1. For the rotation the two crossed cuts contribute

```math
d_1 b_1+(d_1+d_2)b_2
 =w_1+(1+d_1/d_2)w_2=17/8.
```

Independently, swap any subset of the pairs $`(4k,4k+1)`$, $`k\ge1`$. Their excesses sum to any prescribed number in $`[0,3/2]`$ by binary expansion, with every swap used for the upper endpoint. The resulting intervals

```math
[0,3/2],\qquad [1,5/2],\qquad [17/8,29/8]
```

cover $`[0,3]`$. The pairs $`(4k+2,4k+3)`$, $`k\ge1`$, are still free. Swapping the first $`q`$ of them adds $`3q`$ for any integer $`q\ge0`$. Swapping all gives $`+\infty`$. These choices define a bijection because the triple and all the pairs are disjoint and every unused position is fixed. Thus $`S(a,x)=[D,\infty]`$.

### What the swaps miss

A swap of $`i`$ with $`j\ge i+2`$ has excess at least $`d_{i+1}b_i\ge8`$. An involution of excess strictly below 3 can therefore use only adjacent swaps starting at 1, 2 or $`4k`$ for $`k\ge1`$. The first two overlap, so at most one can be used. This bounds the excess by $`1+3/2`$. Conversely the binary choices with or without the first swap cover $`[0,5/2]`$, and the swap of 3 and 4 has excess 3. Hence

```math
I(a,x)\cap[D,D+3]=[D,D+5/2]\cup\{D+3\}.
```

For instance the rotation with binary excess $`5/8`$ gives $`D+11/4`$, a value no involution gives.

## 4. A value forcing cycles of every finite length

Keep $`a_i,d_i`$ from §3 and choose new gaps $`b_i`$. In this section $`x_m=\sum_{i\ge m}b_i`$ and $`D`$ refer to the new pair. Partition the positive integers into consecutive blocks

```math
B_2,P_2,B_3,P_3,\ldots,\qquad
\lvert B_n\rvert=n,\qquad \lvert P_n\rvert=2.
```

Put $`s_n=\min B_n`$. We choose the gaps so that rotating the first $`k+1`$ points of $`B_n`$ costs exactly $`k/n!`$. A cut $`i`$ lies inside a block if both $`i`$ and $`i+1`$ belong to the block. Set

```math
b_i=
\begin{cases}
1/\bigl(n!(a_{i+1}-a_{s_n})\bigr) & \text{inside }B_n,
\\ (1+1/n)/d_i & \text{inside }P_n,
\\ 2/d_i & \text{between blocks}.
\end{cases}
```

### Checking the products

Inside $`B_n`$ the difference $`a_{i+1}-a_{s_n}`$ is a sum of successive gaps ending in $`d_i`$, so lies between $`d_i`$ and $`8d_i/7`$. Thus $`1/(2n!)\le w_i=d_ib_i\le1/n!`$. The other weights are in $`(1,2]`$. The convergence estimates of §3 apply, and

```math
W\le\sum_{n\ge2}\frac{n-1}{n!}
=\sum_{n\ge2}\left(\frac1{(n-1)!}-\frac1{n!}\right)=1.
```

Since $`s_2=1`$ and $`s_{n+1}=s_n+n+2`$, we have $`s_n\ge n(n-1)/2`$. Inside $`B_n`$ this gives

```math
d_{i+1}b_i=2^{2i+1}w_i\ge\frac{2^{n(n-1)}}{n!}\ge2.
```

The last fraction starts at 2 and increases by a factor $`2^{2n}/(n+1)`$ at each step. On all other cuts the bound follows from $`w_i\gt1`$. Hence (2) fails again.

### All costs from finite cycles

For $`0\le k\lt n`$, send each of $`s_n,\ldots,s_n+k-1`$ to its successor under $`\sigma`$, and send $`s_n+k`$ to $`s_n`$. Fix the rest of $`B_n`$. The choice $`k=0`$ fixes the whole block. Each crossed cut $`s_n\le i\lt s_n+k`$ has $`H_i=a_{i+1}-a_{s_n}`$, contributing $`1/n!`$ as intended.

These choices realize every excess in $`[0,1]`$. At stage $`n`$, a remainder in $`[0,1/(n-1)!]`$ lies in some interval $`[k/n!,(k+1)/n!]`$ with $`0\le k\lt n`$. Subtracting $`k/n!`$ leaves a remainder at most $`1/n!`$, which tends to zero. Taking all maximal digits gives 1 by the telescoping sum above.

For a finite excess $`t\gt1`$ choose the integer $`q`$ with $`q\lt t\le q+1`$. Swap $`q`$ distinct pairs $`P_n`$ with $`n`$ so large that the sum of their reciprocals is at most $`t-q`$. This is possible since $`t-q\gt0`$, even at integer $`t`$. Each swap adds $`1+1/n`$, leaving a remainder in $`[0,1]`$ for the $`B_n`$. Taking every pair swap gives $`+\infty`$. All choices act bijectively on disjoint finite blocks, so together they give a permutation. This proves (3).

### Uniqueness and bounds on cycle lengths

Now consider **any** permutation of excess at most 1. Every cut between blocks and every cut inside a pair $`P_n`$ must be preserved, since its weight exceeds 1. Each $`B_n`$ is therefore invariant and every point of every $`P_n`$ is fixed. Moreover $`\sigma(i)\le i+1`$ for all $`i`$, since a larger image would cost at least $`d_{i+1}b_i\ge2`$ at cut $`i`$ alone.

Split each $`B_n`$ at all its preserved interior cuts. Each resulting interval of integers $`[u,v]`$ is invariant. For $`u\le i\lt v`$ some $`m\le i`$ must have $`\sigma(m)\gt i`$, since cut $`i`$ is crossed. The bound $`\sigma(m)\le m+1`$ forces $`m=i`$ and $`\sigma(i)=i+1`$. Thus $`\sigma(v)=u`$, and this interval forms one cycle. On every interior cut of that cycle,

```math
b_iH_i=\frac{a_{i+1}-a_u}{n!(a_{i+1}-a_{s_n})}\le\frac1{n!}.
```

Allowing $`1/n!`$ at every interior cut of every $`B_n`$ gives the upper bound $`\sum_{n\ge2}(n-1)/n!=1`$. A preserved cut contributes zero. Any split therefore loses at least $`1/n!`$ in its block, and no other block can make up the loss. Hence excess 1 forces one full rotation on every $`B_n`$. These rotations do give 1. Their union with the fixed points is the unique $`\sigma`$, so its inverse is the unique $`\pi`$ with $`C(\pi)=D+1`$.

More generally, if the excess is at most 1 and the cycles have length at most $`r`$ for a positive integer $`r`$, then each $`B_n`$ must split into at least $`\lceil n/r\rceil`$ intervals. Counting just the preserved cuts shows that permutations with this cycle bound miss

```math
(D+1-\Delta_r,D+1],\qquad
\Delta_r=\sum_{n\ge2}\frac{\lceil n/r\rceil-1}{n!}
\ge\frac1{(r+1)!}.
```

In particular the same pair defeats every fixed bound on cycle lengths, although finite cycles suffice for every value.
