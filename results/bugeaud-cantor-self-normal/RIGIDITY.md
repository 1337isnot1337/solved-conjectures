# Identifying an invariant measure from affine copies

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3370)

We give the fixed-base step for [Bugeaud, Problem 10.60](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=240). The parameter in that problem selects the map. This step concerns the distribution of a proposed limiting orbit measure after the map has been fixed.

## 1. Statement

Let $`0\lt r\lt1`$. Take a finite family of similarities

```math
 S_i(t)=rt+u_i,\qquad S_i([0,1])\subset[0,1],
```

with at least two maps, distinct translations and positive probabilities $`p_i`$ summing to 1. Let $`\mu`$ be the law of $`\sum_{j\ge0}r^j u_{i_j}`$ for independent symbols with these probabilities. Assume **exponential separation**. For some $`c\in(0,1)`$ and arbitrarily large integers $`n`$, distinct words of length $`n`$ give images of 0 separated by at least $`c^n`$. In particular this holds if the first-level closed intervals have disjoint interiors.

Fix $`b>1`$ with $`\log b/\log r`$ irrational. Write $`T(x)=bx-\lfloor bx\rfloor`$ on $`[0,1]`$. Let $`P_b`$ be its unique absolutely continuous invariant probability, the Parry measure. See [Bugeaud, Section 9.3, p. 207](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=225).

**Theorem.** Suppose $`\nu`$ is a $`T`$-invariant probability on $`[0,1]`$ and

```math
 \nu\ll \int (L_{a,t})_*\mu\,d\Pi(a,t),
 \qquad L_{a,t}(y)=ay+t,
 \tag{1}
```

for some finite positive Borel measure $`\Pi`$ on $`(\mathbb R\setminus\{0\})\times\mathbb R`$. Then $`\nu=P_b`$.

Here $`\ll`$ in (1) means absolute continuity. The affine parameters may be dependent, the mixing measure may be singular, and an individual image need not be an invariant measure.

First note that there are $`C\ge1`$ and $`0\lt\alpha\le1`$ such that

```math
 \mu(J)\le C |J|^\alpha
 \tag{2}
```

for every interval $`J`$. Two of the similarities have distinct fixed points. For some $`l`$ the images of $`[0,1]`$ by their $`l`$th iterates are separated by a positive distance $`e`$. If $`Q(h)`$ is the supremum of the masses of intervals of length $`h`$, then for $`h\lt e`$,

```math
 Q(h)\le(1-\min_i p_i^l)\,Q(h/r^l).
```

Indeed at least one of the two words cannot contribute. Iteration gives (2), decreasing the exponent if necessary. Thus (1) implies that $`\nu`$ has no atoms.

## 2. Counting words with a frequency bias

Use greedy digits $`d_j(x)=\lfloor bT^{j-1}x\rfloor`$. For $`x\in[0,1)`$ there are $`M=\lceil b\rceil`$ possible digits, starting at 0. Fix a word $`w`$ of length $`k\ge1`$, its cylinder $`I_w`$ and $`p=P_b(I_w)`$. Write $`A_w(v)`$ for the number of occurrences of $`w`$ wholly inside a finite word $`v`$, with overlaps.

**Counting lemma.** Given $`\delta>0`$, for some $`\eta\in(0,1)`$ and all sufficiently large $`m`$, there are at most $`b^{(1-\eta)m}`$ length-$`m`$ prefixes $`v`$ realized on $`[0,1)`$ with

```math
 \left|A_w(v)/m-p\right|\ge\delta .
 \tag{3}
```

### An exponential estimate for Lebesgue measure

Put $`a_j=d_j(1)`$, using the actual orbit of 1 even if it reaches 0. A uniform point of $`[0,1)`$ has a digit sequence obtained by concatenating independent random words. The possible words are

```math
 a_1\cdots a_{l-1}j,\qquad 0\le j\lt a_l,\quad l\ge1,
 \tag{4}
```

each with probability $`b^{-l}`$. Indeed, with $`s_l=\sum_{i=1}^l a_i b^{-i}`$ and $`s_0=0`$, the intervals

```math
 [s_{l-1}+j b^{-l},s_{l-1}+(j+1)b^{-l})
```

partition $`[0,1)`$ since $`s_l\to1`$. These are cylinders of the indicated words, each mapped linearly onto $`[0,1)`$ by $`T^l`$. To see this, insert an arbitrary remainder $`z\in[0,1)`$ after the word. Every suffix starting at or before the lowered digit has value strictly below the corresponding tail of the expansion of 1, since the decrease of at least one at the last digit dominates the inserted remainder. In particular each such value is less than 1, which is the greedy remainder condition. The new remainder is again uniform, giving independence.

Let $`Y`$ denote the uniform starting point and let $`L_i`$ be the lengths of successive words in this decomposition. They have an exponential tail. The probability

```math
 \frac{1}{\mathbb E L_1}
 \mathbb E\!\left[\sum_{j=0}^{L_1-1}\delta_{T^jY}\right]
```

is absolutely continuous, since each $`T^j`$ has finitely many affine branches of nonzero slope. It is invariant by telescoping, since $`T^{L_1}Y`$ and $`Y`$ have the same law. Thus this probability is $`P_b`$.

Let $`R_i`$ count starts of $`w`$ in the $`i`$th word, including starts whose occurrence runs across a boundary. Then $`Z_i=R_i-pL_i`$ has mean zero and $`|Z_i|\le L_i`$. It depends only on the words numbered $`i,\ldots,i+k-1`$. In each residue class modulo $`k`$ these variables are independent, with the same law. For some $`C_0`$ and all sufficiently small $`|t|`$ we have $`\mathbb E e^{tZ_i}\le e^{C_0t^2}`$ by the exponential tail and the zero mean.

For any fixed $`h>0`$ the probability that

```math
 \max_{0\le j\le m}\left|\sum_{i=1}^j Z_i\right|>hm
 \quad\text{or}\quad
 \max_{1\le j\le m+1} L_j>hm
 \tag{5}
```

is exponentially small in $`m`$. For the first event take a union over the $`m`$ prefixes and $`k`$ residue classes. For either sign the exponential bound for a class exceeding $`hm/k`$ is $`\exp(-thm/k+C_0mt^2)`$ for a sufficiently small fixed $`t>0`$. The second event uses the tail directly. Outside (5), counting the complete words in the first $`m`$ digits leaves an error of at most $`hm`$ from the last incomplete word and at most $`k-1`$ from starts extending beyond the prefix. Hence the absolute discrepancy from $`mp`$ is at most $`2hm+k`$. In particular the Lebesgue measure of the prefixes with bias at least $`\delta/2`$ is exponentially small.

### From probability to cardinality

Call a word *full* if any remainder in $`[0,1)`$ can follow it. Its cylinder then has length $`b^{-m}`$. For each realized length-$`m`$ word $`v`$, form $`v^0`$ by lowering its last nonzero digit by one. Leave the all-zero word unchanged. This gives a full word. Suffixes starting at or before the change decrease compared with the original admissible suffix with zero remainder, since the inserted remainder contributes strictly less than the decrease. The other suffixes have only zeros before the inserted remainder.

At most $`m+1`$ original words give any one image, since specifying the changed position or the absence of a change recovers $`v`$. At most $`k`$ occurrences are affected in the count. For large $`m`$ the images of the words in (3) therefore have bias at least $`\delta/2`$. Their distinct cylinders are disjoint, each of length $`b^{-m}`$. The exponential estimate times $`(m+1)b^m`$ proves the counting lemma.

## 3. Avoiding translates of the exceptional set of words

Keep $`w,\delta,\eta`$ fixed. For sufficiently large $`m`$ let $`\mathcal V`$ be the set of reduced words $`v^0`$ arising from (3), together with the all-zero word. Use the similarities

```math
 y\longmapsto \sum_{i=1}^m v_i b^{-i}+b^{-m}y
 \qquad(v\in\mathcal V)
```

to form an attractor $`F`$ and its uniform Bernoulli measure $`\tau`$. These are full words with disjoint cylinder interiors. Put

```math
 d=\frac{\log|\mathcal V|}{m\log b}\le 1-\eta/2,
 \qquad \rho=\min(\alpha,\eta/2)>0 .
```

At level $`N`$ the intervals have length $`R=b^{-mN}`$, their interiors are disjoint and each word has mass $`R^d`$. Thus $`\tau`$ gives at least $`R^d`$ to the closed radius-$`R`$ ball about every point of $`F`$. Also $`\tau(J)\le C_m|J|^d`$ for every interval of positive length, by taking a level with interval length just larger than $`|J|`$.

Fix any image $`\sigma=(L_{a,t})_*\mu`$ with $`a\ne0`$. We claim that, uniformly for every translation $`u`$,

```math
 \sigma\{x:\mathop{\mathrm{dist}}(x,F+u)\le R\}
 \le C_{m,a,t}R^{\rho/2}.
 \tag{6}
```

When $`F`$ is a singleton this follows from (2). Otherwise apply [Shmerkin, Theorem 7.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v189-n2-p01-s.pdf#page=58) to $`\sigma`$ and the reflected measure $`\check\tau`$. We may take $`m`$ large enough that $`b^{-m}\lt r`$. Both are homogeneous self-similar, with contraction ratios $`r`$ and $`b^{-m}`$ having irrational logarithmic ratio. Conjugating by an affine map multiplies separations by a fixed positive factor in absolute value. The second system has separation at least $`b^{-mn}`$ at every depth $`n`$ by disjoint interiors. Hence the two exponential separation bounds hold along a **common** sequence of depths. In the polynomial formulation of [Definition 6.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v189-n2-p01-s.pdf#page=49), degree at most $`n-1`$ corresponds to differences of depth-$`n`$ translations. Adjusting the fixed exponential constant absorbs this shift.

For clarity the lower $`L^q`$ dimension used here is

```math
 D_q(\xi)=\liminf_{l\to\infty}
 \frac{-\log \sum_{I\in\mathcal D_l}\xi(I)^q}{(q-1)l\log2},
```

where $`\mathcal D_l`$ partitions the line into half-open intervals of length $`2^{-l}`$. A power bound with exponent $`s`$ gives $`D_q\ge s`$ by bounding $`q-1`$ of the powers by the largest mass. Shmerkin's theorem gives, for every finite $`q>1`$,

```math
 D_q(\sigma*\check\tau)=
 \min(1,D_q(\sigma)+D_q(\check\tau))\ge d+\rho .
```

Take $`q`$ so large that $`(1-1/q)(d+3\rho/4)>d+\rho/2`$. For all sufficiently fine scales the defining sum is at most $`2^{-l(q-1)(d+3\rho/4)}`$. Bounding a single term and covering an interval by a bounded number of dyadic cells of comparable length gives

```math
 (\sigma*\check\tau)([u-2R,u+2R])\le C_{m,a,t}R^{d+\rho/2}.
```

If $`x`$ lies in the set on the left of (6), there is a point of $`F`$ within $`R`$ of $`x-u`$. Its radius-$`R`$ ball has $`\tau`$-mass at least $`R^d`$. Integration in $`x`$ proves (6).

Now choose $`\epsilon>0`$ with $`\epsilon\log M\lt(\rho/8)\log b`$. Consider the points for which at least $`(1-\epsilon)N`$ of the first $`N`$ successive disjoint length-$`m`$ blocks satisfy (3). Their first $`mN`$ digits can be reduced to a concatenation from $`\mathcal V`$. For each biased block record the changed position, with one extra choice for no change. For each other block use the zero word and record the entire original block. Since the positional value is linear in the digits, the difference between the original prefix value and the reduced one depends only on this record. The reduced value is in $`F`$ by zero continuation. The remainder of the original value is at most $`R`$. Thus the set is covered by radius-$`R`$ neighbourhoods of at most

```math
 2^N(m+1)^N M^{m\epsilon N}\le R^{-\rho/4}
```

translates of $`F`$, for every sufficiently large fixed $`m`$. The factor $`2^N`$ allows all choices of which blocks satisfy (3). By (6) the $`\sigma`$-measure tends to zero with $`N`$. In particular the Borel set on which this proportion bound holds for **all sufficiently large** $`N`$ is null for every such $`\sigma`$. This is the same set for all affine parameters, so it is null under (1) as well. No uniform constants in $`a,t`$ are required.

## 4. Invariance rules out a bias

Suppose $`\nu\ne P_b`$. Digit cylinders determine nonatomic measures since their lengths tend uniformly to zero. Choose $`w`$ with $`\nu(I_w)\ne p`$. By the pointwise ergodic theorem, for some $`\delta>0`$ there is a positive-$`\nu`$-measure set $`E`$ on which the limiting frequency differs from $`p`$ by more than $`2\delta`$. This set is invariant in the sense $`T^{-1}E=E`$, up to null sets. Thus the normalized restriction $`\nu_E`$ is invariant too. We may ignore the endpoint 1 and its exceptional digit.

Choose $`\epsilon`$ as in Section 3. By bounded convergence, the $`\nu_E`$-probability that the first $`m`$ digits fail (3) tends to zero. Fix a sufficiently large $`m`$ for all preceding estimates with this failure probability less than $`\epsilon/2`$. Apply the pointwise ergodic theorem under $`T^m`$ to the indicator of failure. The limiting proportion of failures has mean less than $`\epsilon/2`$. On a set of positive $`\nu_E`$-measure the limit is strictly less than $`\epsilon`$. This contradicts the null conclusion of Section 3 and proves the theorem.
