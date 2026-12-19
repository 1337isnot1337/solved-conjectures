# A two-part completeness theorem with a count of the splits

Let $A,B$ be disjoint finite sets of integer bases at least two, with

```math
 \sum_{a\in A}\frac1{a-1}\ge1,\qquad
 \sum_{b\in B}\frac1{b-1}\ge1,\qquad \gcd(A\cup B)=1 .
```

For any fixed positive cutoff $s$, use the labelled subset sums
$P(A),P(B)$ of the [uniform density theorem](density-one.md).
Let their natural densities be $\alpha_A,\alpha_B$. They exist by
the [prefix result](prefix-density.md) and are positive by bounded gaps.

**Theorem.** As $z$ tends to infinity through the integers,

```math
 \#\{(u,v)\in P(A)\times P(B):u+v=z\}
   =(\alpha_A\alpha_B+o(1))z .
```

We count the distinct **values** of the summands. In particular every
sufficiently large integer is a subset sum for $A\cup B$. Neither
part need have gcd one. There is no restriction on common powers in
the labelled version. When no two bases have a common positive power,
this gives strong completeness for the ordinary set of powers, since
any finite deletion is contained in a sufficiently long initial segment.

This removes the separate coprime part in
[Fan, Theorem 1.6](https://arxiv.org/html/2607.14071v7).
The conclusion is still partial for Erdős 124. A single family of
reciprocal mass one has no such partition.

## The comparison operators for the two parts

Use the [translation proof](translations.md) for each part separately.
We explain exactly which arguments require gcd one.

If a part has at least two multiplicatively independent bases, the
rotation and separation arguments hold within that part. In the
reference-cut estimate a zero for $\sigma=1$ would require a common
power of **all** the bases, also impossible by independence of just
two of them. Neither the prefix density lemma nor summability of the
overlap errors uses gcd one. Therefore the translation estimate (1)
holds independently of the gcd. We can use the same subsequence of
$M=4^k$ for both parts by adding the two summable sequences of window
errors before taking the subsequence.

If all bases in a part are powers of one primitive integer, its
reciprocal sum can reach one only if it contains 2. Indeed, for a
primitive integer at least 3 the sum is bounded by
$`(3/2)\sum_{j\ge1}3^{-j}=3/4`$. For 2 without its first power the
bound is $`(4/3)\sum_{j\ge2}2^{-j}=2/3`$. All powers of 2 starting at
exponent $s$ give exactly the nonnegative multiples of $2^s$ as sums,
and the remaining labels in that part add no other residue. In this
case select every power of 2 alone.

For each part $D$ form $K_D=K_v$ from the selected powers in
$`[e^M,e^{3M}]`$ as in the [convolution argument](density-one.md).
Write $`f_{D,z}=1_{P(D)\cap[0,z]}`$. We claim that along the chosen
subsequence

```math
 \lim_{M\to\infty}\limsup_{z\to\infty}
 z^{-1/2}\|f_{D,z}-K_D*f_{D,z}\|_2=0 .                          \tag{1}
```

This is immediate in the binary case by periodicity, since all the
translations in $K_D$ preserve the residue and the support radius is
fixed as $z\to\infty$. Otherwise we use (2) of the convolution argument
with the following small extension. Start the descent uniformly at
**any** $N\ge n(3M+R)$. The extra cost of the steps above $n(3M+R)$
is bounded by a constant times

```math
 \sum_{n>n(3M+R)}\left(\epsilon_n+e^{3M}/L_n\right)=o(1)
```

uniformly in $N$, by geometric growth. This gives
$`Q(N,0)-Q(N,v)=o(1)`$ uniformly. Parseval and
$`0\le\widehat K_D\le1`$ then give

```math
 L_N^{-1}\|h_N-K_D*h_N\|_2^2
 \le Q(N,0)-Q(N,v)=o(1).
```

Take the last $N$ with $a_N\le z$. We have $L_N=O(z)$ and the
restriction of $1-h_N$ to $[0,z]$ agrees with $f_{D,z}$. Truncation
introduces at most $O(e^{3M})$ endpoint positions where the convolution
may differ, with bounded pointwise error. Letting $z$ tend to infinity
first proves (1).

## Complementary summands

The union of the selected rays has gcd one among its bases. This
remains true if a part made up of powers of two was replaced by the
single base 2. The rational separation argument in the density proof
therefore gives a fixed $\delta>0$ with

```math
 1-\widehat K_A(\theta)\widehat K_B(\theta)\ge\delta
 \quad\text{for }\|\theta\|>e^{-M}.
```

Let $U$ be uniform on the integers from zero through
$`\lfloor e^{M/2}\rfloor-1`$. Write $f=f_{A,z}$ and $g=f_{B,z}$.
By Fourier inversion,

```math
 |(f*g)(z)-(U*f*g)(z)|
 \le\int |1-\widehat U|\,|\widehat f|\,|\widehat g|\,d\theta .
```

On $`\|\theta\|\le e^{-M}`$ we have
$`|1-\widehat U|=O(e^{-M/2})`$, so the cost is $O(e^{-M/2}(z+1))$
by Cauchy–Schwarz. On the complement use

```math
 1\le\delta^{-1}\left((1-\widehat K_A)+(1-\widehat K_B)\right).
```

By Cauchy–Schwarz and Parseval the outer integral is bounded by

```math
 2\delta^{-1}
 \left(\|f-K_A*f\|_2\|g\|_2+\|f\|_2\|g-K_B*g\|_2\right).
```

Dividing by $z$, the iterated limit superior is zero by (1).

Finally $`U*f`$ has average tending to $\alpha_A$ on $[0,z]$ as
$z\to\infty$ for fixed $M$, by natural density and a bounded endpoint
loss. Except at the left end of length at most $e^{M/2}$ it is
uniformly at least $`\alpha_A-o_{M\to\infty}(1)`$ by lower Banach
density. Thus its mean absolute deviation from $\alpha_A$ tends to
zero in the same iterated limit. Since $0\le g\le1$ and its average
tends to $\alpha_B$, we obtain the assertion by replacing $`U*f`$
by $\alpha_A$ in the convolution at $z$. The original count
$`(f*g)(z)`$ is independent of $M$, so the conclusion holds for the
whole sequence of integers.
