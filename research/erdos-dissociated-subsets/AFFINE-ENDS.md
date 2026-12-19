# The strong odd-set bound by replacing the end of a binary path

[Issue 1101](https://github.com/1337isnot1337/solved-conjectures/issues/1101) · [Problem and sources](screening.md) · [Weighted tree argument](WEIGHTED-TREE.md) · [Exact arithmetic](affine_ends.py)

**Partial theorem, 12 December 2026.** For a nonempty finite set $`P`$ of positive odd integers, let $`d(P)`$ be the maximum cardinality of a subset with all subset sums distinct. Then

```math
 \max P\le\tfrac75\min P\quad\Longrightarrow\quad
 |P|\le 2^{d(P)-1}.
\tag{1}
```

This saves one full element in the extraction threshold within the indicated range. There is no restriction on size or spacing. More generally, for positive reals assume that in every ternary zero relation the coefficient sum is zero or has magnitude at least $`q`$. For $`q\ge2`$ a sufficient ratio in (1) is $`1+q/5`$. Without any coefficient condition a sufficient ratio is $`7/6`$.

For comparison, the positive form of [Erdős 963(ii)](https://www.erdosproblems.com/963) asks for $`|P|\le2^{d(P)}-1`$ at arbitrary ratio. See [Erdős, 1965, p. 188](https://old.renyi.hu/~p_erdos/1965-02.pdf#page=8). The stronger exponent in (1) allows summation over valuation classes. In particular the exact positive form follows for integer sets in which **each nonempty class of equal two-adic valuation separately** has ratio at most $`7/5`$, even if the whole set has arbitrarily large ratio. Indeed, number the classes by increasing valuation starting at one. An independent choice from each earlier class extends any dissociated subset of class $`i`$, since the term of least valuation cannot cancel. Divide that class by its common power of two and apply (1). Its size is at most $`2^{d(P)-i}`$ and the sum is at most $`2^{d(P)}-1`$.

The [single-pivot obstruction of Plasma AI, L270](https://erdosproblems.ai/wiki/theory/number_theory/L270_recentered_pivot_obstruction) applies to the stronger odd-set extraction at every fixed ratio above one. We use their [eight-point theorem](https://github.com/plasma-ai/erdos/blob/bdb2d5d5baaee57fc2dfe588810e501d6063c745/wiki/research/erdos_963/affine_eight.md) in a different selection rule. Where a path would be too short, we can sometimes replace its final part by a five-set inside a single subtree. The proof below counts how often this option is available.

## A geometric lemma

Call a set affinely dissociated if it has no nonzero ternary relation with coefficient sum zero. For every integer $`k\ge0`$ and every $`X\subset[0,1]`$ with $`|X|=2^k+1`$, there exist an affinely dissociated $`B\subset X`$ with $`|B|=k+2`$ and a center $`c\in B`$ such that

```math
 \sum_{x\in B}|x-c|\lt5+2c .
\tag{2}
```

For $`k\le2`$ the cost is automatic. Any two or three distinct points work. For five ordered points, the first three together with one of the last two have distinct restricted pair sums, since at most one choice satisfies the possible outer-pair equality. This supplies the required four points.

To derive the theorem, take $`k`$ with $`2^k\lt |P|\le 2^{k+1}`$. A singleton is immediate. Normalize $`2^k+1`$ points by writing $`p=A+Lx`$ where $`A=\min P`$ and $`L=\max P-A`$. Apply (2). A zero relation on the corresponding original points with nonzero coefficient sum $`s`$ would give

```math
 |s|(A/L+c)\le\sum_{x\in B}|x-c|\lt5+2c .
```

This is impossible if $`|s|\ge q\ge2`$ and $`qA/L\ge5`$, or if $`|s|\ge1`$ and $`A/L\ge6`$ since $`c\le1`$. In the odd case $`s`$ must be even. A balanced relation is excluded by affine dissociation, so $`d(P)\ge k+2`$ as claimed.

## The two kinds of choices

Let $`k\ge3`$. Assign distinct integer labels preserving zero relations on $`X`$, as in the [weighted tree proof](WEIGHTED-TREE.md). Build the binary tree on these labels by splitting each nonsingleton at the lowest binary digit on which its elements differ. Depth counts splits, starting at zero. The total mass of leaves at weights $`2^{-\mathrm{depth}}`$ is one.

Put $`h=k+1`$ and $`t=k-3`$. Mark each node at depth $`t`$ containing at least eight points. Write $`\alpha`$ for the number of marks divided by $`2^t`$. Call a leaf deep when it has depth at least $`h`$, and let $`g`$ be the number of deep leaves divided by $`2^h`$. These proportions need not add to one.

* At a deep leaf take the leaf itself as center. From each sibling subtree along its path take the point nearest to the center, and use the $`h`$ cheapest of these points. Their total cost is $`F`$.
* At a mark, the eight-point theorem supplies five affinely dissociated points in its subtree. Write them in increasing order as $`x_1,\ldots,x_5`$ and set $`c=x_4`$. From each of the $`t`$ external sibling subtrees take the nearest point to $`c`$. Write $`J`$ for the sum of these external costs. The five internal points cost

```math
 \sum_{i=1}^5 |x_i-c|=2c+x_5-x_1-x_2-x_3\le 2c+1.
\tag{3}
```

Both selections have $`k+2`$ points. Both are affinely dissociated. Indeed subtract the center label in a balanced relation on the labels. Differences from external points have distinct two-adic valuations, strictly lower than the valuations of any nonzero differences within the terminal subtree. If any external coefficient is used, the least valuation cannot cancel. The remaining points are already affinely dissociated in the original real coordinates. Here the terminal subtree at a deep leaf is just the singleton.

We need either $`J\lt4`$ at a mark or $`F-2c\lt5`$ at a deep leaf. For the dichotomy, a marked node has at most eight leaves of depth less than $`h`$ below it, since these lie within three more splits. An unmarked node at depth $`t`$ has at most seven leaves altogether. A path ending early occupies at least one of the unmarked slots at depth $`t`$. Consequently

```math
 2^k+1-2^h g\le (7+\alpha)2^t,\qquad
 g\gt(1-\alpha)/16 .
\tag{4}
```

## Costs at one scale

For $`1/n\le r\lt1/(n-1)`$, $`n\ge2`$, use $`n`$ equal consecutive cells in $`[0,1]`$, closed at the left and with $`1`$ in the last cell. The length of this range of $`r`$ is $`1/(n(n-1))`$. If $`m(r)`$ sibling subtrees on a given path have a representative within distance $`r`$ of its center, the sum of the $`b`$ cheapest distances, provided there are at least $`b`$ siblings, is

```math
 \int_0^1 (b-m(r))_+\,dr.
\tag{5}
```

In each occupied cell the tree restricted to the representatives there, with unary vertices suppressed, has total leaf mass one. Its path lengths are at most the corresponding $`m(r)`$, since each split inside the cell supplies a sibling within distance $`r`$. Thus the sum of $`2^{-m(r)}`$ over those representatives is at most one.

We use the [integer inequality from the weighted tree proof](WEIGHTED-TREE.md). For integral $`u`$, nonnegative integral $`a`$ and any positive integer $`j`$,

```math
 u_+\le a+j-1+2^{u-a-j}.
```

In particular if $`\mathbb E\,2^{u-a}\le T`$ then $`\mathbb E\,u_+\le\mathbb E\,a+\psi(T)`$ where

```math
 \psi(T)=\min_{j\ge1,\ j\in\mathbb Z}(j-1+2^{-j}T).
```

For $`T\ge2`$ one minimizer is $`\lfloor\log_2 T\rfloor`$. The function is increasing and $`\psi(2^j)=j`$ for positive integral $`j`$.

## Many marks

Suppose $`\alpha\ge4/27`$. Truncate the tree at depth $`t`$ and assign one representative to each leaf of this truncated tree. At a mark use its selected center. Elsewhere choose any point of the corresponding subtree. For $`m(r)`$ at a representative use the external siblings on the truncated path, allowing the nearest point from each entire sibling subtree.

In the sum of $`2^{-m(r)}`$ over all cells, unmarked representatives contribute at least their total original truncated leaf mass $`1-\alpha`$. Hence the average over marks satisfies

```math
 \mathbb E_{\rm mark}\,2^{t-m(r)}
 \le 1+(n-1)/\alpha\le 1+27(n-1)/4=:T_n .
```

Using (5) with $`b=t`$ and no charges gives

```math
 \mathbb E_{\rm mark}J
 \le \sum_{n\ge2}\frac{\psi(T_n)}{n(n-1)}\lt4 .
\tag{6}
```

## Few marks

If $`\alpha\lt4/27`$, (4) implies $`g\gt23/432`$. Use the full tree with the leaves themselves as representatives. Give cell $`i`$, numbered from zero, charge $`a_i=0`$ for $`n\le3`$ and $`a_i=\lfloor 6i/n\rfloor`$ otherwise. Put $`w_i=2^{-a_i}`$. In every cell the sum of $`2^{h-m(r)}`$ is at most $`2^h`$. Each leaf that is not deep contributes at least two before weighting. There are more than $`(1/2-g)2^h`$ such leaves. Writing $`a(c)`$ for the charge at the center, the uniform average over deep leaves therefore obeys

```math
\begin{aligned}
 \mathbb E_{\rm deep}\,2^{h-m(r)-a(c)}
 &\le \frac{\sum_i w_i-(1-2g)w_{n-1}}g
 \\ &\le \frac{432}{23}\sum_{i=0}^{n-2}w_i+2w_{n-1}=:V_n .
\end{aligned}
```

For every center, the charge is at most $`6c`$ and occurs only for $`r\lt1/3`$. Thus the integrated charge is at most $`2c`$. Using (5) with $`b=h`$ gives

```math
 \mathbb E_{\rm deep}(F-2c)
 \le \sum_{n\ge2}\frac{\psi(V_n)}{n(n-1)}\lt5 .
\tag{7}
```

## Strict inequalities

The [rational check](affine_ends.py) sums through $`n=512`$. Use $`T_n\le8n`$ and $`V_n\le32n`$ thereafter. On $`2^{9+j}\lt n\le2^{10+j}`$ this bounds the two values of $`\psi`$ by $`13+j`$ and $`15+j`$. The block has total weight $`2^{-10-j}`$, so the two tails are at most $`14/512`$ and $`16/512`$, respectively. Including these tails the bounds are strictly below $`3988/1000`$ and $`4997/1000`$. This proves (6) and (7), completing the geometric lemma.

This is a written partial result without independent review or Lean verification. The odd-set argument does not yet cover arbitrary ratios, including the interval between $`7/5`$ and $`2`$. The unrestricted Erdős problem remains open here.
