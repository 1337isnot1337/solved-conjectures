# Two hubs on opposite parity classes

[Botsford's second family in Section 16, p. 23](https://zenodo.org/records/22966207/files/bound_paper.pdf#page=23) consists of a path together with two hubs joined by a path of length two. One hub can be joined to any subset of the even positions on the original path and the other to any subset of the odd positions.

**Theorem.** On $`N`$ vertices this family has $`\Theta(2^{N/2})`$ different cycle spectra. In fact, the subfamily where **both** hubs have at least two neighbors on the original path has only $`O(2^{(1/2-\rho)N})`$ spectra for some $`\rho>0`$.

## 1. Encoding the cycles

Let $`C`$ be the set of path positions joined to either hub. If $`|C|<2`$ there are no cycles. Otherwise discard the two unused tails, translate the first and last positions of $`C`$ to $`0,n`$, and rename the hubs according to the new parity. Thus $`n\le N-4`$. Reflecting the path also preserves the spectrum up to renaming the hubs.

Define $`D`$ by subtracting two from each even cycle length and four from each odd cycle length. This is reversible because parity is preserved. A cycle using the joining path consists of it, one edge at each hub leading to the original path, and a segment of odd length on that path. Deleting the middle vertex of the joining path leaves a bipartite graph. Consequently the odd members of $`D`$ are **exactly** the odd positive differences of $`C`$. Every even positive difference is also in $`D`$, via a cycle using a single hub. An even cycle uses at most $`n+3`$ vertices. Hence

```math
 \Delta(C)\subseteq D\subseteq[1,n+1],\qquad
 D\cap(2\mathbb Z+1)=\Delta(C)\cap(2\mathbb Z+1).
```

Extra even lengths require both hubs and two neighbors of each on the original path. If either hub has at most one such neighbor then $`D=\Delta(C)`$, and the [interval theorem](DIFFERENCES.md) gives the upper bound after summing over $`n`$.

## 2. When both hubs have two or more path neighbors

Suppose that for a sequence of spans $`n`$ there are $`2^{n/2-o(n)}`$ or more distinct outputs of this type. Choose one input $`C`$ for each. Apply the [large-container argument for differences](DIFFERENCES.md#the-large-containers) with $`A=C`$ and missing set $`[1,n]\setminus D`$. This is legitimate because the input determines the output, the missing set determines it up to the single bit at $`n+1`$, and the displayed inclusion still forbids a difference from the missing set.

Thus for at least $`2^{n/2-o(n)}`$ outputs we may fix an arithmetic progression $`Q`$ of size $`n/2+o(n)`$ and step one or two, a fixed outlier set $`F=C\setminus Q`$, and an output container $`B_0`$ of size $`n/2+o(n)`$. Outside $`B_0`$ every position in $`[1,n]`$ is present. The container covers, up to $`o(n)`$ holes, either the upper half or the odd positions, respectively.

We use [the comparison of input and output counts](DIFFERENCES.md#what-a-large-family-forces). On linearly many distinct free positions $`d`$, it is impossible to have disjoint pairs of input positions in $`Q`$ such that **either** bit being present forces $`d\in D`$. Indeed independent fair input bits would force nearly three quarters of these positions, whereas independent output bits would typically occupy only half. Splitting at $`5/8`$ and using binomial tails gives an exponential saving on one side or the other. We may discard exponentially few inputs first.

For step two, $`F`$ contains at least two points of the parity opposite to $`Q`$. The [step-two argument](DIFFERENCES.md#step-two) supplies the forbidden disjoint pairs for odd $`d`$ between $`n/8`$ and $`n/4`$. This only uses $`\Delta(C)\subseteq D`$.

For step one, an endpoint of $`Q`$ must be within $`o(n)`$ of an endpoint of $`[0,n]`$. Otherwise, along a subsequence, a positive fraction of the largest **odd** positions can only come from differences within $`F`$. Their output bits are fixed, contradicting the count since all but $`o(n)`$ of those positions belong to $`B_0`$. Reflect the path so $`Q`$ extends to $`n-o(n)`$ on the right. Then $`0\in F`$.

Apart from exponentially few inputs, $`C`$ contains a consecutive pair $`y,y+1`$ in $`Q\cap[7n/8,n]`$. Indeed one can test linearly many disjoint pairs there, each present with probability $`1/4`$ under fair input bits. Fix any input with such a pair. For each even integer

```math
                         5n/8\le d\le 3n/4
```

both $`d`$ and $`d-3`$ are positions in $`Q`$ for large $`n`$. If $`d\in C`$ then $`d\in D`$ by the difference from zero. If $`d-3\in C`$, use the two disjoint path segments $`[0,d-3]`$ and $`[y,y+1]`$. Each has an even and an odd end. Join the two even ends through the even hub, and the two odd ends through the odd hub. This is a simple cycle of length

```math
                        (d-3)+1+4=d+2.
```

Thus either input position forces $`d\in D`$. These pairs are disjoint as $`d`$ varies, and all but $`o(n)`$ of the displayed output positions are in $`B_0`$. This gives the final contradiction.

We obtain an exponential saving for every span, with a fixed positive exponent. Summing geometrically over $`n\le N-4`$ proves the upper bounds. For the lower bound, take just the initial position zero at the even hub and any subset of the odd positions at the other hub. The odd cycle lengths recover that subset after subtracting four. This proves the theorem.
