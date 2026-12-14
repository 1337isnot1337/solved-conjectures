# Two consecutive splits

We improve the [large-product bound](large.md) when the only branching levels are a and $`a+1`$. Write $`A=d_a`$, $`B=d_{a+1}`$, so here B denotes the **second** degree even if the first is larger. Take $`D=AB\lt n`$, $`c=r-a-1`$, $`s=\min\{a+2,c+1\}`$. Write

```math
 G=\max\{n^{r-s}D^s,\ n^{a+1} B^c,\ n^c D^a A\}.
```

**Theorem.** For the [maximum size M of an obstructing relation](reduction.md),
```math
 G\ll_r M\le\max\{G,n^{r-2} B^2\}.
```

Hence the star Turán number has order G whenever $`G\ge n^{r-2} B^2`$, regardless of the size of $`n^{r-2} A^2`$. For instance, with a fixed first splitting level a, a fixed second degree B and $`c\ge a+1`$, the order is $`n^c D^a A`$ when $`n^{(a-1)/(a+1)}B^{(2-a)/(a+1)}\le A`$ and D is below n. Indeed the third term dominates $`n^{r-2} B^2`$, the second term is at most this latter bound, and the first is at most B times the third.

## Proof

The lower bounds are the same as in the [general theorem](large.md). Suppose R exceeds both displayed upper terms. For a set U of coordinates let safety mean
$`\Delta_R(y\mid V\setminus U)>D`$ for every y in U. Use the same set selection fact as in that proof. Every s-set contains a nonempty safe subset, since otherwise one can specify all s of its coordinates successively with at most D options apiece after specifying its complement. Therefore a safe set of size c or $`c+1`$ exists.

If a safe set U of size $`c+1`$ exists, we can put its complement first. For the last c places take a subset of U of size c safe with the threshold B in place of D. Indeed the B-safe subsets of U are closed under unions. Every subset of size $`\min\{c,2\}`$ contains a nonempty one by the bounds $`n^{a+1} B^c`$ and $`n^{r-2} B^2`$, so the set selection fact applies. Both tests from the first split are ruled out by the safety of U and those from the second by this last choice.

Thus suppose there is no safe set of size $`c+1`$. Applying the selection fact to this exact size shows that some $`\min\{a+1,c+1\}`$ coordinates contain no nonempty safe subset. Therefore $`c\ge a+1`$, since otherwise this number would be s. Specify the complement of such an $`(a+1)`$-set, then its coordinates successively at cost D each. The last x must satisfy
```math
 \Delta_R(x\mid V\setminus\{x\})> A
```
by the third term in G.

For any safe c-set U all elements y of its complement Z must satisfy $`\Delta_R(y\mid V\setminus\{y\})\le A`$. Otherwise put the other a elements of Z first, then y, then U to give a working order. In particular $`x\in U`$. Also Z contains a nonempty safe subset, since specifying its $`a+1`$ elements successively as above would permit the final bound A. Take a minimal nonempty safe $`L\subseteq Z`$, with $`l=|L|\ge2`$. As $`l\le a+1\le c`$, if $`l=c`$ we already have a safe c-set missing x, a contradiction.

To obtain the contradiction when $`l\lt c`$, work on $`V\setminus(L\cup\{x\})`$, using the family of K such that $`L\cup K`$ is safe in V. We need a K of size between $`c-l`$ and $`c+1-l`$. The selection fact requires a nonempty member in every set of size
```math
 t=\min\{a+1,c+1-l\}.
```
If some t-set has none, specify all coordinates outside this set and L freely, including x. Specify the t coordinates successively at cost D each. Specify one coordinate of L freely. Its remaining $`l-1`$ coordinates can be specified successively at cost D each by minimality, with final cost at most A since they belong to Z. But $`t+l-2\ge a`$ by $`c\ge a+1`$, so the count is at most $`n^c D^a A`$. This proves the claim. The resulting safe union has size $`c+1`$ or is a safe c-set missing x. Both possibilities have been excluded.
