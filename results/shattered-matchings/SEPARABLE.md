# Two counting questions from the same paper

This note is independent of the [main proof](PROOF.md). It settles the gap in Theorem 6 of Frankl and Pach, which they ask to close at the start of [their last section](https://arxiv.org/pdf/2005.04880v1#page=10), and it records that their Problem 17 follows from an older theorem.

## 1. Separable families

Let $`X`$ have $`n`$ elements and let $`2\le t\le n`$. A family $`\mathcal F\subset2^X`$ is *$`t`$-separable* if there is a set $`T\subset X`$ of $`t`$ elements such that for every ordered pair of different $`x,y\in T`$ some member of $`\mathcal F`$ contains $`x`$ and not $`y`$. Let $`s(n,t)`$ be the least $`s`$ such that every family with at least $`s`$ members is $`t`$-separable.

Frankl and Pach determine $`s(n,2)`$ and $`s(n,3)`$ and the asymptotics for $`t=4,5`$. For $`t\ge6`$ their bounds differ by a constant factor.

**Theorem 11.** For all $`2\le t\le n`$

```math
s(n,t)=1+\prod_{i=0}^{t-2}\left(\left\lfloor\frac{n+i}{t-1}\right\rfloor+1\right).
```

*Proof.* The lower bound is Corollary 11 of Frankl and Pach. Split $`X`$ into $`t-1`$ parts that are as equal as possible, order each part, and take all sets that meet every part in an initial segment. Of any $`t`$ elements, two lie in the same part, and no set contains the later one without the earlier one.

For the upper bound let $`\mathcal F`$ be a family that is not $`t`$-separable. Write $`x\preceq y`$ if every member of $`\mathcal F`$ that contains $`x`$ also contains $`y`$. This relation is reflexive and transitive. A set $`T`$ satisfies the condition above exactly if no two of its elements are comparable. So $`X`$ has no $`t`$ pairwise incomparable elements.

Identify elements $`x,y`$ with $`x\preceq y\preceq x`$. This gives a partially ordered set without $`t`$ pairwise incomparable elements. By Dilworth's theorem it is a union of $`t-1`$ disjoint chains, some of which may be empty. So $`X`$ is a disjoint union of sets $`X_1,\dots,X_{t-1}`$ such that any two elements of the same $`X_i`$ are comparable. Order each $`X_i`$ such that $`y\preceq x`$ whenever $`x`$ comes before $`y`$. Then each member of $`\mathcal F`$ meets $`X_i`$ in an initial segment. There are $`|X_i|+1`$ initial segments, and a set is determined by its intersections with the $`X_i`$. Hence $`|\mathcal F|\le\prod_i(|X_i|+1)`$.

If two parts differ in size by at least 2, moving one element from the larger to the smaller part increases the product. So the product is largest when the sizes are as equal as possible, and these sizes are $`\lfloor(n+i)/(t-1)\rfloor`$ for $`0\le i\le t-2`$. ∎

## 2. Disjointly representable sets

Problem 17 asks for the least $`r=r(n,t)`$ such that every family of at least $`r`$ subsets of $`X`$ has members $`F_1,\dots,F_t`$ and elements $`x_1,\dots,x_t`$ with $`x_i\in F_j`$ exactly if $`i=j`$. Frankl and Pach find $`r(n,2)`$ and $`r(n,3)`$. The answer for all $`t`$ was already known. It is a case of a theorem of Füredi and Quinn from 1983, which says that forbidding all traces of one fixed size on $`t`$ elements allows as many sets as forbidding a shattered $`t`$-set. We include a short proof for this case.

**Proposition 12 (Füredi and Quinn).** For all $`2\le t\le n`$

```math
r(n,t)=1+\sum_{i=0}^{t-1}\binom ni .
```

*Proof.* A family with this many members shatters some $`t`$-element set by the Sauer–Shelah theorem. The members whose traces on it are the singletons have the required property.

For the lower bound, write subsets of $`X=\{1,\dots,n\}`$ as words of length $`n`$ over $`\{0,1\}`$, and fix a word $`w`$ of length $`t`$ with exactly one letter 1. Let $`\mathcal F`$ be the family of all words that do not contain $`w`$ as a subsequence. If $`x_1\lt\dots\lt x_t`$ were representable, then the member that contains only the element at the position of the letter 1 of $`w`$ would contain $`w`$ as a subsequence. So $`\mathcal F`$ has no $`t`$ disjointly representable members.

The number of words of length $`n`$ that contain a given word $`w`$ of length $`t`$ as a subsequence does not depend on $`w`$. Indeed, read the first occurrence greedily. Each position either matches the next letter of $`w`$ or is the other letter, so such words correspond to sequences of $`n`$ binary choices with at least $`t`$ matches. Hence there are $`\sum_{i\ge t}\binom ni`$ of them, and $`|\mathcal F|=\sum_{i\lt t}\binom ni`$. ∎

## References

- P. Frankl and J. Pach, *Shattered matchings in intersecting hypergraphs*, Moscow J. Comb. Number Theory 10(1) (2021), 49–59, [arXiv:2005.04880](https://arxiv.org/pdf/2005.04880v1).
- Z. Füredi and F. Quinn, *Traces of finite sets*, Ars Combin. 18 (1983), 195–200.
