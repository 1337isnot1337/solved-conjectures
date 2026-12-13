# Transversals with small conditional probabilities on pairs

[Overview](README.md) · [One reduction step](STEP.md) · [Weighted certificates](WITNESSES.md)

This note gives a matching result for constraints supported on a linear system of sets. It is the part of the argument that deals with high concentrations on three or more assignments.

## Statement

Fix an integer $`r\ge3`$, $`K\ge1`$ and $`0\lt\sigma\lt1/4`$. Each of finitely many positions has a list of $`n`$ different colors. No color belongs to more than $`(1-\sigma)n`$ lists. A **block** is a set of between two and $`r`$ positions. Any two blocks intersect in at most one position. On each block $`e`$ some tuples of choices are forbidden. For a partial tuple $`T`$ there write $`p_e(T)`$ for the probability of a forbidden tuple when the unspecified positions of the block make independent uniform choices on their lists. This includes the indicator at a full tuple. For a single assignment $`a=(v,x)`$ use the notation $`p_e(a)`$.

**Theorem.** There are $`\gamma>0`$ and $`n_0`$ such that the following conditions suffice for an injective choice avoiding every forbidden tuple, whenever $`n\ge n_0`$.

* On the ordinary blocks, of sizes at least three, every assignment satisfies $`\sum_{e\ni v}p_e(a)\le K`$. On every such block, $`p_e(T)\le\gamma`$ for each pair of assignments on different positions.
* Other blocks, called exceptional, may have any of the allowed sizes. On these the sum through any assignment is at most $`\gamma`$.

No bound on the number of positions in terms of $`n`$ is required. For a forbidden tuple it is harmless if two positions choose the same color. We may omit these tuples or keep them until the final matching argument.

## Induction on how many assignments can be prescribed

For $`2\le j\le r-1`$ consider the version with the following stronger ordinary hypothesis. On an ordinary block $`p_e(T)\le\gamma`$ for every $`2\le |T|\le j`$, including full tuples if applicable. We prove these versions in decreasing order of $`j`$, with all constants allowed to depend on the fixed parameters. In particular a block of size at most $`j`$ in this hypothesis is void.

Here is a common preliminary reduction. Fix any sufficiently large target list size $`D`$, independent of the initial size. By taking $`\gamma`$ sufficiently small and $`n_0`$ sufficiently large, we can restrict to lists of size exactly $`D`$ with

* right degrees (numbers of lists containing one color) at most $`(1-\sigma/2)D`$,
* ordinary sums at most $`2K`$ and the prescribed ordinary bounds at most $`D^{-1/8}`$,
* exceptional sums at most $`D^{-1/8}`$.

To see this, decrease the common list size from $`d`$ to $`d'=\max(D,\lfloor d/2\rfloor)`$ at each step. In the last step if $`d`$ is too close to $`D`$ for the sampling probability below to be at most one, trim directly to $`D`$. Otherwise retain assignments independently with probability $`(d'+2d^{2/3})/d`$. Check each left and right degree, each sum through a prescribed assignment separately by block size and type, and the completion counts for the prescribed ordinary tuples. In completion counts we ignore the survival of the prescribed assignments.

For a count with $`h\ge1`$ other choices the mean is the old count multiplied by the sampling probability to the power $`h`$. As long as the normalized bounds are at most $`3K`$, the sum of single-variable change bounds is $`O_{r,K}(d^h)`$, and each is at most $`d^{h-1}`$. For a sum through one assignment this uses linearity, since a second position determines the block. The bounded differences inequality gives error at most $`d^{h-1/3}`$ with failure probability at most $`2\exp(-c d^{1/3})`$. The same bound holds for graph degrees with $`h=1`$. Full-tuple constraints required to have probability below one are empty. There are only polynomially many dependencies in $`d`$ per test, since the number of forbidden tuples through one assignment is $`O_{r,K}(d^{r-1})`$ and zero counts require no tests. The symmetric local lemma applies. Trim to $`d'`$. Every normalized upper bound has increased by at most $`O_{r,K}(d^{-1/3})`$, also in a direct trim. The errors sum to $`O_{r,K}(D^{-1/3})`$. This proves the reduction and justifies the provisional bounds. This use of repeated restriction follows the idea of [Dai and Gan, Lemma 3.1](https://arxiv.org/pdf/2610.28468v1#page=6).

## Exceptional blocks

After this preliminary reduction we may strengthen the exceptional prohibitions as follows. We use individual forbidden partial assignments, also called conflicts. We can ensure that through any given nonempty assignment tuple $`A`$, the sum over exceptional conflicts **strictly extending** $`A`$ of

```math
D^{-|C\setminus A|}\qquad(C\text{ the conflict})
```

is at most $`D^{-b}`$, where $`b=1/(100r)`$. The conflicts still have size at least two and distinct positions. Indeed, in descending order of $`i=r-1,\ldots,2`$, whenever this bound fails for an $`i`$-tuple, replace all its strict extensions by that tuple. At a fixed size a replacement can only decrease the other sums for sets of at least that size. Through one assignment the loss factor at this size is at most $`1+2^rD^b`$ by charging the inserted tuples to their extensions before the size was treated. The product of these factors times $`D^{-1/8}`$ is below $`D^{-b}`$ for sufficiently large $`D`$. A tuple introduced this way lies in the original block. Repetitions can be dropped.

## End of the induction

For $`j=r-1`$ use [Delcourt and Postle, Theorem 1.16, arXiv:2204.08981v4](https://arxiv.org/pdf/2204.08981v4#page=7). Use the bipartite graph of possible assignments and just the conflicts that are matchings. Its codegrees are at most one. Take graph rank two, conflict rank $`r`$, degree parameter $`D_0=\lceil(1-\sigma/3)D\rceil`$ and $`\beta=b/2`$. The left minimum $`D`$ and right maximum meet their requirements for large $`D`$. The size-$`i`$ conflict degree through any assignment is at most $`(2K+1)D^{i-1}`$, hence at most $`\alpha D_0^{i-1}\log D_0`$ for the fixed $`\alpha>0`$ of that theorem. Through $`2\le h\lt i`$ assignments the bound is $`2D^{i-h-b}\le D_0^{i-h-\beta}`$ by the prescribed estimates and the exceptional reduction. The common two-degree of the conflict system and the mixed two-codegree with the graph are at most the size-two degree $`D^{1-b}`$, since all size-two conflicts are exceptional. This proves the required choice in the last version.

For the step from $`j=k`$ to $`j=k-1`$, $`3\le k\le r-1`$, take the target $`D`$ in the preliminary reduction to be the function of $`s`$ in the [step lemma](STEP.md). Use that lemma with slack $`\sigma/2`$ and bound $`2K`$. It gives lists of size tending to infinity with $`s`$, still with fixed positive slack, an ordinary first bound depending only on $`r,K`$, fixed-tuple bounds tending to zero up to size $`k`$, and no exceptional conflicts remaining. Take $`s`$ sufficiently large for the already proved version with $`j=k`$. A choice from the resulting lists works on the original lists. This proves the theorem. $`\square`$
