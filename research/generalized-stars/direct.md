# Finite bounds for generalized stars in uniform hypergraphs

[Question 6.4 of Bucić, Draganić, Sudakov and Tran](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28) asks for the order of the extremal number for arbitrary branching degrees in fixed uniformity. The [conditional support reduction](reduction.md) of [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920) compares this number to the maximum size of an obstructing relation. The [Lean theorem](StarTransfer.lean) below verifies both directions for all positive branching degrees with at least one genuine split. It uses a deterministic construction for the upper bound.

We also give a lower bound using the full size of a subtree below a prefix, and combine the reduction with the [successive suffix estimates](suffix-entropy.md). Those estimates give a constant-factor answer in a specified range. Optimizing over relations in general remains open here.

## Two-sided reduction

Let $`n\ge r`$, with positive $`d_1,\ldots,d_{r-1}`$ and at least one $`d_i>1`$. Call such an $`i`$ a split. Use the [rooted star convention](README.md) and write
```math
 D_{ij}=\prod_{k=i}^{j-1}d_k,\qquad
 C=2r!(r^2+1),\qquad U=r^r\cdot 2(r^2 C)^{r!},\qquad V=(2r)^r(4r!)^{r!}.
```
Let $`M`$ be the largest size of a relation on $`r`$ coordinates over $`n`$ symbols with the following property. For every ordering $`y_1,\ldots,y_r`$ there is a split $`i`$ and $`i\lt j\le r`$ such that fixing the first $`i`$ coordinates leaves at most $`D_{ij}`$ possible values at $`y_j`$, for every prefix.

Then [`Stars.finite_reduction`](StarTransfer.lean) gives
```math
 M/V\ \le\ E_r(n,d)\ \le\ U M .
```
[`Stars.maxima_reduction`](StarMaxima.lean) states the two inequalities for the attained maxima. Its definition of conditional support ranges over every assignment to the prefix. Unrealized assignments contribute zero. Taking the $`n`$ constant rows gives $`M\ge n`$, so $`E_r(n,d)>0`$ under the stated assumptions.

Both inequalities are proved for individual inputs by producing witnesses in the opposite class. In [`Branch`](StarDefs.lean) a dummy parent has one child, the root. The prefix is the set of labels on the path so far. Each new child avoids that set, and the sets of vertices in the child subtrees, including their roots, are pairwise disjoint. A completed path must be an edge. Any additional edges are allowed.

### From hypergraphs to relations

Start with a nonempty star-free family. [Choose an enumeration of each edge](StarRows.lean) and colour each vertex independently and uniformly by one of the $`r`$ coordinates. Retain a row if every vertex has its assigned coordinate as colour. Some colouring keeps at least $`1/r^r`$ of the rows. Write $`R`$ for this partite relation.

Fix an order. A row works if for each split $`i`$ and later position $`j`$, at most a fraction $`1/(C D_{ij})`$ of its prefix fiber in $`R`$ has the same value at position $`j`$. We first show that fewer than $`|R|/(2r!)`$ rows work in this order. This uses the working-order idea from the [earlier reduction](reduction.md#upper-bound), which builds on the [unavoidable-pattern argument](https://github.com/1337isnot1337/solved-conjectures/blob/80a62cecf1eb93480ab620aeabe184eb179686bb/research/unavoidable-hypergraphs/embedding.md).

At a prefix of length $`i`$, let $`F`$ be its fiber in $`R`$. We construct a continuation from a subset $`X`$ of working rows in $`F`$ whenever
```math
 C|X|>(r-i)r|F|.
```
Every new vertex will occur in the corresponding position of a row in $`X`$. The inequality holds at the empty prefix if at least $`|R|/(2r!)`$ rows work. At a full prefix the row already gives the required edge.

[Build the child subtrees one at a time](StarEmbed.lean). Before a child is built, forbid vertices used below the earlier children of this same parent. If there is any such vertex then $`i`$ is a split. At position $`j`$ there are at most $`D_{ij}`$ forbidden vertices, since even the full continuation has just that many nodes on level $`j`$. Vertex classes are disjoint. Each forbidden value occurring in $`X`$ costs at most $`|F|/(C D_{ij})`$ rows, by applying the working condition to a row using that value.
Thus [avoiding all earlier subtrees](StarPack.lean) costs at most $`r|F|/C`$ rows. The remaining density is strictly above $`(r-i-1)r/C`$. [Averaging](StarCounts.lean) over the fibers of the next coordinate finds one with this same strict bound. Use its value for the child and continue recursively. The resulting subtrees are disjoint and every path is an edge, contradicting star avoidance.

Consequently more than half of $`R`$ works in no order. [Treat the orders successively](StarThin.lean), starting on these rows. For each order choose a common failing pair $`i,j`$ on at least a $`1/r^2`$ fraction. In any prefix fiber of the original relation, fewer than $`CD_{ij}`$ values can each occur more than $`|F|/(CD_{ij})`$ times. Divide these values into $`C`$ groups of size at most $`D_{ij}`$ separately for each prefix. Retain the group number keeping most rows across all prefixes. This costs at most a further factor $`C`$. Earlier support constraints persist. The resulting relation witnesses the upper bound.

### From relations to hypergraphs

Take a test $`i,j`$ for each permutation of an obstructing relation. [Partition each alphabet](StarTrimming.lean) into at most $`2r`$ blocks of size at most $`\lfloor n/r\rfloor`$ and retain a largest common vector of block indices. For each test and each prefix, divide its at most $`D_{ij}`$ values into at most $`4r!`$ groups, each of size at most
```math
 \max\{1,\lfloor D_{ij}/(2r!)\rfloor\}.
```
Again retain a largest common vector of group indices over all orders. These two choices account for $`V`$. [Use separate vertex classes](StarHost.lean) for the coordinates, so each retained row gives a distinct edge.

Suppose a copy exists. Its [root-to-leaf paths](StarRoutes.lean) may realize different permutations of the classes. [Counting paths](StarPathCount.lean) gives an order realized by at least a $`1/r!`$ fraction. Fix its test $`i,j`$, and any prefix through level $`i`$ that occurs in this order.

Every edge continuing this prefix uses the class designated for position $`j`$ somewhere beyond the prefix. A support of size one would force a common vertex below two distinct children, which is impossible. Otherwise the support has size at most $`D_{ij}/(2r!)`$. Each of those vertices can serve at level $`j`$ on at most $`D_{jr}`$ paths, since it labels just one node. Hence the [fixed-order bound](StarOrder.lean) allows at most a fraction $`1/(2r!)`$ of the $`D_{ir}`$ continuations to use the chosen order. Summing over prefixes contradicts the choice of order. This verifies the path counting argument of [PR 1920](reduction.md#lower-bound), including the small-product case.

## A direct construction using all the descendants

For any $`1\le i\lt r`$ put
```math
 Q_i=D_{ir},\qquad L_i=\sum_{j=i+1}^r D_{ij}.
```
The [exact number of vertices](StarAvoid.lean) strictly below an $`i`$-vertex prefix is $`L_i`$. Internal vertices count as well as leaves. Let $`p,T`$ be positive integers with $`rpT\le n`$ and $`(r-i)T\lt L_i`$. The [packing bound](StarConstruct.lean) gives
```math
 E_r(n,d)\ \ge\ \frac{p^i T^r}{\binom{r}{i}} .
```
Choose a maximal family of words of length $`r`$ over $`p`$ letters such that any $`i`$ coordinates determine the word. Every word agrees with a chosen word on some $`i`$ coordinates. One chosen word covers at most $`\binom ri p^{r-i}`$ words this way, giving the stated code size factor.

In each of $`r`$ classes use vertices labelled by a letter and an independent tag from $`[T]`$. A chosen word gives all $`T^r`$ edges varying its tags. Any $`i`$ vertices in a common edge fix its word. All extensions together therefore use at most $`(r-i)T`$ additional vertices. This excludes the star regardless of the order of classes on its paths. This argument uses the [earlier polynomial construction's](small.md#proof-of-every-lower-bound) determination property. The maximal family here works over any alphabet.

If $`Q_i>1`$, then $`L_i\ge r-i-1+Q_i>r-i`$. Take
```math
 T=\min\left\{\lfloor n/r\rfloor,\left\lfloor\frac{L_i-1}{r-i}\right\rfloor\right\},
 \qquad p=\lfloor n/(rT)\rfloor .
```
These are positive. Since $`n\le2rpT`$ and $`\min(n,L_i)\le 2rT`$, this yields
```math
 n^i\min(n,L_i)^{r-i}\ \le\ (2r)^r\binom{r}{i} E_r(n,d).
```
The construction permits $`i`$ before the first split. It also applies when $`Q_i\ge n`$.

The [polynomial block construction](blocks.md) gives another lower bound using the same restriction on the union of a link. For $`r=4`$, $`n=49`$ and $`d=(2,2,2)`$ the script verifies a family with 1,960 edges, the largest possible size under the additional requirement that each pair has at most five vertices in its link support. Without that requirement a union of four complete hypergraphs gives 3,038 edges.

## A checked range of matching order

Let $`a`$ be the first split and suppose $`Q_a\le n`$. [`Stars.direct_any`](StarUpper.lean) proves the [successive suffix upper estimate](suffix-entropy.md#theorem) for the hypergraph itself with factor $`U`$. It expresses the terms with fractional powers as integer power comparisons.

If $`r-a\le a+1`$ and for every pair of consecutive splits $`i,j`$ in the sorted list we have
```math
 n^{j-i}\le d_i Q_i^{j-i},
```
then [`Stars.direct_bounds`](StarUpper.lean) gives
```math
 \frac{n^a Q_a^{r-a}}{(2r)^r\binom ra}\le E_r(n,d)\le U n^a Q_a^{r-a}.
```
For example, take $`r=7`$, $`d_3=x`$, $`d_4=2`$, other degrees one and $`n=2x^2`$ for integers $`x\ge3`$. Both tests hold with equality. The scale $`n^3(2x)^4=n^7/x^4`$ is strictly below the dense order as $`x`$ grows.

## Verification and scope

From the repository root, after building the pinned dependencies, run

```sh
cd lean
lake env bash ../research/generalized-stars/verify_suffix.sh
```

The [verification script](verify_suffix.sh) checks both directions of the finite reduction, the explicit packing and rounded lower bounds, the general suffix estimate and the matching range. It expands the constants and the two quantifiers over uniform families. It also covers [equality and stability under a support cap](link-equality.md). The earlier [exact maximum](suffix-entropy.md#explicit-factor-and-exact-relation-maximum) concerns relations. The bounds on the extremal number here are up to factors depending on $`r`$. The remaining constructions and computer-assisted ordering arguments in the other notes have their own verification scopes.
