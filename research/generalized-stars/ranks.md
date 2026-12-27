# Clique counts under higher degree constraints

How much can one say when the Steiner system in [Kirsch and Radcliffe, Problem 1(a)](https://arxiv.org/pdf/2207.02336v2#page=19) does not exist? In the range below the [rounded bound](rounded.md) applies to cliques of higher-uniformity hosts. We get an exact maximum for all orders at vertex degree, a [finite formula at pair degree for large orders](pairs.md), and a [large-order equality test](asymptotic.md) at every degree level. These results concern a support restriction used in the [generalized-star constructions](blocks.md). They do not give an unrestricted Turán bound.

Let $`H`$ be a simple $`s`$-uniform hypergraph on $`n`$ vertices. Its maximum $`i`$-degree is the largest number of host edges containing one $`i`$-set. An $`r`$-clique is a set of $`r`$ vertices all of whose $`s`$-subsets are edges. Suppose
```math
 1\le i\lt s\le r,\qquad i+2\le r\le k=i+t,\qquad
 m=r-i,\quad u=s-i,\quad \Delta_i(H)\le D.
```
For $`u=1`$ use $`D=t`$. For $`u\ge2`$ take
```math
 \binom tu\le D,\qquad
 D+\binom{\max(0,2m-t-1)}u\lt2\binom mu.
```
The binomial cap $`D=\binom tu`$ is the case asked for in Problem 1(a). Here $`k,r`$ denote their block and clique sizes, respectively.

**Transfer.** The maximum number of $`r`$-cliques is exactly the maximum size of an $`r`$-uniform family with support cap $`t`$ on $`i`$-sets. In particular, with $`n-i+1=a(t+1)+b`$ and $`0\le b\le t`$, the number of cliques is at most
```math
 \frac{\binom n{i-1}}{\binom r{i-1}}
 \left(a\binom{t+1}{r-i+1}+\binom b{r-i+1}\right).
```
The [all-remainder characterization](residues.md) describes exactly when a given host attains this bound. Even if it cannot be attained, the admissible hosts maximizing the count are precisely those containing the $`s`$-shadow of an optimal support-capped family.

For one direction take the $`s`$-shadow of any family with this cap. At each $`i`$-set, at most $`t`$ further points can occur, so the $`i`$-degree is at most $`\binom tu`$. Every member becomes a clique.

For the other direction, fix an $`i`$-set $`I`$. Removing it from all cliques containing it leaves an $`m`$-uniform family whose $`u`$-shadow has at most $`D`$ members. For $`u=1`$ this already bounds the support. Otherwise suppose the union contains at least $`t+1`$ points. We claim the shadow has size at least
```math
 2\binom mu-\binom{\max(0,2m-t-1)}u,
```
a contradiction.

To prove the claim, order the $`q`$ members arbitrarily and let $`z_j`$ be the number of old points of the $`j`$-th member. It repeats at most $`\binom{z_j}u`$ previously counted subsets. Here $`q\ge2`$, each $`z_j\le m`$, and
```math
 \sum z_j\le(q-2)m+\max(0,2m-t-1).
```
The sum of the binomial losses is largest when concentrated into parts of size $`m`$ and at most one smaller part, by the nondecreasing Pascal increments. This gives the claim. The [Lean proof](StarHostRank.lean) adapts the covering count in [Chakraborti and Loh, Proposition 1.1 and Section 2](https://arxiv.org/pdf/1909.04873v2#page=7) directly to the shadow of the specified sets.

The [finite transfer](StarShadowTransfer.lean) formalizes both directions at every cardinality threshold. In particular, `clique_linkMaximum_isGreatest` identifies the maximum and `clique_linkMaximum_iff` characterizes all optimal hosts on `Fin n`. When the shadow of an optimum is contained in an admissible host, that optimum is the entire family of its cliques of the specified size.

## Sharpness for forcing support

If $`n\ge k+1`$ and $`u\ge2`$, the strict inequality above is **necessary** to force the cap on all clique families under the stated degree hypothesis. Suppose it fails. On $`k+1`$ vertices take two sets of sizes
$`i+m`$ and $`i+\max(m,t+1-m)`$, covering the vertices. Take all $`s`$-subsets of either. The intersection has size $`i+\max(0,2m-t-1)`$. An $`i`$-set there belongs to cliques using all $`t+1`$ other vertices. The degree there is largest. When $`2m\ge t+1`$ it is exactly the shadow threshold in the claim. Otherwise it is at most $`\binom tu`$ because sets of sizes $`m`$ and $`t+1-m`$ can be placed on $`t`$ points meeting in one point, hence with disjoint $`u`$-shadows. See [`hostRankRoom_iff`](StarHostRankSharp.lean). At vertex degree the [threshold for the maximum count](sharp.md) is strictly higher when (1) of that note holds. For instance, with $`s=3,r=11,k=12`$, the support implication fails at 62 while the rounded maximum holds for every order through 63.

Writing $`c=k-r`$ and $`D=\binom tu+e`$ for $`u\ge2`$, a [sufficient condition](StarHostRankWidth.lean) is
```math
 t\gt1+(c^2+2c+e)(u-1).
```
For clarity, put $`z=t-1-2c`$. Under this condition $`z\ge0`$. To compare $`2\binom mu`$ with $`\binom tu+\binom zu`$, one lower increment $`\binom z{u-1}`$ is left after pairing the other $`c`$ lower increments with the $`c`$ upper increments. Each pair loses at most $`c\binom{t-2}{u-2}`$ by Pascal's identity. The unpaired term is at least $`\binom{t-1}{u-1}-2c\binom{t-2}{u-2}`$. The displayed condition gives strict surplus even after allowing $`e`$.
For $`u=2`$ the criterion is exactly $`t\gt(c+1)^2+e`$. Indeed when $`2m\gt t`$ the difference is $`t-(c+1)^2-e`$. When $`2m\le t`$, two disjoint $`m`$-sets show the strict inequality cannot hold.

## Exact maxima

* At **vertex degree** take a partition into $`a`$ sets of size $`t+1`$ and a remainder of size $`b`$. All $`s`$-subsets within parts attain $`a\binom{t+1}r+\binom br`$ for every $`n`$. See [the construction](StarVertexBlocks.lean) and [`vertex_cliques_isGreatest`](StarVertexCliques.lean). At $`s=2`$ this recovers the [Gan–Loh–Sudakov theorem](rounded.md#a-singleton-support-bound). At $`s=3,r=8`$ we may take $`t=8`$ and any $`28\le D\le31`$. The maximum is $`9\lfloor n/9\rfloor+\binom{n\bmod 9}8`$, in particular ten at $`n=17`$. The support implication fails at 32. At $`s=3,r=4,k=5`$ support can fail even at the binomial cap six. The [four-clique count](four.md) is still exact for every order at both six and seven.
* At **pair degree ten**, take $`n=48,k=7,r=6,s=4`$. Here $`m=4,u=2`$ and $`10+\binom22=11\lt12`$. The bound gives $`48(7\binom65+\binom55)/6=344`$. The [punctured design classification](StarRankPuncture.lean) gives equality precisely for the four-sets obtained by deleting one vertex from a Steiner system $`S(2,7,49)`$ and taking the four-shadow. They are exactly the [1800-edge optimizers](rounded.md#the-count-on-48-points-and-its-scope) for the pair support cap five. The [48-point theorem](StarFortyEightRank.lean) proves both equivalences and existence, using the nonzero elements of `Fin 49` as the ground set.


Run `python3 blocks_check.py` for a separate enumeration of the 48-point example and the [23- and 64-point designs](residues.md#examples-with-pair-supports). For each candidate clique the checker fixes its first two vertices and looks for the remaining vertices among those extending the pair in host edges. It compares the resulting family with the full set of predicted cliques.
