# Equality for every remainder

Use the notation of the [rounded bound](rounded.md#the-rounded-bound). A family $`E`$ of $`r`$-sets has **support cap** $`t`$ on $`i`$-sets if the members containing any $`i`$-set $`I`$ use at most $`t`$ points outside $`I`$. Take
```math
 1\le i\le n,\quad i+2\le r\le k=i+t,\quad
 p=r-i+1,\quad d=t+1,\quad n-i+1=ad+b,\quad 0\le b\lt d.
```

**Theorem.** The families with this cap attaining
```math
 |E|\binom r{i-1}=\binom n{i-1}\left(a\binom dp+\binom bp\right)
```
are exactly the following. Take blocks of size $`k`$ packing $`i`$-sets, with exactly $`a`$ blocks through every $`(i-1)`$-set. The uncovered $`i`$-sets form the **leave**. Each $`(i-1)`$-set has $`b`$ extensions in the leave.

* For $`b\lt p`$, take all $`r`$-subsets of the full blocks.
* For $`b\ge p`$, require that the leave consists of the $`i`$-subsets of the blocks of a Steiner system $`S(i-1,i+b-1,n)`$. Include the $`r`$-subsets of these short blocks as well as all those from the full blocks.

When $`i=1`$ a Steiner system of strength zero here just means one short block. When $`b\lt p`$, record the members of the leave as individual blocks of size $`i`$. This convention makes the blocks cover every $`i`$-set once, without adding any $`r`$-sets. The parameters of [`RoundedBlocks`](StarResidue.lean) are the ground set, the blocks, $`i-1,t,r`$. The equivalence [`rounded_iff`](StarRoundedEquality.lean) includes both directions.

## Proof

At any $`(i-1)`$-set $`P`$, the [singleton bound](rounded.md#a-singleton-support-bound) must be tight in the link. The graph joining pairs in its $`p`$-sets has maximum degree $`d-1`$, and every edge lies in a $`p`$-clique. By [Zhao and Peng, Lemma 2.10](https://arxiv.org/pdf/2608.25746v1#page=10), equality forces $`a`$ disjoint cliques of order $`d`$, together with a clique of order $`b`$ if $`b\ge p`$, and isolated remaining vertices otherwise. All $`p`$-cliques must be in the link by the count.

The [Lean proof](StarRigid.lean) establishes this directly for the set family. In the [Chao–Dong count](rounded.md#a-singleton-support-bound), removing a closed neighborhood of size $`c`$ loses at least $`R(N)-R(N-c)\ge\binom cp`$ edges. The sum inequality forces equality for every vertex. If $`b\lt c\lt d`$, the two parts $`c,d+b-c`$ give strictly fewer $`p`$-sets than $`d,b`$, by comparing the last Pascal increments. If $`0\lt c\lt b`$ and $`b\ge p`$, splitting $`b`$ loses a mixed $`p`$-set. When $`b\lt p`$, any neighborhood smaller than $`p`$ is a singleton.

Thus for each $`i`$-set $`I`$, its union $`B(I)`$ with all incident edges has the stated full or short size, or equals $`I`$ when the remainder is too small. Every $`r`$-subset of $`B(I)`$ through $`I`$ lies in the family. Apply the [one-exchange argument](rounded.md#deletion-and-reconstruction), following [Kirsch and Radcliffe, Lemma 44](https://arxiv.org/pdf/2207.02336v2#page=15). Each $`i`$-subset of $`B(I)`$ gives the same block. The resulting blocks through $`P`$, with $`P`$ removed, therefore partition its complement.

The [partition count](StarSingle.lean) forces exactly $`a`$ parts of size $`d`$. When $`b\lt p`$ only these parts contribute edges. When $`b\ge p`$ the other parts have size $`b`$ and contribute strictly fewer edges per point, since $`\binom{b-1}{p-1}\lt\binom{d-1}{p-1}`$. One must therefore use all $`a`$ full parts and exactly one short part. Conversely the given blocks have the required support cap, and counting $`p`$-sets in these partitions proves equality.

## Hosts and extra edges

Let $`i\lt s\le r`$. In the [degree ranges forcing the support cap](ranks.md), an admissible $`s`$-uniform host gives equality in the clique count exactly when it contains the $`s`$-shadow of such blocks. The forward direction follows by extending each $`s`$-set in a block to an $`r`$-set there. Blocks of size $`i`$ give no $`s`$-sets. The reverse direction counts all the resulting cliques and uses the upper bound.

For the exact cap $`D=\binom t{s-i}`$ we can specify all admissible additions.

* If $`b\ge p`$, no further edges are possible. Every $`i`$-subset of an extra edge would be in the leave since full blocks saturate the cap. Fix $`i-1`$ points of the edge. Every remaining point would then lie in the unique short block through these points, a contradiction.
* If $`b\lt p`$, one may add any collection of $`s`$-sets whose $`i`$-subsets all lie in the leave. Necessity follows by saturation. For sufficiency, fix a leave member $`I`$ and one of its $`(i-1)`$-subsets. Only $`b-1`$ further points are available to extend $`I`$ within such an edge. Its degree is at most $`\binom{b-1}{s-i}`$, within the cap. Extra edges therefore require $`s-i+1\le b\lt p`$.

See [`RoundedBlocks.host_iff` and `extra_range`](StarRoundedHost.lean) and [`rounded_cliques_iff`](StarRoundedCliques.lean). For a larger allowed cap, containment of the shadow and the degree constraint suffice. The restriction on the location of extra edges uses the exact cap. At vertex degree the same containment criterion characterizes equality throughout the [larger interval of caps near the block size](sharp.md), since an optimal host there still has the smaller support bound. For a case outside that range where a maximizing family can violate the support bound, see [four-cliques in triples at vertex degree seven](four.md#equality-at-cap-seven).

## Examples with pair supports

Take $`i=2,r=4,s=3`$. Each construction gives both the maximum number of four-sets under the pair support cap and the maximum number of four-cliques in triples of the indicated maximum pair degree. The [four maximum statements](StarRoundedExamples.lean) include both existence and optimality.

* On **23 points** take $`t=3`$. Here $`22=5\cdot4+2`$. The translates of $`\{0,1,3,8,14\}`$ modulo 23 cover each pair once except the cycle of differences $`\pm4`$. Indeed the twenty ordered differences are distinct and omit exactly these two nonzero elements. The leave is triangle-free. Each vertex lies in five full blocks, giving $`23\binom54=115`$ four-sets. The existence of five-mark modular Golomb rulers at this order is known, see [Buratti and Stinson, Theorem 2.3](https://arxiv.org/pdf/2007.01908#page=6). See the [cyclic certificate](StarTwentyThree.lean).
* On **64 points** take $`t=4`$. Here $`63=12\cdot5+3`$. In $`(\mathbb Z/8)^2`$ the subgroup killed by two has order four. Use its sixteen cosets as short blocks. Take all translates of the following two starters as full blocks.
```math
 \begin{aligned}
 &\{(0,0),(1,0),(2,1),(1,2),(6,2),(4,5)\},
 \\ &\{(0,0),(2,0),(0,1),(2,3),(1,5),(5,7)\}.
 \end{aligned}
```
  Their sixty ordered differences cover the complement of the subgroup exactly once. Thus the 128 full blocks cover precisely the pairs in different cosets, once each. Each point lies in twelve full blocks. The maximum is $`128\binom64+16=1936`$. The [certificate](StarSixtyFour.lean) formalizes the relative difference construction of [Buratti and Nakić, Definition 1.5 and Theorem 1.6](https://arxiv.org/pdf/1808.06657v2#page=5). We make no priority claim for the designs.

The second example extends by a written construction to $`n=4\cdot16^e`$ for all $`e\ge1`$. Use groups of four indexed by affine space of dimension $`e`$ over the field of order sixteen. On each line place the 128 full blocks of the example, matching the groups bijectively to its cosets. Two distinct groups are together on exactly one line. Take each group itself as a short block. Each point lies in $`(n-4)/5`$ full blocks, so the maximum is $`n(2n-7)/4`$.
