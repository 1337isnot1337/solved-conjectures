# Turán numbers of generalized stars

**Partial answer to [Bucić, Draganić, Sudakov and Tran, Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28).** [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1893) · [Sources and checks](sources.md)

For positive integers $`d_1,\ldots,d_{r-1}`$ take a rooted tree with r levels and $`d_i`$ children at every node on level i, starting with the root at level one. The r-graph $`St_r(d_1,\ldots,d_{r-1})`$ has the nodes as vertices and the root-to-leaf paths as edges. Let
```math
 E_r(n,d)=\mathop{\mathrm{ex}}(n,St_r(d_1,\ldots,d_{r-1}))
```
be the largest number of edges in a simple r-graph on n vertices avoiding this star as a subhypergraph. Question 6.4 asks for the order of this quantity for fixed r with arbitrary degrees depending on n. Constants in what follows may depend on r only. If all degrees are one the forbidden pattern is a single edge and the answer is zero.

## Results

* For **uniformities four and five** we obtain the [constant-factor order](small.md) for every degree list, by maximizing an explicit finite list of products and minima. In four, for $`a,b,c\ge2`$ this simplifies to
```math
 E_4(n,(a,b,c))\asymp
 \min\big\{n^4,\max\{n(abc)^3,n^2(bc)^2,n^3c,n^2a^2b\}\big\}.
```
  See the [complete rule allowing ones](small.md) and [integer evaluator](examples.py). These bounds use a computer-assisted ordering lemma in exact real arithmetic.
* For **uniformity six** the [sharp formula](six.md) for every branching list adds three terms to the four- and five-uniform rule. Each can improve its order by a polynomial factor. The [finite verification](six_order.py) checks the upper bound by counting projections. [Lean](SupportCount.lean) proves the general counting steps. The [integer evaluator](six_examples.py) includes examples where the new terms are needed.
* For **uniformity seven** the [product formula](seven.md) gives the constant-factor order for every degree list. Its proof uses [sums on groups](grouped-sums.md), [shared indices](seven-indices.md) and a computer-assisted projection count.
* In **every uniformity**, with at least two genuine splits, write D for the product of all degrees and B for the larger of the two products obtained by removing the first or last split. For $`D\lt n`$ we give an [explicit maximum of monomials G](large.md) with
```math
 G\ll_r E_r(n,d)\ll_r\max\{G,n^{r-2}B^2\}.
```
  This yields the constant-factor order whenever $`G\ge n^{r-2}B^2`$. For $`D\ge n`$ the order is always $`n^r`$. The proof is combinatorial. For [two consecutive splits](adjacent.md) one can replace B in the error term by the degree at the second split even when it is smaller.
* For **two consecutive splits** with degrees $`A,B>1`$, the [conditional entropy estimate](adjacent-entropy.md) determines the order for all positions when $`AB\lt n\le A^2 B`$. It also improves the upper bound outside that range when at least five positions remain after the first split.
* For **any number of splits**, the [recursive estimate](chains.md) gives the order for separated levels and for a fixed tail preceded by sufficiently many initial levels of degree one. The [successive suffix estimate](suffix-entropy.md) gives a different sufficient condition on the degrees, allowing arbitrary gaps. Each note gives examples improving the earlier upper bounds.
* In **every uniformity**, if the last degree is maximal and there is at least one split, the [greedy interval bound](intervals.md) gives the order
  $`\max_{1\le i\lt r,\ d_i>1}n^i\min\{n,d_i\cdots d_{r-1}\}^{r-i}`$ for $`n\ge r`$. The earlier degrees may occur in any order. [Lean](StarGreedySuffix.lean) verifies the upper and lower bounds with explicit constants.
* The [arbitrary first degree theorem](first.md) allows $`d_1`$ to exceed all the other degrees, provided $`d_i\le d_{r-1}`$ for $`2\le i\lt r`$. For $`n\ge r\ge3`$ with a split and $`P_r\le n`$, where $`P_k=d_1\cdots d_{k-1}`$, take the maximum of the preceding suffix terms and $`n^{r-k}P_k^{k-1}P_{k+1}`$ for $`2\le k\lt r`$. [Lean](StarFirst.lean) gives the order and the exact maximum relation size whenever a marked term beats every suffix.
* The [common-index construction](common-index.md) gives a lower bound with different private alphabet sizes on different coordinates. For each fixed distance between two splitting levels it can exceed the earlier polynomial construction by a polynomial factor.
* In **every uniformity** we obtain an [entropy formula](entropy.md) for the growth exponent, uniformly for all degree lists with a genuine split. It is a maximization over a fixed number of coordinates, independent of n, allowing subpolynomial losses.
* If the last split occurs at level $`t`$, padding by levels of degree one admits the [linear cutoff](trailing.md) $`s=\lceil(94t+86)/37\rceil`$, with smaller cutoffs for some $`t\le78`$. The [earlier bound](stability.md) was $`t(t+2)`$. From rank $`s`$ onward the normalized relation maximum is the minimum over all ranks exceeding $`t`$. For every fixed $`r\ge s`$, retaining the same degrees through $`t`$ gives
```math
 E_r(n,d)\asymp_r n^{r-s} E_s(n,(d_1,\ldots,d_{s-1})).
```

* For **two splitting levels** $`a\lt b`$ at distance $`g=b-a\le a`$, the [explicit order](trailing.md#two-splits) holds for every choice of their degrees when $`r\ge 2b+\lfloor(a-g)/3\rfloor+1`$. A sharper test requires only $`2b+O_g(\sqrt b)`$ levels for each fixed gap. Several cases also give the exact relation maximum.
* The [finite reduction and direct bounds](direct.md) have **Lean proofs**. They cover both directions of the relation reduction for arbitrary branching degrees with at least one split, the successive suffix estimate on hypergraphs and a construction using the exact number of descendants of a prefix. The [finite maxima](StarMaxima.lean) are attained. A [second construction](blocks.md) takes all edges of each polynomial block and can improve the finite constants. The [equality and stability theorem](link-equality.md) describes the optimizers under the link restriction and gives a quantitative application to clique counts. A [sharper bound after deleting a point](rounded.md) gives two 48-vertex maxima and characterizes the optimizers.
* Under the support restriction we characterize [equality for every remainder](residues.md). A [sharp degree condition for forcing the support bound](ranks.md) gives an exact transfer to clique counts, including the maximum of **344 six-cliques** in a four-uniform family on 48 points of maximum pair degree ten. For large orders we give [divisibility tests for attainment](asymptotic.md) at every level and an [exact finite minimization for the pair cap](pairs.md) even when equality fails. The large-order existence arguments use published decomposition theorems.
* For **vertex degrees** the [exact range of caps for the rounded maximum](sharp.md) extends beyond this support criterion. Fix the host uniformity $`s\ge3`$ and a positive gap between block and clique sizes. For sufficiently large blocks the formula and the classification of optimizers apply at every order. In triple systems, for example, the maximum number of eleven-cliques equals $`12\lfloor n/12\rfloor+\binom{n\bmod 12}{11}`$ for every $`n`$ if and only if the degree cap lies between 55 and 63 inclusive.
* For [four-cliques in triple systems](four.md), the maximum at every order $`n=5a+b`$ with $`0\le b\lt5`$ equals $`5a+\binom b4`$ exactly at vertex degree caps six and seven. Lean verifies the count and all equality cases at both caps. At seven the [classification](four.md#equality-at-cap-seven) allows a [nine-vertex optimizer](StarSevenExample.lean) in place of one full block and the four remaining vertices.
* At the **binomial vertex degree cap** $`\binom{k-1}{s-1}`$ with $`2\le s\lt r\le k`$, the [exact recurrence](vertex.md) reduces the rounded formula for the maximum number of $`r`$-cliques to one finite test per remainder modulo $`k`$. This holds without the support or width conditions.

The [common reduction](reduction.md) replaces avoidance by a constraint on the possible entries in a list of tuples. A tuple order fails when, after fixing a prefix through an active split, a later coordinate has too few possible values compared with the intervening product of degrees. Every ordering must fail somewhere. A copy need not use the same order of vertex classes on every path. This is why the reverse direction counts paths and treats the smallest branching numbers separately.

The full constant-factor answer for unrestricted r remains open here. This is distinct from [Question 6.1](https://github.com/1337isnot1337/solved-conjectures/issues/1815), where one optimizes over all patterns, and from the one-split case proved in the literature. This work has no independent mathematical review. Lean covers the projection counting steps and the [finite relation bounds for successive suffixes](suffix-entropy.md#lean-verification), including an [exact maximum for compatible alphabet sizes](suffix-entropy.md#explicit-factor-and-exact-relation-maximum). The [transfer to hypergraphs](StarTransfer.lean) and the [matching suffix range](StarUpper.lean) also have Lean proofs. The unrestricted six- and seven-uniform formulas use separate computer-assisted ordering arguments.
