# Two splits with four positions after the first

**Partial answer to [Bucić, Draganić, Sudakov and Tran, Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28).** For [#1893](https://github.com/1337isnot1337/solved-conjectures/issues/1893) we determine the order of the generalized star Turán number for **all ranks** when there are two splitting levels and exactly four positions after the first. We use the [conditional support reduction](reduction.md), [polynomial construction](small.md#proof-of-every-lower-bound) and [set selection fact](large.md#a-set-selection-fact) from [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920). The selection argument uses the Frankl–Katona intersection lemma as in [Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7).

## Theorem

Let $`n\ge2r`$, and suppose the only splitting levels are $`a=r-4`$ and $`b=a+g`$ with respective degrees $`A,B>1`$. Write $`D=AB`$, $`J=\min(A,B)`$, $`c=4-g`$ and assume $`D\lt n`$ since otherwise the order is $`n^r`$. The earlier [small-rank results](README.md) give the order through rank seven. For $`r\ge8`$ let
```math
 K=\max\{n^{r-4}D^4,\ n^b B^c\}.
```
Then the [maximum size of an obstructing relation](reduction.md) satisfies
```math
 M_r\asymp_r
 \begin{cases}
 \max\{K,n^{r-3}D J^2\}&g=1,\ r\in\{8,9\},
 \\ K&\text{otherwise}.
 \end{cases}
```
The upper bound on $`M_r`$ holds with constant one. The same orders, up to factors depending only on $`r`$, hold for $`E_r`$ by the reduction.

The two terms of $`K`$ are the suffix constructions. For $`g\ge2`$ the [recursive estimate](chains.md) with the first pivot gives $`K`$ since $`\min(g+1,c)=c`$. We prove the remaining case $`g=1`$. The additional term matters. For $`A=B=x`$, $`n=x^6`$, it exceeds $`K`$ by a factor $`x`$ in each exceptional rank.

## The additional construction

Here $`g=1`$ and $`r\in\{8,9\}`$. Use the [grouped-sum method](grouped-sums.md) with groups of sizes $`3,3,r-6`$. Partition $`D`$ residues modulo $`n`$ into $`\lfloor D/J\rfloor`$ disjoint classes of size $`J`$ (here $`J`$ divides $`D`$). Require all three sums to be in the same class. There are exactly $`n^{r-3}D J^2`$ tuples.

Look at the numbers of members of the three groups remaining after the first $`a`$ entries of an order. Up to permutation there are three possibilities.

* For $`2+1+1`$, at least one of the two single members comes after position $`b`$. Its group sum has at most $`D`$ choices, giving the test from $`a`$.
* For $`3+1`$, a completed group fixes the class. Test the single member from $`a`$ at cost $`J\le A`$.
* For $`2+2`$, the completed group also fixes the class. Whichever group is hit at $`b`$ has one member left. Test it from $`b`$ at cost $`J\le B`$.

## The set systems

For the upper bound suppose $`|R|>K`$ for an obstructing relation on a ground set $`V`$ of $`r`$ coordinates. Let $`\mathcal F`$ consist of the sets $`U`$ with $`\Delta_R(x\mid V\setminus U)>D`$ for all $`x\in U`$. Let $`\mathcal G`$ use threshold $`B`$ instead. Both families contain the empty set and are union-closed, and $`\mathcal F\subseteq\mathcal G`$.

* Every four-set contains a nonempty member of $`\mathcal F`$, and every triple contains a nonempty member of $`\mathcal G`$. Otherwise after specifying the complement, specify the remaining coordinates one at a time at cost $`D`$ or $`B`$, contradicting $`|R|>K`$.
* No four-set in $`\mathcal F`$ contains a triple in $`\mathcal G`$. Such sets would give the two nested suffixes of a successful order.
* For every triple $`T\in\mathcal F`$ and every $`x\notin T`$,
```math
 \Delta_R(x\mid V\setminus(T\cup\{x\}))\le A.
 \tag{1}
```
Indeed put $`T`$ last and $`x`$ at $`b`$. Only the test from $`a`$ to $`x`$ remains possible.

The selection fact gives a triple in $`\mathcal G`$ inside any five points. We now prove that the first two bullets force $`r\le9`$ and enough structure for the additional upper term.

## Structure of the pairs and triples

Call a member of the relevant family an $`F`$- or $`G`$-set. First there are **no $`F`$-singletons**. There are at most three, by the forbidden nesting. Outside them there are no $`F`$-triples if any $`F`$-singleton exists. With at least two singletons there can be no outside $`F`$-pair either. Then every outside four-set is an $`F`$-set, impossible since there are at least five outside points and hence a $`G`$-triple there.

With one $`F`$-singleton, the $`F`$-pairs on the remaining $`r-1\ge7`$ points form a matching, since intersecting pairs would give an $`F`$-triple there. Each outside $`G`$-triple must contain a matched pair. Otherwise adding each further outside point must create a matched pair meeting the triple, impossible for four or more further points. Moreover, the third point of such a triple must be unmatched, since adding its mate would give a forbidden four-set. Hence there are at most two pairs, or six matched points would contain a $`G`$-triple. Taking one point from each pair and all unmatched points gives at least five outside points without a $`G`$-triple, again impossible.

Make a graph of the $`F`$-pairs. Each connected component has size at most three, since growing a connected set to four vertices would give nested $`F`$-sets of sizes three and four. Each $`F`$-triple is a union of whole components, since otherwise an incident edge enlarges it to a forbidden four-set. Distinct $`F`$-triples cannot share two points.

**Case 1.** There is a $`G`$-triple $`C`$ containing no nonempty $`F`$-set. Adjoining each outside point $`x`$ must create an $`F`$-pair or $`F`$-triple containing $`x`$, since $`C\cup\{x\}`$ cannot be an $`F`$-set. If $`x`$ lies outside the components meeting $`C`$, the only possibility is an $`F`$-triple on $`x`$ and two isolated points of $`C`$. Indeed an entire component of size two inside $`C`$ would give an $`F`$-pair. Each pair of isolated points accounts for at most one $`x`$.

Writing $`q`$ for the number of isolated points in $`C`$ gives $`r\le3(3-q)+q+\binom q2`$. For $`q\ge1`$ this is at most seven. Hence $`q=0`$ and three components cover $`V`$, two of size three and one of size two or three.

**Case 2.** Every $`G`$-triple contains a nonempty $`F`$-set. Three nontrivial components are impossible. Indeed, no $`G`$-singleton can occur in a nontrivial component when there is another such component. Its union with an edge of the other component would be a $`G`$-triple inside the union of two disjoint $`F`$-pairs. Likewise no $`G`$-pair can join different nontrivial components. Taking one point from each of three would give a triple containing no nonempty $`G`$-set.

We exclude zero or one nontrivial component before handling two.

* If there are no edges, all $`G`$-triples are $`F`$-triples, so distinct ones share at most one point. There are at most three $`G`$-singletons. With at least two, any $`G`$-pair outside them would give two triples sharing that pair. Hence all triples outside them would be $`G`$-triples, impossible. With at most one singleton, take all points outside it. The graph of $`G`$-pairs there has components of size at most three, since any connected four vertices would give two triples sharing two points. There are at least seven points, so there are either four components or three with a component of size at least two. Every triple taken from three distinct components is a $`G`$-triple, again giving two sharing a pair.
* If there is one nontrivial component, take a vertex $`u`$ in it and five isolated points. On these six points every $`G`$-triple is an $`F`$-triple, because no $`F`$-pair occurs. No such triple can contain $`u`$ since it would have to contain its whole component. On the five isolated points there is a $`G`$-triple $`T`$ by selection. Any other such triple must contain both points outside $`T`$, since distinct triples meet in at most one point. Thus at most one other triple exists, and it meets $`T`$. Deleting a point common to all the triples leaves five points with no $`G`$-triple, a contradiction.

There are thus two nontrivial components and at least two isolated points. Take one point from each nontrivial component and any isolated point $`z`$. The resulting triple has no nonempty $`F`$-set. Unless $`z`$ is a $`G`$-singleton, it must therefore make a $`G`$-pair with at least one of the two chosen points. Varying both choices shows that $`z`$ makes $`G`$-pairs with every vertex of one component. This precludes another isolated point making a $`G`$-pair to that component, or being a $`G`$-singleton, because the resulting $`G`$-triple with two isolated points would contain no nonempty $`F`$-set. Each of the two components can therefore account for at most one isolated point unless all isolated points are $`G`$-singletons. Thus if there are at least three isolated points they are all $`G`$-singletons. Their triples must be $`F`$-triples, so there are exactly three in that case.

## Counting the last three coordinates

In both cases $`r`$ is eight or nine. We have a partition into three blocks of sizes $`3,3,r-6`$, using the isolated points as the third block in Case 2. Two blocks of size three are $`F`$-triples, and all $`F`$-pairs are within blocks. No triple meeting all three blocks is an $`F`$-triple. Also there are at least two components of size at least two.

Suppose $`A\le B`$. Choose a transversal triple and specify its complement first. Since the triple is not an $`F`$-set, one of its points costs at most $`D`$. Of the two points remaining, one belongs to an $`F`$-triple block. Use (1) with that block to specify the other point at cost $`A`$, then use (1) with a different $`F`$-triple block to specify the last point at cost $`A`$. Extra conditioning preserves these costs.

Suppose $`B\le A`$. Again leave a transversal triple for last.

* In Case 1 there is no $`G`$-singleton and no $`G`$-pair between different components. Indeed its union with an incident $`F`$-pair would give a $`G`$-triple inside two disjoint $`F`$-pairs. For a singleton use an edge from a different component instead. Specify one point at cost $`D`$ as before. The remaining pair then has no nonempty $`G`$-subset and can be specified at cost $`B`$ per point.
* In Case 2 the transversal triple cannot be a $`G`$-triple, so one point costs at most $`B`$. If the remaining pair is not a $`G`$-pair, use another cost $`B`$ followed by cost $`D`$ since there is no $`F`$-singleton.
* The remaining possibility in Case 2 is a $`G`$-pair between an isolated point and a vertex of a nontrivial component. As proved above, there must then be exactly two isolated points. Thus both nontrivial components have size three. By (1) the isolated point costs at most $`A`$ using the component containing the other vertex. The final vertex costs at most $`B`$ since it is not a $`G`$-singleton. The product $`BAB`$ is at most $`D B^2`$.

In each case $`|R|\le n^{r-3}D J^2`$, as claimed.

## Independent finite checks

The [regression script](four_tail_check.py) computes the exact conditional supports of the three sums and tests the resulting bounds in 11,200 group orders. An optional SAT check independently verifies the upper bound for adjacent splits. Run with Python 3.10 or newer in a fresh environment.

```sh
python3 four_tail_check.py
python3 -m pip install python-sat==1.8.dev24
python3 four_tail_check.py --sat cadical195
python3 four_tail_check.py --sat glucose42
```

The SAT check uses a literal for each upper bound $`q\in\{A,B,D\}`$ on the support of one point given the complement of a set of up to four points. It imposes monotonicity in the numerical threshold and in the conditioning set, and requires a test for each possible last four positions. Forbid successive costs $`D,D,D,D`$ or $`B,B,B`$ in every possible order of the last coordinates. At rank eight also forbid every ordering of costs $`D,J,J`$. These sequences would contradict the assumed strict excess over the proposed bound.

The script adds the safe-set definitions, union closure and the first bullet of the set-system argument. By the selection fact one can label an $`F`$-four-set first and, at rank ten, a disjoint $`G`$-triple next. Both solvers return unsatisfiable for both possible orderings of $`A,B`$, with 1,790 variables and 11,630 clauses at rank eight and 4,460 variables and 28,627 clauses at rank ten. At rank nine use the rank-eight constraints on any eight points. At larger ranks use those for rank ten on any ten points. The conditioning always includes every point outside the chosen ground.

These results concern two splitting levels with four positions after the first. They leave the unrestricted two-split problem open.

## Lean verification

For ranks $`r\ge8`$, [StarFourTransfer.lean](StarFourTransfer.lean) proves both bounds for the two maxima. Assume all degrees are positive, exactly the levels $`a=r-4`$ and $`b>a`$ split, and $`AB\le n`$. Write $`H`$ for the displayed piecewise formula.

* `Stars.FourTail.formula_bounds` gives $`M_r\le H\le(2r)^b M_r`$.
* `Stars.FourTail.formula_stars` gives $`E_r\le uH`$ and $`H\le (2r)^b v E_r`$ for $`n\ge r`$, with the [finite reduction](StarMaxima.lean) factors $`u`$ and $`v`$.
* `Stars.FourTail.grouped_exact` gives $`M_r=n^{r-3}DJ^2`$ when the exceptional term dominates or ties both suffixes in ranks eight and nine with $`b=a+1`$. For $`A=B=2`$ and $`n=64`$ this gives $`M_8=2^{34}`$ and $`M_9=2^{40}`$ respectively, twice the larger suffix in either rank.

For adjacent splits, [StarFourTransferUpper.lean](StarFourTransferUpper.lean) applies the [set-system theorem](StarFourTailStructure.lean) to the [support families](StarFourSystem.lean), then multiplies the [three support bounds](StarFourTransferCosts.lean). The upper bound in this case holds without $`AB\le n`$. For larger gaps the proof uses [the smaller-set bound](SuffixSmallerBounds.lean). The lower bounds combine [the two suffix constructions](SuffixSmallerBoundsLower.lean) with [the three sums](GSFourLower.lean). The proof in Lean is independent of the SAT checks.

Run `lake env bash ../research/generalized-stars/verify_suffix.sh` from `lean/` with the pinned dependencies. The checks expand $`H`$ and the two reduction factors, verify both numerical examples, audit the axioms and replay the modules.

Clear1nsight used OpenAI Codex to develop and check the arguments, Lean proofs and regression tests.
