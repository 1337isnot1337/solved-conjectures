# Two splits when the rank exceeds twice the last splitting level

This is a partial answer to [Bucić, Draganić, Sudakov and Tran, Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28), tracked in [#1893](https://github.com/1337isnot1337/solved-conjectures/issues/1893).
For the [generalized star](README.md) of rank $`r`$, let $`1\le a\lt b\lt r`$ be the only splitting levels. Put

```math
 A=d_a>1,\qquad B=d_b>1,\qquad D=AB,\qquad
 g=b-a,\qquad t=\min(g,a+1).
```

All other degrees are one. Write $`M_r`$ for the [maximum size of an obstructing relation](reduction.md) over $`n`$ symbols and $`E_r`$ for the Turán number.

**Theorem.** If $`D\le n`$ and $`r\gt 2b`$, then

```math
 \begin{aligned}
 G&=\max\{n^{r-b-1}D^{b+1},\ n^{r-a-1}D^{a+1-t}A^t\},
 \\ M_r&\le G\le \binom{a+1}{t} M_r.
 \end{aligned}
```

For $`n\ge r`$ this gives $`E_r\asymp_r G`$. We have $`M_r=G`$ if the first term attains the maximum, if $`g=1`$ or $`g\ge a`$, or if $`B`$ is a prime power at least $`a+1`$. For $`D\ge n`$ the [full relation](StarFirst.lean) works in every rank, giving $`M_r=n^r`$.

The [earlier two-split bound](trailing.md#two-splits) requires $`L\ge a-g`$. The [consecutive case](nested.md) removes that condition for $`g=1`$. Here a single order of the free coordinates works simultaneously for all safe suffixes, removing the condition for every gap.

For example, let $`a=7`$, $`b=10`$, $`r=21`$, $`A=2`$ and $`B=8`$. The earlier test has $`r-2b=1`$, so $`p=1`$ there and the sum is empty. It gives $`L=2\lt 4=a-g`$. Here $`B`$ is a field order and $`B=a+1`$, so both sides of the crossover are exact. We obtain

```math
 M_{21}(100)=100^{10}16^{11},\qquad
 M_{21}(200)=200^{13}16^5\,2^3.
```

Indeed the ratio of the first term to the second is $`(128/n)^3`$. The first numerical equality is also checked in the Lean verifier.

The [conditional support reduction](reduction.md) and the set selection argument are from [Cinna Davis's project](https://itsdavis.com/solved-conjectures/results/generalized-stars/) and [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920). We use the two cost levels of [the trailing argument](trailing.md#two-splits) and extend the [one-extra-row lemma](nested.md#intersection-with-an-extra-row) in two directions. Both extensions adapt the degree induction in the Frankl–Katona lemma as presented by [Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7).

## Two selection statements

For $`N`$ indexed subsets of an $`h`$-element set, let the shift of a nonempty set of indices be its size minus the size of the intersection of its rows. Rows may repeat. Suppose $`q\ge1`$ and $`N\ge h+d+q`$.

* For $`d\ge q+1`$ there are [strictly nested selections](nested-pair.md) of shifts $`d`$ and $`d+q`$.
* For $`d\ge\min(2q+1,\lceil35q/19\rceil+3)`$ there is a selection of shift $`d`$ with [$`q`$ further rows](analytic.md) containing its intersection.

In each statement, failure at one fewer row forces every row to be full. The row count is therefore sharp for these ranges of shifts.

## The upper bound

When $`D\ge n`$ the first term of $`G`$ is at least $`n^r`$. We may thus suppose $`D\lt n`$. Set $`c=r-b`$. Assume for a contradiction that an obstructing relation $`R`$ on the coordinate set $`V`$ has $`|R|\gt G`$.

Write $`\Delta(x\mid P)`$ for the largest number of values of coordinate $`x`$ among tuples matching any one assignment on $`P`$. It is nonincreasing under enlargement of $`P`$. The product of successive support bounds over a specification order bounds $`|R|`$. Every order admits a test. A test from position $`a`$ bounds the conditional support of some later coordinate given the first $`a`$ coordinates by $`A`$ if the target is at or before $`b`$, and by $`D`$ otherwise. A test from position $`b`$ bounds the cost of some later coordinate given the first $`b`$ by $`B`$.

## Selection facts

Call such a support bound the cost of the next coordinate. A set $`U`$ is safe if every $`x\in U`$ has $`\Delta(x\mid V\setminus U)\gt D`$. The safe sets include the empty set and are closed under unions. A free set is one containing no nonempty safe set. One can specify a free set after the remaining coordinates at cost $`D`$ per point. Indeed each nonempty subset has a coordinate witnessing its failure of safety. Conversely any such order certifies freeness, by taking the first member of each nonempty subset.

We use the ordinary Frankl–Katona consequence in [the large-product argument](large.md#a-set-selection-fact). On $`m`$ points a union-closed family containing the empty set with no member of size $`s`$, $`1\le s\le m`$, has a free set of size $`\min(s,m-s+1)`$. Here is the argument. For a maximum free set $`I`$ of size $`h\lt \min(s,m-s+1)`$ choose for each outsider $`x`$ a family member $`\{x\}\cup J_x`$ with $`J_x\subseteq I`$ by maximality. Choose $`s-h-1`$ initial outside indices and let $`H`$ be the union of their $`J_x`$. At least $`h+1`$ outsider indices remain. Frankl–Katona applied to $`h+1`$ rows $`I\setminus(H\cup J_x)`$ on $`h`$ columns gives $`j\ge1`$ rows with intersection size $`j-1`$. The union of the initial and selected family members has size $`s-h-1+j+h-(j-1)=s`$. The intersection lemma used here appears as Proposition 6 in [Bradač, Bucić and Sudakov](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7).

Choose a maximum free $`I\subseteq V`$, $`h=|I|`$. Then $`h\le b`$, by the first bound in $`G`$. There is a safe $`c`$-set by ordinary selection since $`\min(c,b+1)=b+1`$.

For every safe $`c`$-set $`U`$ write $`Z=V\setminus U`$, of size $`b`$. Each $`a`$-subset $`P\subset Z`$ has some $`x\in Z\setminus P`$ with $`\Delta(x\mid P)\le A`$. Indeed in the order $`P,Z\setminus P,U`$ no test can target $`U`$ by safety, and obstruction then forces this test. On $`Z`$ at threshold $`A`$, using complements relative to $`Z`$, there is therefore no safe $`g`$-set. Ordinary selection yields a set $`T\subseteq Z`$ of size $`t`$ specifiable at cost $`A`$ after the rest of $`Z`$. If $`g\ge a+1`$ we can specify every coordinate outside $`T`$ freely and finish $`T`$ at cost $`A`$ per point, contradicting $`|R|\gt G`$. Hence take $`g\le a`$.

For every $`x\notin I`$ choose $`J_x\subseteq I`$ with $`\{x\}\cup J_x`$ safe by maximality. Suppose $`h\le a`$. Apply nested selection to the rows $`I\setminus J_x`$ with shift $`d=c-h\ge g+1`$ and gap $`g`$. There are $`r-h=b+d\ge h+d+g`$ rows. For each selection take the union of the corresponding safe sets $`\{x\}\cup J_x`$. The resulting safe sets $`U\subset U'`$ have sizes $`h+d=c`$ and $`h+d+g=c+g`$ respectively. The $`a`$-set $`V\setminus U'`$ would force a target in $`U'\setminus U`$ of cost at most $`A`$, contrary to safety of $`U'`$. Thus $`a+1\le h\le b`$.

For any safe $`c`$-set $`U`$, with $`Z,T`$ as above, specify $`V\setminus (T\cup(I\cap U))`$ freely. This includes $`Z\setminus T`$, so we can next specify $`T`$ at cost $`A`$ per point and finish $`I\cap U`$ at cost $`D`$ per point. By the second bound in $`G`$,

```math
 |I\cap U|\le a-g,\qquad |I\cap Z|\ge h-a+g>g. \tag{1}
```

## A common order for all suffixes

Specify $`V\setminus I`$ freely. At each successive step use an unknown coordinate of $`I`$ of cost at most $`A`$ whenever one is available given all currently known coordinates. Otherwise choose an unknown coordinate of cost at most $`D`$, possible by freeness. Write $`X\subseteq I`$ for the coordinates taken at cost at most $`A`$.

For any safe $`c`$-set $`U`$ suppose $`Y\subseteq Z\setminus I`$ consists of distinct indices such that $`U\cup\{y\}`$ is safe for each $`y\in Y`$. Every $`a`$-subset $`P\subseteq Z`$ must have its forced target outside $`Y`$, since for $`y\in Y\setminus P`$ we have $`P\subseteq Z\setminus\{y\}`$ and $`\Delta(y\mid Z\setminus\{y\})\gt D`$. So $`|Y|\ge g`$ is impossible by omitting $`g`$ of these points from $`Z`$.

For $`0\le j\le |Y|\lt g`$, consider the unique step at which the number of unknown coordinates of $`Z`$ decreases from $`g-j`$ to $`g-j-1`$. It exists by (1). Just before this step omit the unknown coordinates of $`Z`$ and any $`j`$ indices from $`Y`$ to obtain a known $`a`$-subset $`P`$ of $`Z`$. Its forced target is unknown and has cost at most $`A`$ given everything known. The greedy rule therefore makes this step cheap. The coordinate actually chosen at this step lies in $`Z`$ by the definition of the step. The steps for distinct $`j`$ are distinct, proving

```math
 |X\setminus U|\ge |Y|+1. \tag{2}
```

The same $`X`$ works simultaneously for every $`U,Y`$.

Put $`q=b-h`$. If $`|X|\ge q+1`$ then

```math
 |R|\le T_h,\qquad T_j=n^{r-j}D^j B^{-(b+1-j)}.
```

For $`a+1\le h\le b`$, this is bounded by the maximum of $`T_{a+1},T_{b+1}`$, since $`T_j`$ is geometric. These endpoints are precisely the two entries of $`G`$, so

```math
 |X|\le q\le g-1. \tag{3}
```

## Reduction to the intersection problem

Use the chosen $`J_x`$ for $`x\notin I`$. Let $`L=X\setminus\bigcup_x J_x`$, $`u=|L|`$. Choose $`p\le |X|-u\le q-u`$ initial indices $`P`$ covering $`X\setminus L`$ and let $`H=\bigcup_{x\in P}J_x`$. On $`I'=I\setminus(L\cup H)`$ consider rows $`I'\setminus J_x`$ for each remaining outsider $`x`$. The parameters are

```math
 h'=h-u-|H|,\quad N'=r-h-p,\quad d'=c-h+u-p.
```

In particular

```math
 d'=(r-2b)+q+u-p\ge 2u+1,\qquad N'-h'-d'=q+|H|\ge u.
```

Apply the intersection statement with $`u`$ extra rows. For $`u=0`$ this follows by preselecting $`d'-1`$ rows and applying ordinary Frankl–Katona to $`h'+1`$ remaining rows intersected with every preselected row.

Choose $`l\ge1`$ row indices having intersection size $`l-d'`$ and $`u`$ extra indices each containing that intersection. Take $`U`$ to be the union of $`\{x\}\cup J_x`$ for the $`p`$ initial and $`l`$ selected indices. Then $`U`$ is safe,

```math
 |U|=p+l+|H|+h'-(l-d')=c,
```

and every extra index $`y`$ has $`J_y\subseteq U`$, so $`U\cup\{y\}`$ is safe. Applying (2) with these $`u`$ extra indices as $`Y`$ yields $`|X\setminus U|\ge u+1`$, contradicting $`X\setminus U\subseteq L`$.

## Lower bounds and exact cases

Assume now that $`D\le n`$. Use the [marked-coordinate constructions](trailing.md#exact-relation-maxima-in-some-cases). Restricting $`b+1`$ coordinates to $`D`$ symbols realizes the first term. In every order at least one of them occurs after $`b`$, giving a test from $`a`$.

For the second term put $`p=a+1`$ and $`k=p-t`$. Mark $`p`$ coordinates and leave the others unrestricted. At each marked point use a symbol in $`[A]\times[B]`$. Take the first entries arbitrarily and the second entries from a set $`C`$ of words of length $`p`$ determined by any $`k`$ positions. If a marked point occurs after $`b`$ we again have a test from $`a`$. Otherwise at least $`k`$ marked points occur in the first $`a`$ positions, and some marked point comes later. The first $`k`$ determine the second entry at that later point, giving cost at most $`A`$ there. The count is $`n^{r-p}A^p|C|`$. With $`|C|=B^k`$ this is the second term.

Choose $`C`$ maximal by inclusion. By [Gilbert's covering argument](https://www.cs.cmu.edu/~venkatg/teaching/codingtheory/notes/notes2.pdf#page=1), every word agrees on at least $`k`$ coordinates with some member of $`C`$, since otherwise we could add it. For each member there are at most $`\binom{p}{k}B^t`$ such words, by choosing the $`k`$ positions of agreement and the other $`t`$ entries. Thus

```math
 B^p\le |C|\binom{p}{k}B^t,\qquad B^k\le \binom{p}{t}|C|.
```

This proves the claimed comparison, including $`k=0`$. For $`k=0`$ use one word, for $`k=1`$ all constant words, and for $`g=1`$ all words summing to zero modulo $`B`$. Each choice gives exactly $`B^k`$ words. If a field of order $`B\ge p`$ is available, the [polynomials of degree below $`k`$](small.md#proof-of-every-lower-bound) evaluated at $`p`$ distinct elements also attain $`B^k`$ words.

Finally the [finite reduction](direct.md#two-sided-reduction) gives, with its explicit factors $`u_r,v_r`$ and $`n\ge r`$,

```math
 E_r\le u_r G,\qquad G\le \binom{a+1}{t}v_r E_r.
```

## Lean verification

The [greedy reduction](StarGreedyReduction.lean) isolates two [intersection statements](StarGreedyDefs.lean). Rows are represented as $`I\setminus F_i`$, so the intersection on an index set $`P`$ is $`I\setminus\bigcup_{i\in P}F_i`$. The zero-extra case follows from [Frankl–Katona](SuffixEntropy.lean) by fixing one index at a time until the shift is one.

For a maximum free set $`I`$ of size $`h\le a`$, [nested indices](StarGreedySelection.lean) give safe sets of sizes $`r-b`$ and $`r-a`$, contrary to [the forced test](StarGreedyForced.lean). In the remaining case the proof chooses a [single greedy order](StarGreedyCommon.lean) before making the final selection. Its set $`X`$ of cheap positions satisfies $`h+|X|\le b`$ by [interpolation](StarGreedyPrice.lean). Each position of $`X`$ that occurs in some representative can be covered by [preselecting one row](StarGreedyCover.lean). If $`u`$ positions are never covered, the remaining shift is at least $`2u+1`$. Thus the extra-row statement gives a [safe union](StarGreedyUnion.lean) with at least $`|X\setminus U|`$ eligible extensions. The greedy count forces strictly fewer.

The [final application](StarGreedySharp.lean) discharges the two hypotheses with the [extra rows](StarExtraSharp.lean) and [nested selections](StarNestedSharp.lean). In `Stars.Extras`, `all_gaps_upper` proves $`M_r\le G`$ without assuming $`D\le n`$. Under $`D\le n`$, `all_gaps_relation` gives both inequalities using the [packing bound](StarPacking.lean). With $`n\ge r`$, `all_gaps_stars` also transfers both bounds to the hypergraph maximum. When the first term attains $`G`$, `all_gaps_exact` proves $`M_r=G`$.

The [field construction](StarExtraLower.lean) gives `exact_field` after specifying a field of order $`B\ge a+1`$. The constant and zero-dimensional codes give `exact_wide` for $`g\ge a`$. At $`g=1`$ the earlier [cyclic construction](StarNestedLower.lean) gives the exact count for every $`B`$. The second rank-21 evaluation above is a substitution in the formulas. The Turán conclusion uses rank-dependent factors, and the general case of Question 6.4 remains open.

Run the following from the repository root with the pinned Lean dependencies built.

```sh
python3 -I -B research/generalized-stars/rebuild_table.py
cd lean
lake env bash ../research/generalized-stars/verify_suffix.sh
```

Clear1nsight used OpenAI Codex for the proof, formalization and checks.
