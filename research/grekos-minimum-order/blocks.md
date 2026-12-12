# Choosing the labels without losing ordinary sums

Use $`q,t,J,k,\tau`$ and the graph of the [path lemma](routes.md), with the [projective labels](labels.md) in $`G=\mathbb Z/M\mathbb Z`$. These parameters are reused only in this finite construction. Fix a finite symmetric set $`D`$ of nonzero integers. All constants may depend on $`D`$.

**Selection lemma.** For sufficiently large $`q`$ there is a bijection of the $`q+1`$ labels to the vertices and a unit $`\lambda`$ modulo $`M`$ with the following properties. Use circle positions given by $`\lambda^{-1}`$ times the labels, divided by $`M`$. Orient triangles in increasing circular order. Write $`U`$ for the positive lengths of oriented edges multiplied by $`M`$, so these are integers from 1 to $`M-1`$.

1. The four-cycle condition of the path lemma holds. Each triangle has length sum $`M`$.
2. No member of $`D`$ is congruent modulo $`M`$ to any signed sum of one, two or three members of $`U`$, allowing repetitions.
3. Every integer $`n`$ with $`\tau M\le n\le (1+\tau)M`$ whose residue is outside $`D`$ and different from zero belongs to $`3(U\cup\{0\})`$, provided either $`n\le M`$ or $`\lambda n`$ is nonshort. In addition, $`M\in3U`$.

For any further fixed finite list of nonzero integers $`d`$, we can require that $`\lambda d`$ be nonshort and that no $`d`$ be congruent to a signed sum of one or two members of $`U`$.

## Blocks of vertices

Put $`B=\lceil q^{1/1000}\rceil`$. Partition the vertices into blocks of sizes between $`B`$ and $`2B`$, putting the vertices of the prescribed set $`S`$ in separate blocks. Call these blocks marked. At most $`O(Bkt)=o(q)`$ vertices lie in marked blocks. Regard the positions in a block as slots. First we will put a uniform random permutation of the labels in the slots. Later a label may be moved to any vertex of the same block. We select the partition before assigning labels.

We need three properties of the partition.

* The union of any two blocks contains only boundedly many graph edges. The total number of edges internal to a single block, summed over blocks, is at most $`q^{3/4}`$.
* For each family of paths supplied by the path lemma, retain at least half of a chosen $`\lceil q^{1/125}\rceil`$ of them with no auxiliary vertex outside $`S`$ in a marked block.
* There are $`\Theta(q^{9/2})`$ ordered triples of vertex-disjoint triangles such that their nine vertices belong to distinct unmarked blocks and the **only** edges among the union of those nine blocks are the nine triangle edges. Call these triples clean.

To see existence, fix the slots of $`S`$ and place all remaining vertices uniformly without replacement. For two given blocks at most two vertices are fixed. If at least 20 vertices of their union are incident to edges inside the union, select edges until 20 or 21 vertices are incident. A spanning forest without isolates on these vertices has at least ten edges. To expose it starting at given vertices and at one root in each other component, we may lose at most two tests by cutting edges between rooted parts. Each remaining test has probability $`O(q^{-1/2})`$ by the degree bound. Thus a union bound costs $`O(q^2 B^{21}q^{-4})=o(1)`$. The expected count of internal edges is $`O(Bq^{1/2})`$, since the chance for an edge to be internal is $`O(B/q)`$, including edges at fixed vertices.

For a path family, expose the slots of its disjoint auxiliary sets in succession. The conditional probability of an unwanted marked slot in any trial is $`O(Bkt/q)`$, even after the earlier trials. A union over subsets of half the trials and then all families gives the second property with probability tending to one.

For the third, start with ordered triples of triangles avoiding $`S`$. There are $`\Theta(q^{9/2})`$, since the degree bound charges only $`O(|S|\sqrt q)`$ triangles at $`S`$. We can insist on distinct vertices and no extra edges between them. After choosing a triangle only $`O(q)`$ further triangles meet or have an edge to it, by two uses of the degree bound. For each remaining triple the chance of a marked slot or a block coincidence is $`o(1)`$. Given distinct unmarked blocks, the chance of any extra edge involving the other slots of these blocks is $`O(B^2q^{-1/2})`$ by the degree bound. Thus the expected proportion lost tends to zero, as required.

## Potential forbidden sums

Choose a uniform unit $`\lambda`$, independently of the uniform permutation. Give each vertex the slot label initially at that vertex. A potential violation specifies one, two or three directed edges in arbitrary directions, a target $`d\in D`$, and a slot for each endpoint in its own block. We consider only specifications which are possible under a permutation in each block. For a violation the sum of the three or fewer differences of those slot labels, final minus initial on each edge, must equal $`\lambda d`$ before rescaling.

With probability tending to one all potential violations involve three edges with endpoints in six different blocks. Indeed, for fixed $`d\ne0`$ the unit estimate of the [finite extension](extension.md) gives probability $`O_D(q^{-4+o(1)})`$ of hitting any given sum. There are $`O(q^3 B^4)`$ tests with at most two edges, including the tests against the further fixed list. For triples including an edge internal to a block the count is $`O(q^{15/4}B^6)`$. Triples with endpoints of different edges in a common block give $`O(q^{7/2}B^7)`$ tests. After one edge, the next has at most $`O(B\sqrt q)`$ choices. All these probabilities sum to $`o(1)`$. The $`O(q^2)`$ short values also miss every $`\lambda d`$ and the finitely many other required nonzero multiples with high probability.

For the remaining estimates fix any unit for which the elements of $`\lambda D`$ are nonshort. The bounds are uniform over these units. We continue to consider only potential violations with six distinct blocks.

### Bounded incidence

With high probability every block occurs in only boundedly many potential violations. To prove this, expose the labels in any bounded number of slots. We first bound the conditional expected number of specifications containing a given block and using $`r`$ of these already known slots, for $`0\le r\le5`$. A directed edge has $`O(q^{3/2})`$ choices, or $`O(Bq^{1/2})`$ if a block is specified on one end, or $`O(1)`$ if both blocks are specified. The slot choices cost at most $`(2B)^6`$ further. Thus with a common factor $`O(B^{12})`$ suppressed, the counts for $`r=0,1,2,3,4,5`$ are bounded respectively by

```math
q^{7/2},\quad q^{7/2},\quad q^3,\quad q^2,\quad q^{3/2},\quad q^{1/2}.
```

At zero we used the given block. At the other indices we can drop that requirement. For each specification the conditional probabilities are $`O(q^{-4})`$ for zero or one known slot and $`O(q^{r-6})`$ for two or more, by the [ordered solution and incidence bounds](labels.md). The overall expectation is therefore $`O(B^{12}q^{-1/2})`$.

For completeness consider distinct six-slot sets carrying such specifications at one block. If there are more than a sufficiently large constant many sets they include 20 with a common intersection and disjoint remainders. This elementary sunflower fact follows by induction on set size. If there are no 20 disjoint sets, a maximal disjoint family supplies a bounded hitting set, and one passes to a large subfamily having one fixed point, removing it before induction. There are $`O(q^6)`$ choices of block and common intersection (at most five slots). Expose its labels and count the 20 disjoint remainders successively using the conditional estimate, with the used slots of earlier remainders now excluded. This costs

```math
O\big(q^6(B^{12}q^{-1/2})^{20}\big)=o(1).
```

For one six-slot set there are only boundedly many specifications by the bounded number of edges between two blocks. This proves bounded incidence.

## Preserving the sums

Call a block involved in any potential violation affected. We first find enough representations before changing any labels.

**Cell counts and paths.** Every block initially has at least $`B/(3J)`$ labels of each color with high probability. Indeed each color class has size $`(1+o(1))q/J`$ by the [arc lemma](arcs.md). Apply the usual binomial lower tail for sampling without replacement, or sample independently and condition on distinctness, which costs at most a factor two for $`2B`$ samples. Sum over blocks and colors.

For each path family retained above, test its suggestions at the auxiliary vertices outside $`S`$. A trial succeeds with conditional probability at least $`(2J)^{-5}`$ given the exposed labels of all preceding trials in that family. They involve only $`O(q^{1/125})`$ slots and the auxiliary sets are disjoint. We need not expose the endpoint labels. We test all possible endpoint cells, so we can use the actual cells after the changes. The exponential failure bound permits a union bound over all families. These tests only use unmarked blocks, in which we will keep the color at each vertex unchanged.

**Nonshort targets.** Fix $`n`$ from the range in the statement with $`\lambda n`$ nonshort and $`n`$ outside $`D`$ modulo $`M`$. Use the clean triples. In each triangle specify a directed edge, for now without testing the orientation. A success requires the three rescaled differences in $`(0,1)`$ to sum to $`s=n/M`$, with the first two in the windows of the arc lemma. It also requires each of the three edges to have its specified direction in the circular ordering of its triangle. Conditional on the six endpoint labels giving the desired sum and windows, these directions have probability bounded below. Indeed each edge length is bounded above by $`(1/3+1/20)s`$, and the third label must fall outside the corresponding forward arc. Use the first part of the arc lemma successively at the three remaining positions. Thus among $`\Theta(q^{9/2})`$ configurations the expected number $`\mu`$ of successes satisfies

```math
q^{1/2}/J\ll s^2\sqrt q\ll\mu\ll\sqrt q
```

by the arc and label estimates.

Write $`Y`$ for their count and $`Z`$ for the number of ordered pairs of successes sharing at least one block. Conditional on the nine labels of a first success, the expected number of successes meeting its blocks is $`O(1)`$. To see this sort a second configuration by the number $`r`$ of its six tested endpoints in the nine exposed slots. For $`r=0`$ one of its vertices is in a specified block, giving $`O(Bq^{7/2})`$ choices, since the triangle containing that vertex has only $`O(\sqrt q)`$ choices given the vertex. For $`1\le r\le5`$ use the preceding incidence bounds. For $`r=6`$ there are only constantly many choices, as each edge fixes its triangle. Consequently $`\mathbb E Z=O(\mu)`$. For disjoint blocks, conditioning on one success raises the probability of another by at most a factor $`1+O(1/q)`$, by comparison with independent injections on the two nine-element sets. Thus $`\mathbb E Y^2\le(1+O(1/q))\mu^2+O(\mu)`$.

With probability bounded below, $`Y\ge\mu/2`$ and $`Z=O(\mu)`$ simultaneously by the variance bound and Markov's inequality. The intersection graph gives at least $`Y^2/(Y+2Z)`$ block-disjoint successes, by the random ordering argument in the [finite extension](extension.md). Let $`T`$ be the maximum such number. For a small enough fixed $`c\gt0`$ we thus have $`T\ge m=\lfloor c\sqrt q/J\rfloor`$ with probability bounded below. Apply [Talagrand's permutation inequality, Theorem 3.2](https://arxiv.org/pdf/1402.3660#page=9) to $`T\lt m/2`$. In a permutation witnessing $`m`$ successes there are $`9m`$ specified slots, at least $`m/2`$ of which must change to get below $`m/2`$. This remains true for the sum of those coordinates in every convex combination of disagreement vectors, so the squared convex distance is at least $`m/36`$. As in the earlier argument the lower-tail probability is exponentially small in $`m`$. This works simultaneously for all $`O(q^4)`$ targets.

### Removing affected blocks

We claim that for every such target some success avoids all affected blocks. Consider pairs consisting of a clean success and a potential violation sharing a block. If at most five of the violation's slots are among the nine success slots, conditional on those nine labels the expected number of such violations for that success is $`O(B^{12}q^{-1/2})`$ by the incidence count, summed over its nine blocks. The expected pair count is $`O(B^{12})`$ for fixed $`n`$.

Suppose instead all six slots belong to the success. The six different blocks and cleanliness force the three violating edges to use one edge in each of the same three triangles, at the actual vertices of the success. If they use one or more of the three third vertices of the success, the joint probability is $`O(q^{-5})`$. Test the sum at the original six endpoints for $`O(q^{-4})`$, without testing orientations. After exposing all but one of the additional labels, the violation specifies the remaining label uniquely. The expected pair count of this type is $`O(q^{-1/2})`$.

If the six tested endpoint slots are identical, the three undirected edges agree. All signs equal or all reversed would give $`n\equiv\pm d`$ for some $`d\in D`$, excluded by symmetry. Otherwise the sum or difference of the two equations determines twice one edge difference. Since $`M`$ is odd, this prescribes that difference, hence its two labels by projective uniqueness. For fixed $`n`$ this affects only $`O_D(1)`$ members of a block-disjoint family for the realized permutation.

For the first two pair counts the bounds remain valid if a bounded number of earlier pairs on disjoint blocks have had their tested labels exposed and those blocks are excluded. In particular, for fixed $`n`$ the expected number of ordered lists of 100 such pairs with pairwise disjoint unions of blocks is $`O((C B^{12})^{100})`$ for a constant $`C`$. A disjoint collection of at least $`q^{1/10}`$ pairs would supply $`\gg q^{10}`$ such lists. The failure probability, summed over $`O(q^4)`$ targets, tends to zero since $`4+1200/1000-10\lt0`$.

Work on the simultaneous events just proved. In a block-disjoint success family choose one witnessing violation for every affected success, apart from the bounded last case. Each block occurs in boundedly many such unions. Indeed the violations have bounded incidence, and any one of them can be chosen at most six times since the successes have disjoint blocks. Greedy selection would therefore leave a constant fraction with disjoint unions. Hence at most $`O(q^{1/10})`$ successes are lost, fewer than $`m/2`$.

### Final assignment

Keep unmarked unaffected blocks unchanged. In each affected block, forbid the placement of **one** indicated slot label at its indicated vertex for every potential violation involving that block. The number of forbidden placements per block is bounded. In an unmarked block randomly permute labels within their initial colors. In a marked block choose the one prescribed vertex's label uniformly from the required cell and then uniformly permute all remaining labels. The cell counts show that each forbidden placement has probability $`O(J/B)`$. A union bound separately in each block gives choices respecting every prohibition. Marked unaffected blocks need only meet the one color requirement. This removes all possible violations, even for arbitrary signs of the final edges.

All the nonshort successes avoiding affected blocks are still present, since their triples are clean and use unmarked blocks. For a short nonzero $`\lambda n`$ with $`n\le M`$, take the two actual vertices giving that difference after the permutations. Their forward distance is $`n/M`$. For adjacent vertices use the triangle. Otherwise take a successful path for the final two cells. Its auxiliary suggestions are still satisfied, as they only require colors outside $`S`$ on unmarked blocks. This supplies the exact sum with zero padding as needed. A triangle gives $`M`$. This proves the selection lemma.
