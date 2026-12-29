# Three teams of seven with two exceptional colours

**Theorem.** Partition the 21 vertices of a minimum proper edge colouring of $`K_{21}`$ into three teams of seven. Call a colour regular if it matches the team of its unmatched point internally and matches the other two teams across. If at least **19 colours** are regular, the wild number is **14**. At least **228,096 distinct partitions** into triples work. The same bound on wild edges gives equality at $`K_{22}`$ whenever deleting a vertex yields such a colouring.

This extends [Krystian Boruszewski's three-team theorem](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams/) at orders 21 and 22. We use his transversal seed, cyclic row shapes and counting by residual matchings. The new step is to choose the seed according to the incidence of the two exceptions, then to count clean seeds with weights determined by their residual matching profiles. The [earlier result on seven teams of three](triple-teams.md) uses a different hypothesis. These are sufficient conditions for [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), tracked as #155 in the [seven-order note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056). Both unrestricted orders remain open.

The extension to **18 regular colours** guarantees 8,451 partitions when the exceptions are confined to [two homes](three-exceptions.md) and 1,008 for [three distinct homes](distinct-homes.md). The [Lean proof](WildProjection.lean) checks a finite collection of layouts for the latter case.

## Reduction

At order 21 there are 21 colours. Each colour is a matching of ten edges missing one vertex, and each vertex misses one colour. Adding a root and joining it to each vertex in the colour it misses gives a one-factorization on 22 vertices. Conversely deleting any root from a one-factorization leaves such a colouring. Call a set closed in a colour if it is a union of pairs of that matching with the unmatched point optionally included. A partition into triples works when no nonempty proper union of its parts is closed in any colour. Indeed, taking two wild edges connecting each triple, a disconnected component after adding a colour would give a closed union.

The minimum is at least 14. In the graph of wild edges an isolated vertex fails for its missing colour and a two-vertex component fails for the colour joining its points. At order 22 each colour is a perfect matching. There can be at most one isolated vertex since two fail for their mutual colour, and a two-vertex component still fails. Thus the component counts are at most seven and eight respectively. Since each edge reduces the component count by at most one, at least 14 are needed in both cases. For the upper bound at 22 restore the deleted vertex, which attaches as a leaf in each colour.

## The two remaining matchings

Call the teams $`A,B,C`$. Every colour has a home, the team of its unmatched point. If all colours except possibly two with the same home are regular, then all are regular. Indeed, all edges outside the internal edges of that home and the edges crossing the opposite teams are already exhausted by the other two homes. This covers the case of a single exception by reserving a second colour of the same home.

Suppose then that the two exceptional colours $`e,f`$ miss $`a\in A`$ and $`b_0\in B`$, respectively. The seven regular colours of home $`C`$ exhaust the $`AB`$ and $`CC`$ edges. Six regular colours of each other home leave the following edges for $`e,f`$ together.

* Each vertex of $`C`$ has one remaining edge to $`A`$ and one to $`B`$.
* Every vertex of $`A`$ has one remaining edge to $`C`$. Each vertex except $`a`$ also has one remaining edge within $`A`$. The corresponding statement holds in $`B`$ with $`b_0`$.

Write $`m`$ for the number of $`AA`$ edges of $`e`$. Counting degrees gives

| Colour | $`AA`$ | $`BB`$ | $`AC`$ | $`BC`$ |
| --- | ---: | ---: | ---: | ---: |
| $`e`$ | $`m`$ | $`3-m`$ | $`6-2m`$ | $`1+2m`$ |
| $`f`$ | $`3-m`$ | $`m`$ | $`1+2m`$ | $`6-2m`$ |

For $`m=3`$ the colours are regular. It remains to treat $`m=0,1,2`$.

## Choosing a seed

A seed consists of one point of each team. A seed closed in some colour must consist of its unmatched point and one pair. Call the seed *clean* if this never happens. With two points fixed, at most three choices for the last point are forbidden. Indeed, if that point is unmatched it is determined by the colour of the fixed edge. If one fixed point is unmatched then the last point must be the partner of the other in that colour.

First consider seeds $`\{a,b,c\}`$ through the point missed by $`e`$. Choose $`c\in C`$ with $`e`$-partner in $`A`$. There are $`6-2m`$ such points. Its $`f`$-partner lies in $`B`$, so $`a`$ is not paired to $`c`$ in $`f`$.

For $`m\lt 2`$ choose $`b`$ among the $`6-2m`$ points on $`BB`$ edges of $`e`$. For $`m=2`$ allow all six points of $`B`$ other than $`b_0`$. In either case exclude the $`f`$-partner of $`c`$. No seed edge has colour $`e`$ or $`f`$. In particular $`b\ne b_0`$ because $`b_0`$ is paired to $`C`$ in $`e`$.

Closure with $`a`$ unmatched is impossible, so at most two further points are forbidden. We retain at least $`3,1,3`$ choices of $`b`$ for the three values of $`m`$. Interchanging $`A,e,a`$ with $`B,f,b_0`$ gives the same $`m`$ and a disjoint collection of seeds, since exactly one of $`a,b_0`$ is selected. The respective lower bounds on seed counts are therefore $`36,8,12`$. We will improve the middle case below.

## Counting closed unions

For a fixed clean seed fill six more rows, two each of $`AAC, ABB, BCC`$, by independent uniform permutations of the remaining six points of each team. These give a uniform distribution on

```math
 N=\frac{(6!)^3}{2^6\cdot 2^3}=729000
```

distinct partitions, allowing for the two like slots in each row and the two rows of each kind. Use the team names after any interchange in the seed step. The seed is recovered as the only transversal triple.

For a colour retain only its pairs wholly outside the seed and its unmatched point if outside the seed. Encode a retained pair by the product of its two team letters, and a retained unmatched point by its team letter. If the resulting list of monomials is $`L`$, put

```math
 F_L(A,B,C)=\prod_{M\in L}(1+M).
```

Any failure has a nonempty closed side avoiding the seed, by taking a complement if needed. A union of $`x,y,z`$ rows of the respective three kinds has team counts $`(p,q,r)=(2x+y,2y+z,2z+x)`$. Its point sets in the three teams are independent uniform subsets of those sizes. The numerator below counts exactly the closed choices, since a point paired into the seed cannot belong to the union. Thus the expected number of nonempty closed sides avoiding the seed for this colour is

```math
 D(L)=\sum_{\substack{0\le x,y,z\le2\\x+y+z\gt 0}}
 \binom2x\binom2y\binom2z
 \frac{[A^pB^qC^r]F_L}{\binom6p\binom6q\binom6r}.
```

For a regular colour of home $`A`$ let $`u=1`$ if its unmatched point is selected and $`v=1`$ if the selected points of $`B,C`$ are paired, with zero otherwise. The case $`u=v=1`$ was excluded. The list consists of $`2+u`$ pairs $`AA`$, $`5+v`$ pairs $`BC`$ and $`1-u`$ singletons $`A`$. Substitution gives $`D(L)=(1-u+v)w`$ with $`w=19/450`$. Cyclically permuting the letters gives the same rule for the other homes.

For these seeds, among the 19 regular colours, $`\sum u=2`$ and $`\sum v=3`$. Indeed the two selected points $`b,c`$ miss regular colours, and all three seed edges have regular colours. The total cost of these colours is $`20w`$.

For $`e,f`$ put $`k=1`$ if $`b`$ lies on a $`BB`$ edge of $`e`$, and $`k=0`$ otherwise. Delete the edges meeting the seed in the preceding table. In $`e`$ these are one $`AC`$ and one of $`BB,BC`$. In $`f`$ they are one $`AC`$, one $`BC`$ and one of $`BC,BB`$. The lists become

| Colour | $`AA`$ | $`BB`$ | $`AC`$ | $`BC`$ | Singleton |
| --- | ---: | ---: | ---: | ---: | --- |
| $`e`$ | $`m`$ | $`3-m-k`$ | $`5-2m`$ | $`2m+k`$ | None |
| $`f`$ | $`3-m`$ | $`m-1+k`$ | $`2m`$ | $`5-2m-k`$ | $`B`$ |

The [exact calculation](check_three_teams.py) gives the following values.

| $`m`$ | $`k`$ | $`D(L_e)`$ | $`D(L_f)`$ | $`1-20w-D(L_e)-D(L_f)`$ |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | $`2/45`$ | $`1/45`$ | $`4/45`$ |
| 1 | 1 | $`11/150`$ | $`467/6750`$ | $`44/3375`$ |
| 2 | 1 | $`2/45`$ | $`302/3375`$ | $`73/3375`$ |
| 2 | 0 | $`2/45`$ | $`487/6750`$ | $`263/6750`$ |

The last column bounds the winning probability below by the union bound. For example, the smallest margin already gives $`N\cdot44/3375=9504`$ winning partitions per seed.

* For $`m=0`$ there are at least 36 seeds with at least 64,800 winning partitions each.
* For $`m=2`$ fix $`c`$. At most one retained $`b`$ has $`k=1`$, since one of the two points of $`B`$ paired internally by $`e`$ is the excluded $`f`$-partner of $`c`$. Indeed that point is neither $`b_0`$ nor paired to $`C`$ in $`e`$. Each $`k=1`$ seed gives at least 15,768 partitions and each $`k=0`$ seed at least 28,404. In particular we get at least $`12000+2\cdot24000`$ per $`c`$ for each direction. Together the two directions and two choices of $`c`$ give at least 240,000 partitions.

When all colours are regular, each colour forbids at most seven transversal seeds. Choose any of at least $`7^3-21\cdot7=196`$ clean seeds. Now $`\sum u=\sum v=3`$, giving at least $`196N(1-21w)=16193520`$ winning partitions.

## Four choices of the third point in the middle case

Assume $`m=1`$. Fix any of the four $`c\in C`$ with $`e`$-partner in $`A`$. Its $`f`$-partner lies in $`B`$. Let $`X`$ consist of the points of $`A`$ paired to $`C`$ by $`e`$, excluding the partner of $`c`$. Let $`Y`$ consist of the points of $`B`$ paired to $`C`$ by $`f`$, again excluding the partner of $`c`$. Both sets have size three, with $`a\notin X`$ and $`b_0\notin Y`$.

Use the clean seeds $`\{x,y,c\}`$ with $`x\in X\cup\{a\}`$, $`y\in Y\cup\{b_0\}`$, excluding $`(a,b_0)`$. Give a seed weight one for each of $`x\in X`$ and $`y\in Y`$ that holds. The sum of the weights is at least six. For each $`x\in X`$, at least one of the four choices of $`y`$ works, by the three forbidden choices bound. The same holds with $`X,Y`$ interchanged.

Every point in $`X`$ is paired within $`A`$ by $`f`$, and every point in $`Y`$ is paired within $`B`$ by $`e`$. The weight-one seeds therefore have the form counted above with $`k=1`$, interchanging the team names as necessary. They give at least 9,504 winning partitions each.

For a weight-two seed no seed edge has colour $`e`$ or $`f`$ and all three selected points miss regular colours. Use the original row pattern $`AAC,ABB,BCC`$. The regular colours now cost $`19w`$, since $`\sum u=\sum v=3`$. In $`e`$ we remove two $`AC`$ edges and one $`BB`$ edge. In $`f`$ we remove two $`BC`$ edges and one $`AA`$ edge. Thus

| Colour | $`AA`$ | $`BB`$ | $`AC`$ | $`BC`$ | Singleton | $`D(L)`$ |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| $`e`$ | 1 | 1 | 2 | 3 | $`A`$ | $`341/3375`$ |
| $`f`$ | 1 | 1 | 3 | 2 | $`B`$ | $`397/6750`$ |

This gives at least $`N(1-19w-341/3375-397/6750)=27648`$ winning partitions, more than twice 9,504. Each unit of weight therefore pays for at least 9,504 distinct partitions. Four choices of $`c`$ give at least $`4\cdot6\cdot9504=228096`$ in all.

## Examples and replay

Index the points within each team modulo seven. For each home $`H`$ and index $`i`$ pair $`H_{i-j}`$ with $`H_{i+j}`$ for $`j=1,2,3`$. If $`U,V`$ are the other teams in alphabetical order, pair $`U_j`$ with $`V_{j+i}`$ for every $`j`$. This properly colours every edge exactly once. Take $`e,f`$ to be the colours missing $`A_0,B_0`$. For each $`i=1,2,3`$ there is an alternating six-cycle

```math
 A_i,A_{-i},C_{-i},B_{-i},B_i,C_i,A_i .
```

Interchange $`e,f`$ on any $`s`$ of these disjoint cycles for $`1\le s\le3`$. This preserves properness and the missed points. The two colours become exceptional with $`m=3-s`$.

For a direct check take $`i=1,\ldots,s`$ and the seed $`A_0,B_6,C_1`$. The [example checker](three_team_examples.py) tests all 729,000 completions for this seed against the actual closed sets. For $`s=1,2,3`$ it finds respectively 269,578, 266,591 and 287,937 winning completions. These examples are independent of the lower-bound calculation.

For an example with three distinct exceptional homes, interchange the colours missing $`A_0,B_0`$ on the cycle with $`i=1`$. Next interchange the colours missing $`A_0,C_0`$ on the cycle with $`i=2`$, using the same display with $`B,C`$ interchanged. The two switches use disjoint sets of vertices. The [same checker](three_team_examples.py) verifies that exactly these three colours are exceptional and counts 243,595 winning completions for the same seed and row pattern.

A fifth example shows why conditioning on one team is useful. Starting from the fourth example, make one further interchange of the colours missing $`B_0,C_0`$ on the cycle with $`i=3`$ and third team $`A`$. The three cycles are vertex-disjoint. Exactly the colours missing $`A_0,B_0,C_0`$ are exceptional. Among all $`\binom{21}{7}`$ possible teams, only the three displayed teams are invariant under at least four of their own partner permutations. Thus this is the only team partition, up to order, with at least 18 regular colours.

In this example even the best direct union bound from the two row patterns is negative. The [example checker](three_team_examples.py) tests all 343 transversal seeds and both orientations. For a fixed nonempty closed side disjoint from the seed, suppose its team sizes $`a,b,c`$ match those of $`i,j,k`$ selected rows of the three types. It occurs for these row counts in
$`729000\binom2i\binom2j\binom2k/(\binom6a\binom6b\binom6c)`$
completions, by uniformity of the three residual subsets. Summing losses with one term per closing colour gives a best lower bound of $`-23760`$. Counting each distinct closed side only once improves this to $`-3348`$. For the seed $`A_3,B_2,C_1`$ the corresponding bounds are $`-37908`$ and $`-15336`$ in each orientation, yet exhaustive testing gives 250,144 winning completions in the original orientation. Now fix the pairs $`\{A_0,A_5\},\{A_2,A_6\}`$ and the singleton positions $`A_1,A_4`$ in the original orientation. Among the 16,200 completions of this layout the same two bounds become 2,943 and 3,186. The exact winning count is 6,960. These comparisons concern the first moment over the displayed row patterns.

### Distinguishing the hypotheses

No other partition into teams of seven gives 19 regular colours in the fourth or fifth example. Any such partition would have at least five regular colours in each home. Even the threshold of 18 requires four in each home. A partner permutation fixes the point missed by its colour. If the colour is regular it takes its entire home to itself. Checking all $`\binom{21}{7}=116280`$ candidate homes at the threshold of four leaves exactly the three displayed teams in each of the five examples.

The [seven teams of three](triple-teams.md) criterion at order 21 requires at least 16 compatible colours. In each example at most nine colours can even permute the parts of a common partition into triples. For a fixed triple, each such permutation must take it to itself or to one of six disjoint triples. Count the colours mapping it to itself and add the six largest image multiplicities among triples disjoint from it. Maximizing this upper bound over all triples gives nine.

The examples also meet the necessary group conditions in Krystian Boruszewski's [odd](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/group-colorings/primitive/) and [even](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/group-colorings/primitive-even/) reductions. The partner permutations generate the full alternating group on 21 vertices and the full symmetric group after completion on 22. In the odd case each generator is even, and the checker exhibits a product moving just three points, necessarily a three-cycle. The orbit of its support contains every triple. Conjugation and inversion therefore supply all three-cycles. On completing the matchings the checker finds a transposition whose support has every pair in its orbit. Thus all transpositions occur. These group checks and completion counts are separate from the proofs of the uniform bounds.

Run the arithmetic, example and three-home checks with Python 3.10 or later and its standard library.

```sh
python3 -I -B check_three_teams.py
python3 -I -B three_team_examples.py
python3 -I -B check_projection.py
```

## What Lean verifies

[WildThreeExact.lean](WildThreeExact.lean) proves `WildFour.wild21` and `WildFour.wild22` directly for symmetric proper colourings with 21 colours. At order 22 the team test is on the 21 vertices outside the chosen root. Both conclusions are on all vertices of the original graph. They assert that fourteen pairs suffice to cross every nontrivial cut together with each colour and that every successful set has at least fourteen pairs. The three exceptions can have any distribution among the teams.

[WildComplete.lean](WildComplete.lean) constructs the completion of the given colouring. [WildTeamColours.lean](WildTeamColours.lean) transfers the team hypotheses. [WildColourCuts.lean](WildColourCuts.lean) transfers the cuts back, and [WildThreeLower.lean](WildThreeLower.lean) gives the matching lower bounds. The general counting step observes that at most one point is isolated and each wild edge meets at most one vertex of degree one. Hence $`2(n-1)\le3|E|`$. When there are at least $`n`$ colours, every vertex misses a colour, excluding isolated vertices and giving $`2n\le3|E|`$.

The intermediate input is a [one-factorization](WildFourDefs.lean) on the 22 points including a root $`z`$. The [teams and regularity conditions](WildThreeIncidence.lean) refer to the 21 remaining points. The third team is called $`D`$ in Lean, where $`C`$ denotes the colour type.

* [ThreeTeams.many](WildThree.lean) gives at least 228,096 distinct [partitions](WildThreePartition.lean) of the nonroot points into seven triples under the at-most-two-exceptions hypothesis. Each has a distinguished triple such that no nonempty union of the other six is closed under any [odd matching](WildThreeDefs.lean).
* [ThreeTeams.fourteen](WildThree.lean) proves the existence of 14 wild edges after deletion and also on all 22 points. Both statements use [cuts](WildThreePartition.lean). In either graph each nontrivial cut is crossed by a wild edge or an edge of the specified colour, for every colour.
* [ThreeTeams.many18 and ThreeTeams.fourteen18](WildEighteen.lean) give 8,451 partitions and both 14-edge conclusions for at most three exceptions when a home has no exception.
* [ThreeTeams.many_projection and ThreeTeams.fourteen_projection](WildProjection.lean) give 1,008 partitions and both 14-edge conclusions when there are at most three exceptions. The [case with three exceptional homes](distinct-homes.md#lean-verification) uses a conditional count.

The proof obtains the [seeds](WildThreeSeed.lean) and [weights](WildThreeRuns.lean), verifies the [matching counts](WildThreeSides.lean) and [budget](WildThreeBudget.lean), and counts the [labelled fillings](WildThreeFills.lean) lost to [individual colours](WildThreeBad.lean). It needs only 28 seeds in the all-regular case. The sharper count there and the concrete examples use separate calculations.

Run the [Lean verifier](verify_three.sh) from the repository root with the pinned Lean dependencies built. It compiles and kernel-replays 39 modules, independently checks 17 statements including the original colouring hypotheses, and audits 328 public theorems for axioms.

```sh
cd lean
lake env bash ../research/wild-number-complete-graphs/verify_three.sh
```

Clear1nsight used OpenAI Codex for the argument, Lean formalization and checks.
