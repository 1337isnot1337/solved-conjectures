# Four exceptional colours across two teams

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** Suppose a one-factorization of $`K_{16}`$ has a split into two teams of eight such that at least eleven of the fifteen colours run entirely inside teams or entirely across. After **any prescribed deletion** the resulting colouring of $`K_{15}`$ admits ten wild edges. In particular, this applies to any proper 15-colouring of $`K_{15}`$ whose completion by the missing colours has such a split. The unrestricted order-15 question in [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) remains open.

In a proper 15-colouring of the fifteen points every colour has at most seven edges. The 105 edges force seven of each colour, leaving exactly one vertex missing it. Each vertex misses just one colour. Joining a new point to each vertex in its missing colour gives the one-factorization to which we apply the theorem.

Call the wholly internal and wholly crossing colours regular, and the others exceptional. [Krystian Boruszewski's three-exception theorem](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/three-exceptions/README.md#what-if-the-deleted-point-is-chosen-in-advance) covers up to three exceptions. We use his [1,800 layouts](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/Teams.lean), his [overlap argument using the distinct partners at a vertex](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/three-exceptions/README.md?plain=1#L41-L45) and his [closed-pair test](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md#why-it-works), also [described here](README.md#the-test). His [prescribed-deletion checker](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/three-exceptions/EveryDeletion.lean) covers the genuine three-exception cases. We use his earlier result as stated.

With four exceptions, each has between one and three edges inside each team and hence at least two crossing edges. Thus at most six colours are entirely internal and at most seven entirely crossing. With eleven regular colours the possible counts (internal, crossing) are $`(4,7),(6,5),(5,6)`$. The first two cases are proved in [seven across](seven-across.md) and [six inside](six-inside.md). For the last case we expose three regular colours, price the remaining matchings on the surviving layouts and check whether every candidate blue pair can be blocked for both red neighbours. Clear1nsight used OpenAI Codex for this argument, the finite searches, the examples and the Lean reductions and checks.

## The remaining case occurs

[Three examples](four-mixed-examples.py) realize all three unordered profiles for the numbers of internal edges of the four exceptions in a team. They are $`(1,1,3,3)`$, $`(1,2,2,3)`$ and $`(2,2,2,2)`$. The script checks the matching and edge conditions directly. It tests every split by fixing vertex 0 in one team and choosing its seven teammates. In each example the split into the first eight and last eight vertices is the only one with at most four exceptions. Every other split has at least eleven exceptions. Thus changing the split cannot bring these examples under the earlier two-team criteria.

## Local data

Write $`z`$ for the prescribed deletion, red for its team and blue for the other. Five regular colours use five of the seven internal neighbours of each point. Six more use six of its eight crossing neighbours. This leaves two exceptional edges of each kind at every point. Number the exceptions $`0,1,2,3`$ with $`0,1`$ internal at $`z`$. Write $`r_t`$ for the number of edges of exception $`t`$ inside red. Its matching also has $`r_t`$ edges inside blue. The four exceptions account for $`\binom{8}{2}-5\cdot4=8`$ red edges in total. We take $`r_0\le r_1`$ and $`r_2\le r_3`$, leaving eight ordered profiles. Label every point by the two exceptions crossing there, a mask with bit $`t`$ of weight $`2^t`$. Each bit $`t`$ occurs on $`8-2r_t`$ blue points.

Let $`a`$ be either red neighbour of $`z`$ in exception $`f\in\{0,1\}`$. Among the six blue points joined to $`a`$ in regular colours seek a pair $`b,c`$ satisfying three conditions.

1. $`bc`$ is regular.
2. The colours on $`zb,ac`$ differ and those on $`zc,ab`$ differ.
3. The data of $`z,a,b,c`$ pass the price test below in some order of $`b,c`$.

Then $`za`$ and $`bc`$ differ in colour too, so the quartet has six distinct colours. Put $`F,G,H`$ equal to the regular colours of $`ab,ac,bc`$ respectively. Use the singleton $`z`$, the triple $`abc`$, three red pairs with distinct blue points, and a final blue triple. As in [seven across](seven-across.md#charging-only-new-failures), it suffices to find one of the 1,800 layouts in which no colour pairs the union of two blocks internally.

## Price test

The [C++20 checker](four-mixed.cpp) fixes $`F`$ by [the same relabelling](seven-across.md#replay). It generates every perfect matching avoiding the edges of $`F`$. Candidates for $`G`$ run across with just $`ac`$ inside the quartet. Candidates for $`H`$ run internally with just $`bc`$ inside it. They are automatically disjoint from one another. Simultaneously permuting the five interchangeable pairs of $`F`$ outside the quartet preserves the two teams and the layout family. The program therefore keeps the least $`G`$ in each orbit and tries every $`H`$ for it. There are 24 representatives for $`G`$ and 1,350 choices for $`H`$. Keep the layouts unspoiled by all three.

For a remaining colour record $`(r,q,s)`$, where $`r`$ counts its red edges, $`q`$ marks quartet points paired within the quartet, and $`s`$ marks quartet points matched across teams. The masks here use weights $`1,2,4,8`$ for $`z,a,b,c`$ respectively. For each mixed colour, the four labels give $`s`$. The value of $`q`$ is 3, 5 or 9 if that colour occurs on $`za`$, $`zb`$ or $`zc`$ respectively, and zero otherwise. This uses regularity of $`ab,ac,bc`$. The code uses $`256r+16q+s`$.

The four remaining regular internal colours have role $`(4,0,0)`$. A regular colour through $`zb`$ or $`zc`$ spoils nothing. To be closed under a crossing matching a union of two blocks must have equal numbers of red and blue points. The blocks have red minus blue counts $`1,-1,1,1,1,-3`$, so such a union must use $`abc`$. A matching through $`zb`$ or $`zc`$ then forces the union to include $`z`$, but no matching closes the quartet since its edges have distinct colours. The other $`p`$ regular crossing colours have role $`(0,0,15)`$, where $`p`$ is four minus the number of regular edges among $`zb,zc`$.

Assign nonnegative integer weights to the kept layouts. For each mixed colour take the largest spoiled weight among all matchings of its role disjoint from $`F,G,H`$. Use zero for an empty class of candidates. For each regular role of multiplicity $`k`$, choose a vertex and take these maxima separately for each possible partner there. Sum the $`k`$ largest, since the actual partners are distinct. The sum of all the bounds is an upper bound for the weight spoiled by the remaining colours, even though some choices of maximizers may be incompatible. **Strictly less than the total weight certifies a survivor.**

Start with unit weights, using the best choice of vertex separately for each regular role and multiplicity. For each of the $`24\cdot1350`$ rows the program sends the [Python checker](four-mixed.py) three capacities, one per $`p=2,3,4`$, equal to the number of kept layouts minus both regular bounds. It sends the mixed maxima separately. For a mixed role, a candidate’s loss before removing layouts spoiled by the third exposed colour bounds its loss afterward. The program scans candidates in decreasing order of this bound and stops when none left can improve the maximum. A query passes if the four mixed maxima sum to less than the corresponding capacity in every row. For the ordinary test the four mixed roles form a multiset, so equal roles are charged with multiplicity. A query containing a mixed role absent from the catalogue disjoint from $`F`$ passes automatically. No actual quartet satisfying conditions 1 and 2 can have such a role.

Seven further queries use the same inequality with adjusted weights where necessary. Each query specifies $`p`$ and four distinct mixed roles. For a row where unit weights do not suffice, keep the chosen vertices and start all weights at 16. Select matchings attaining the current bounds. Increase each untouched weight by one, decrease each positive weight hit at least twice by one, and leave the rest unchanged. Update the cost of every candidate by the corresponding signed counts. The multiplicity of a hit therefore only guides the next trial. Success still requires the strict inequality with exact, nonnegative weights. The program stops with an error if it cannot verify a query within 100 updates. Each weight stays between 0 and 116. Even summing twelve bounds at the full 1,800 layouts each fits in a signed 32-bit integer.

## Selecting the quartet

The Python checker tries an unordered pair in both orders. It uses the provisional $`q`$ calculated from $`za,zb,zc`$ alone. That value agrees with the matching mask whenever the other two conditions hold. Until then, even a passing pair may still be blocked.

The checker enumerates the multiset of blue labels and marks the distinct exceptional blue neighbours of $`z`$ in colours 2 and 3. Colour $`t`$ with $`r_t=1`$ forces its unique internal blue edge between the two points missing bit $`t`$, so we can discard a multiset forcing that same edge twice.

For each $`f=0,1`$ try every label of $`a`$ missing bit $`f`$. Omit a label if the other exceptional colour internal at $`z`$ would also force $`za`$ as its sole internal red edge. Choose the two distinct exceptional blue neighbours of $`a`$ with the required bits, forbidding the same colour at a blue point as on its edge to $`z`$. All remaining six blue points are joined to $`a`$ by regular colours.

Suppose no pair works for this $`a`$. Every pair passing the price test must then have at least one of the following explanations.

- An exceptional colour internal at both points uses $`bc`$. This uses the incidences of that colour at both points.
- The regular edges $`zb,ac`$ agree in colour, using both those edges.
- The regular edges $`zc,ab`$ agree in colour, using both those edges.

Pick one true explanation for each passing pair. No two can use the same exceptional incidence. No two can use the same regular edge either, since a regular colour at $`z`$ determines its unique edge at $`a`$ and conversely. The checker tests all assignments of disjoint resources, using separate bits for the six edges from each of $`z,a`$ and the six incidences of each exceptional colour.

Finally, if neither choice of $`a`$ works, both tests must admit such an assignment, and the blue neighbours chosen for the two red points in any common exceptional crossing colour must be different. The checker finds **no such simultaneous failure**. This proves existence of a quartet satisfying all three conditions. The price test now supplies the required layout.

## What Lean checks

[`MiddleTeams.valid`](WildMixedData.lean) extracts the local row from the one-factorization. It proves the label counts, forced-edge exclusions and compatibility of marked neighbours. The checker counts red **edges**. In Lean `ends` counts their **endpoints**, so the local field `edges` divides that count by two. The earlier `TeamTables 6` and `TeamTables 2` inputs refer to six and two internal endpoints in red, corresponding to three red edges and one red edge per mixed colour, respectively.

The new finite inputs use a common predicate `test` of a crossing multiplicity and a multiset of four role codes. In the written proof it is the predicate `works` in [the Python checker](four-mixed.py), with the codes sorted and the prices supplied by [the C++ program](four-mixed.cpp).

* [`MixedRow.Selection`](WildMixedRow.lean) rules out a valid local row in which both red choices are blocked. The Lean statement allows arbitrary names for colours and blue points. To use the enumeration, sort each pair of exceptions at the root by its internal edge count and sort the marked blue labels. Ties can be broken arbitrarily since the search tries all compatible marked positions. The [quartet proof](WildMixedAnchor.lean) turns actual failures into disjoint blocking resources. It represents the regular coincidences by a partial bijection and the exceptional coincidences by partial matchings.
* [`MixedPrices`](WildMixedPrice.lean) supplies a weighted family of actual layouts and bounds on the losses of actual colours for a passing quartet. The omitted regular colours have zero spoiled weight. For each remaining regular role of multiplicity $`k`$, it gives a price per partner at one vertex and bounds the sum over any $`k`$ distinct partners. For the mixed colours it supplies a bound per role and a strict surplus of total weight over all these bounds.

[`MixedAnchor.query`](WildMixedCode.lean) identifies the local query with the roles of the actual matchings. Lean proves the multiplicities, the use of distinct partners, the weighted union bound and the [conversion of a surviving partition to ten wild edges](WildTeamsPartition.lean). [`MiddleTeams.winning`](WildMixedWin.lean) uses just the two new inputs. In the same file `at_most_four_mixed` and `eleven_regular` also use Boruszewski’s prior theorem for at most three exceptions and the [two earlier overlap tables](seven-across.md#what-lean-checks). The finite searches, their correspondence with the Lean inputs and the prior theorem remain outside this kernel verification.

## Replay

Run the price and selection checks from the repository root with a C++20 compiler and Python 3.10 or later. The C++ search uses a single process and writes the table read by Python. This calculation is separate from the Lean replay.

```sh
set -e
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/four-mixed.cpp" -o "$work/four-mixed"
"$work/four-mixed" > "$work/prices"
python3 -I -B "$dir/four-mixed.py" < "$work/prices"
```

The replay here used all 32,400 rows and 90,990 weighted tests. For the seven queries in source order the maximum numbers of updates were 14, 74, 1, 1, 1, 3 and 19. Ties between maximizers can change the update sequence. The strict inequality is checked directly before accepting a row.

Across the eight profiles in lexicographic order the numbers of blue rows are 12, 17, 16, 22, 21, 62, 31 and 25. The Python replay used 4,454 distinct local tests and 1,536 distinct price queries. No compatible pair of blocked neighbours remained.

To check the examples separately, run the following command from the repository root.

```sh
python3 -I -B research/wild-number-complete-graphs/four-mixed-examples.py
```

With the pinned Lean dependencies built, run the [conditional verification](verify_teams.sh) from the repository root. The option adds six modules, four statement checks and twenty axiom checks to the [earlier replay](seven-across.md#what-lean-checks). Together they cover nine explicit statements and 74 public theorems, with kernel replay across 31 modules including dependencies.

```sh
cd lean
lake env bash ../research/wild-number-complete-graphs/verify_teams.sh --four-mixed
```
