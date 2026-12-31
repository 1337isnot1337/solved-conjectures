# Four exceptional colours at orders 33 and 34

Take a one-factorization of the complete graph on 34 points. Prescribe the root $`x`$. Divide the remaining points into three teams $`A,B,C`$ of size eleven. A colour is **at home** in the team containing the mate of $`x`$. It is **regular** if the ten other points at home are paired internally and the two other teams are paired across. These tests concern the individual matching. There is no requirement on the ordering of the points within the teams.

**Theorem.** If at least 29 colours are regular, there are at least **51,849,745,920** distinct partitions into eleven triples connecting every colour. The wild number is **22**, both before and after deleting the root. At order 33, apply the test after adjoining the root in the missing colours. The result is computer-assisted.

For each of the winning partitions there are at least **100** distinct failing starts leading to it by two exchanges on four different triples, with both intermediate partitions failing. There are also at least **100** starts from which no single exchange wins and two such exchanges win in either order. These assertions follow by the [two-isolated-triple theorem](two-isolated-triples.md). The second set of starts can lead to different wins. We do not multiply the number of starts by the number of wins. The [bound over all wins](repair-density.md) gives at least **117,840,332** distinct starts requiring two exchanges here.

This extends the [30-colour theorem](three-exceptions-33.md). Each team is home to eleven colours. The [two-home theorem](two-homes-33.md) handles the case in which two teams together have at most one exception. Two distributions remain.

* **Two and two.** Two exceptions in each of $`A,B`$. Here the argument gives at least **10,338,026,591,681** wins.
* **One, two and one.** One exception in $`A`$, two in $`B`$, one in $`C`$.

Both distributions occur [outside the previous regularity bounds](#two-examples).

## Two seeds and nine ordinary rows

Mark $`a,b`$ in $`A`$, $`c,d`$ in $`B`$ and $`e,f`$ in $`C`$. Initially use the two seeds $`ace,bdf`$. In one case we also try $`acf,bde`$. In both cases $`c,d`$ are the root mates in the two exceptional colours of $`B`$. We may choose their order. Fill three ordered rows of each type $`AAB,BBC,CCA`$ with the remaining points, or reverse the cycle. There are $`F=(9!)^3`$ fillings per marking and orientation.

A colour succeeds if its matching gives a connected graph on the twelve blocks, including the singleton root. Call a marking **clear** if no colour closes a seed together with the root or closes the union of the two seeds. This excludes exactly the disconnected components supported entirely on marked points. Indeed each of the two seeds and the singleton has odd size. A closed nonempty union of these blocks must use exactly two of them.

### The cost of one colour

We use the exact number of disconnected fillings, so a failure with several components counts just once. The [calculation](four_costs.py) uses the following recurrence.

Contract the root and two seeds into three vertices and merge the ones linked by edges of the matching. For each resulting group record a vector of three counts of its mates outside the marks, by team. Record also the counts of the six types $`AA,AB,AC,BB,BC,CC`$ of edges with both ends unmarked. These data determine the cost.

Let $`R=(i,j,k)`$ count rows of the three types, $`E`$ count unmarked edges by type, and $`M`$ be the nonempty list of groups. Write $`s(R)=(2i+k,2j+i,2k+j)`$ and let $`U(R)`$ be the product of the factorials of its entries. Use only states for which the endpoint counts of $`E`$ plus the vectors in $`M`$ sum to $`s(R)`$. The number $`C(R,E,M)`$ of connected fillings is

```math
U(R)-\sum_{r,D,J}
   \binom{R}{r}\binom{E}{D} C(r,D,J)\,U(R-r).
```

Here vector binomials are products. Take a subset $`J`$ of the groups containing the final group, and take rows and unmarked edges of counts $`r,D`$ such that $`(r,D,J)`$ satisfies the endpoint equation. Require at least one row on each side. All groups have a positive number of mates outside the marks, so no nonempty component can have zero rows. This counts the component of the final group exactly once and fills the rest arbitrarily. Equal groups are still distinguishable. For the reverse cycle exchange $`B,C`$ throughout this calculation.

Starting with three rows of each type, charge the colour

```math
10^6-\left\lfloor 10^6 C((3,3,3),E,M)/F\right\rfloor
```

parts per million. This rounds failures **up**. The [second calculation](four_audit.py) first removes the union of components containing no groups. Namely, subtract the count for a nonempty choice of unmarked edges filled arbitrarily, times the count on the remainder with every component meeting a group. For two groups subtract the term in which each is alone. For three groups subtract the three ways to put one group alone and add back twice the term with all three alone. Both the second calculation and [Lean](WildFourthComponents.lean) divide out permutations of the rows within each type. The row counts are uniquely determined by the slots, and this division cancels the row binomials in the recurrence.

### Prices and averaging

Put a price on each pair among the seven marks, including the root. In each colour subtract the prices of the pairs that belong to its matching. In any fixed marking, summing the subtractions over all colours gives the **same** total $`P`$, since each edge occurs once. Some calculations also price the teams of two mates, with fixed totals as explained below.

For a set of $`g`$ clear markings and one orientation, let $`U_i`$ bound the **sum** of the adjusted costs of colour $`i`$ on these markings. Each matching can use a different upper estimate. A union bound gives a sum of winning fractions in parts per million of at least

```math
g(10^6-P)-\sum_i U_i.
```

A basic estimate is to list every placement of the free marks for this one matching, discard placements already closing a marked component and add the largest $`g`$ adjusted costs, with multiplicity. No independence assumption is needed. The other colours can only restrict which placements are used. For the last few cases we exploit the arrangement of the placements in a grid.

The price of an edge within $`B`$ or from $`x`$ to $`B`$ is zero. Use the following prices on all other pairs. A same-seed pair lies entirely in one of the two seeds.

| Pair | Two and two | One, two and one |
| --- | ---: | ---: |
| Within $`A`$ or within $`C`$ | $`-4469`$ | $`-5277`$ |
| Root to $`A`$ or $`C`$ | $`-11650`$ | $`-11223`$ |
| $`AB,BC`$ in the same seed | 20408 | 21202 |
| $`AB,BC`$ in different seeds | $`-3634`$ | $`-2182`$ |
| $`AC`$ in the same seed | 20408 | 21545 |
| $`AC`$ in different seeds | $`-3634`$ | $`-2497`$ |
| Total $`P`$ | 45106 | 58730 |

All the prices are explicit integers. We used numerical optimization to find prices. Verification uses only integer arithmetic.

### Specifying a matching

In the cyclic order starting at its home, the **diagonal** $`(r,s,t)`$ counts internal ordinary edges in the three teams. In these local coordinates the six counts of ordinary edges are

```math
(r,\ 5-r-s+t,\ 5-r-t+s,\ s,\ 6+r-s-t,\ t).
```

These are forced by the degrees $`10,11,11`$ after the root edge. Keep the nonnegative possibilities with entries of the diagonal at most five. The regular diagonal is $`(5,0,0)`$. Once the mate of the root and the mates of the other fixed marks are specified up to teams, including exactly which fixed marks are paired to one another, all completions of the matching are equivalent under permutations of the free points within teams. To see this, first match up the mates of the fixed marks. Then match up the remaining edges by type and their endpoints by team. Thus we can use just one labelled representative per colour, without assuming simultaneous agreement of the representatives on the free labels.

## Two and two

All eleven regular $`C`$ colours together take every edge of types $`CC,AB`$. Thus each exception at $`A`$ has local diagonal $`(5-j,j,0)`$, and at $`B`$ it has local diagonal $`(5-j,0,j)`$, with $`1\le j\le5`$. Counting $`AA`$ edges shows that the two indices in $`A`$ sum to the same $`L`$ as the two in $`B`$.

### Overlap of the forbidden choices

Keep $`c,d`$ fixed. Take all $`12100`$ ways of placing $`a,b,e,f`$ with distinct points within each team. In the exceptional colours with root mates $`c,d`$, let the indices be $`j,k`$ respectively. There are at most $`s=33-2j`$ forbidden choices of $`(a,e)`$, meaning that $`ace`$ closes with the root. Indeed, each possible root mate $`a`$ forces at most one $`e`$ and each root mate $`e`$ forces at most one $`a`$. The colour at $`xc`$ has $`11-2j`$ edges of type $`AC`$. Similarly at most $`t=33-2k`$ pairs $`(b,f)`$ are forbidden.

Each row and each column of either forbidden set has size at most three. For example, given $`b`$, the colours of $`xb,xd,bd`$ each force at most one $`f`$. Each forbidden pair on the first side therefore conflicts by repetition of a point with at most six forbidden pairs on the second side. If the two actual counts are $`u,v`$, the number spoiled by at least one forbidden seed is at most

```math
100(u+v)-u(v-6)\le100(s+t)-s(t-6).
```

The last expression uses monotonicity in these ranges. Since $`s,t\ge23`$, this improves the upper bound $`100(s+t)`$ by at least $`23\cdot17=391`$. The estimate does not require the actual intersection to contain that many choices.

At most 660 further choices have all six seed points paired among themselves. Each of the eleven colours at home in $`A`$ and eleven at home in $`C`$ can do this in at most 20 choices unless $`c,d`$ are paired. Indeed both must be paired to the same outer team since there is no $`AB`$ edge in an $`A`$ colour and the $`C`$ colours are regular. Their mates then have two possible orders. The other outer pair must be an internal edge, in at most ten orders including the choice of edge. The two exceptional $`B`$ colours use a seed point at the root. Regular $`B`$ colours require the edge $`cd`$. In the unique colour of $`cd`$, the four outer points must be paired across $`A,C`$, since there is no $`CC`$ edge in this colour. This allows at most $`2\cdot11\cdot10=220`$ choices. We may thus use the upper bound $`22\cdot20+220`$.

In all there are at least

```math
12100-100(66-2L)+391-660=5231+200L
```

clear markings. Choose $`g=5631`$ when $`L\le5`$ and $`g=6431`$ otherwise. Use the forward orientation.

### Individual bounds

For an $`A`$ colour record whether $`c,d`$ are paired and otherwise how many have a mate in $`B`$. Interchanging the two entire seeds gives the same costs. In an exceptional $`B`$ colour use the same symmetry to suppose $`c`$ is at the root and record whether $`d`$ is paired to $`B`$ or $`C`$. In a regular $`B`$ colour record whether $`cd`$ is present. In a $`C`$ colour both are paired to $`A`$. Together with the diagonal this gives 31 feasible types. In each one divide the sum of the largest $`g`$ costs by $`g`$ and round up. The maxima by index are as follows.

| Home and sample | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $`A`$, 5631 | 54278 | 62390 | 64083 | 71118 | 52724 |
| $`B`$, 5631 | 50358 | 54449 | 63551 | 55285 | 31740 |
| $`A`$, 6431 | 52709 | 60097 | 60745 | 66040 | 48831 |
| $`B`$, 6431 | 47009 | 51506 | 61766 | 53938 | 30969 |

The twenty regular colours in $`A,C`$ have bounds 24564 and 24360 in the two samples respectively. In $`B`$ at most one regular colour uses $`cd`$. The bounds are 23661 and 23570 without this edge, and 25604 and 24715 with it. Adding these regular bounds and the total price gives 751278 and 745581.

Maximizing the sum of the four entries with equal index sums in the two homes and adding those base amounts gives at most **995751** and **995250** respectively. Consequently the sum of winning fractions in parts per million is at least

```math
\min(5631\cdot4249,6431\cdot4750)=23926119.
```

## One, two and one

Let $`a,c,d,f`$ be the four exceptional root mates. Their homes are $`A,B,B,C`$. Give $`b`$ the ten remaining possibilities in $`A`$ and $`e`$ the ten in $`C`$. There are two choices of seeds, each also tested with $`c,d`$ exchanged.

* **Split.** Use $`ace,bdf`$. Each contains two fixed marks.
* **Together.** Use $`acf,bde`$. The first is fixed. When computing its costs and prices, exchange the names $`e,f`$ so the first seed again has even indices in the code.

### Exhausting the matching data

Subtracting the contributions of the regular colours from the 55 internal edges in each team, the four diagonals must sum to $`(5,10,5)`$ in **absolute** team order. There are 125 nonregular diagonals to choose from in each local order. Choose the two at $`B`$ in lexicographic order, choose the one at $`A`$, then solve for the one at $`C`$. Keep the **76,635** choices with a valid last diagonal. Both orders of the seeds' $`B`$ marks are tested for every choice.

At each fixed mark, one exception uses the root. The other three partners have the following teams with multiplicity.

| Mark | Partner teams |
| --- | --- |
| $`a`$ | $`B,C,C`$ |
| $`c,d`$ | $`A,B,C`$ each |
| $`f`$ | $`A,A,B`$ |

For instance, at $`a`$ the ten regular colours in $`A`$ use ten internal edges, the nine in $`B`$ use nine edges to $`C`$, and the ten in $`C`$ use ten to $`B`$. The other rows follow by the same subtraction.

Assign these multisets to the three available exceptions in all orders. Within each exception at most one pair of the three marks away from the root can be joined. Try no such edge and each single edge with compatible partner teams. Reject repeated edges. All remaining pairs among the four marks are regular, so their homes are forced. The regular $`A`$ colours take $`cf,df`$ when available, in different colours. Regular $`C`$ colours take $`ac,ad`$ similarly. Regular $`B`$ colours take $`cd,af`$. If both are available, allow both the same colour and distinct colours. Call the former case a **double**.

This gives **2,316** patterns, including the double choice. The four diagonal tests can now use the labelled representatives described above. We discard a model if a required edge count would become negative. For every actual factorization these counts are nonnegative. We retain **58,758,318** models, allowing some that need not come from factorizations.

### Counting clear cells

Write $`[ij]`$ for the indicator that the pair $`ij`$ is regular and $`M_i`$ for the matching containing $`xi`$. Put

```math
w=[ac]+[ad]+[cf]+[df].
```

Only regular colours can close the union of the seeds, since each exception has a seed point at the root. In a regular $`A`$ colour, $`a`$ must be paired to $`b`$, and one of $`c,d`$ must be paired to $`f`$. This forces both free points. A regular $`C`$ colour likewise requires $`ac`$ or $`ad`$ and forces both. Thus these two homes exclude at most $`w`$ cells in the ten-by-ten grid. A regular $`B`$ colour must use $`cd`$. If it does and does not use $`af`$, the partners of $`a,f`$ force the cell. For a double, $`b,e`$ must form an edge in the remaining perfect matching. This excludes at most one cell per row and per column.

For $`r`$ rows and $`s`$ columns take the following allowance for all these union closures.

```math
h(r,s)=w+
\begin{cases}
\min(r,s)&\text{for a double},
\\ {[cd]}&\text{otherwise}.
\end{cases}
```

**Split.** Bound the number of forbidden columns for $`ace`$ by $`u`$ and the number of forbidden rows for $`bdf`$ by $`v`$ as follows.

```math
\begin{aligned}
u&=[ac]+[M_a(c)\in C\setminus\{f\}]+[M_c(a)\in C\setminus\{f\}],
\\ v&=[df]+[M_f(d)\in A\setminus\{a\}]+[M_d(f)\in A\setminus\{a\}].
\end{aligned}
```

Here brackets around a predicate denote its indicator. For example, to close $`ace`$ with the root, $`x`$ must be paired to $`e,a`$ or $`c`$. In the first case the colour of $`ac`$ must be regular since all ten free choices of $`e`$ are regular root mates. In the other cases $`e`$ is forced by $`M_a`$ or $`M_c`$. Take $`r=10-v`$ acceptable rows and $`s=10-u`$ acceptable columns. We may use

```math
g=rs-h(r,s).
```

In a double the forbidden matching in this rectangle can be extended to one covering the smaller side. Indeed, pair the remaining points of the smaller side injectively to unused points of the larger. Remove this extended matching, then delete up to $`w`$ more cells to attain the specified size, including all other forbidden cells. Thus we can require a missing entry in every row if $`r\le s`$ and in every column if $`s\le r`$. When $`r=s`$ both conditions hold together.

**Together.** Skip this test if the first seed closes with the root. This is determined by the four exceptional matchings since the first seed contains only exceptional root mates. To close $`bde`$ with the root, the root edge must be one of the following.

* For $`xb`$ there are at most $`10-[df]`$ choices, since $`d`$ must be paired to $`e`$ in the corresponding regular $`A`$ colour. A regular $`df`$ takes one of those colours away.
* For $`xe`$ the corresponding count is at most $`10-[ad]`$.
* For $`xd`$ let $`q`$ be the number of $`AC`$ edges of $`M_d`$ avoiding $`a,f`$. Each gives one cell. Subtract each edge hitting either mark once, including $`af`$ just once if present.

It suffices to use

```math
g=100-h(10,10)-(10-[df])-(10-[ad])-q.
```

We use only the basic bound for this placement. The program tests the split placements first, then the two together placements. At each step it tries both orientations, using a single orientation and a single placement for all 33 colours. A model passes when $`g(10^6-P)-\sum_i U_i\ge120000`$. Here $`U_i`$ is the sum of the largest $`g`$ adjusted costs for colour $`i`$ in its own grid of admissible cells.

| After test | Models still to check |
| --- | ---: |
| Initial feasibility | 58,758,318 |
| Split | 2,505,689 |
| Split with $`c,d`$ exchanged | 119,821 |
| Together | 62,626 |
| Together with $`c,d`$ exchanged | 567 |

### The rectangle bound

Return to the split placements. For each colour separately, run over **all** submatrices with $`r`$ rows and $`s`$ columns. The row and column names can change from one matching to another. Within a submatrix delete the $`h(r,s)`$ smallest adjusted costs and sum the rest. In the double case first delete a smallest cost in each row if $`r\le s`$, then delete the $`h(r,s)-r`$ smallest costs left. When $`s\le r`$ the same test works with columns. For each applicable direction, take the **maximum** over all submatrices. For a square in the double case, the row and column maxima are both upper bounds, so the program takes the smaller of the two maxima.

To justify the row test, designate one minimum in each row. If it belongs to the chosen set, replace it by a missing entry of that row. This can only increase the sum. Each row now has one prescribed deletion. All other deletions can be placed where they cost least. This argument forgets the requirement that the first deleted cells occupy different columns, which only increases the bound. The argument for columns interchanges the coordinates.

Equivalently, translate all costs up by 500,000 and assign zero to unusable cells. For the threshold $`z`$ equal to the smallest retained translated cost, the upper sum on a set of $`g`$ cells is

```math
gz+\sum_{i,j}(p_{ij}-z)_+
-\sum_i\min_j (p_{ij}-z)_+,
```

where $`p_{ij}`$ is the translated cost and the last term applies only when every row misses a cell. The sums range over this submatrix. For each row the missing cell accounts for at least the minimum indicated. The bound holds for any nonnegative threshold. Taking the indicated threshold gives exactly the sum after the cheapest deletions. Subtract $`500000g`$ to undo the translation for this colour.

The standard prices now suffice for 563 of the 567 models. For the four others use the four additional vectors in `EXTRA` in [the program](four_exceptions.py). The first eleven entries add to the prices of

```math
ab,\ ae,\ bc,\ bd,\ be,\ bf,\ bx,\ ce,\ de,\ ef,\ ex
```

respectively. The last four price exceptional mates of $`b`$ in $`A,B`$, then exceptional mates of $`e`$ in $`A,B`$. Their total multiplicities are $`1,1,2,1`$ respectively. For example, at $`e`$ the regular colours use nine partners in $`A`$, ten in $`B`$, nine in $`C`$ and one root. At $`b`$ they use nine, ten and nine in those same teams and one root. Thus $`P`$ equals 58730 plus the sum of the vector plus one more copy of its fourteenth entry. The four new totals are 114830, 229130, 46430 and 57230. Each vector handles one more model. In particular the same margin of **120000** holds throughout.

## Counting different partitions

Only one order of the seeds and one orientation are used in the final count for a given factorization. The two transversals are recognizable from the teams. Their order is fixed by $`c,d`$, and the points in each are recognizable by team. Hence different free markings yield different partitions. In the ordinary rows we can permute the three rows of each type and interchange the two equal-team slots in each row. The multiplicity is at most $`(3!)^3 2^9=110592`$. For the Lean convention, rotate the team names to put the team of $`c`$ first, respecting the selected orientation, and use $`c`$ to identify the first seed.

If the sum of winning fractions in parts per million is at least $`m`$, the number of different winning partitions is at least

```math
\left\lceil\frac{m(9!)^3}{10^6\cdot110592}\right\rceil
=\left\lceil\frac{432081216000\,m}{10^6}\right\rceil.
```

The two new margins give the bounds stated above. The previous cases each have a stronger bound than the uniform one. Apply the [transfer](WildExchangeSharp.lean) by taking a tree on each triple. For order 33 complete the colouring to a one-factorization using the missing colour at each vertex. The same trees work on deleting the singleton because every colour attaches it by one edge.

## Two examples

Here are examples of both new distributions. Label each team by the residues modulo eleven. In the colour indexed by team $`i`$ and coordinate $`u`$, give the root its mate at $`(i,u)`$ and pair opposite offsets at home. Pair the next team to the last one by translation by $`\pi_i(u)`$, in cyclic team order. Use the three maps $`4u,u,-u`$, each with the two inputs 4 and 5 interchanged. These are permutations, so all edges are covered once.

At the triple of origins $`(0,0,0)`$ interchange the colours of the first two origins on the six-sets of offsets $`\pm1,\pm3`$. At $`(3,1,2)`$ interchange two colours on the six-sets of offsets $`\pm1,\pm2,\pm4`$. Choose the first two origins again for the first example, the last two for the second. Each swap exchanges the two matchings on the designated sets. For instance the translations at the second triple are $`1,1,-2`$, precisely the required differences there.

The [example check](four_examples.py) verifies the factorizations and obtains regular counts $`(9,9,11)`$ and $`(10,9,10)`$. Neither example can have 30 regular colours or 21 regular colours at two homes **for any root and team division**. Indeed a team with at least eight regular colours gives a 12-set, including the root, closed by at least eight colours. It must therefore appear as a union of alternating cycles for at least $`\binom82=28`$ pairs of colours. Among 741 and 688 distinct 12-sets respectively obtained from pairs, only the original three augmented teams reach 28 pairs. The multiplicities are exactly $`\binom n2`$ for the three displayed regular counts $`n`$, bounding how many colours can close each such set. Thirty regular colours would require at least eight per team. Twenty-one at two homes would require ten at each and eleven at one. The displayed counts rule out both tests.

The [eleven-origin prism test](sectors.md) also misses both examples. In that construction every colour has another at the same triple of origins. There are exactly three colours there by coverage at the root. Their matchings must differ on the four-set and on each six-set, or they would share edges. Two distinct choices on a six-set give a six-cycle since there are no shared edges. Thus each colour must have a partner with cycle lengths $`4,6,6,6,6,6`$. In each example colour 5 has no such partner. This comparison concerns these specific tests only.

## Verification

From [lean/](../../lean/) run

```sh
python3 -IB ../research/wild-number-complete-graphs/four_exceptions.py
python3 -IB ../research/wild-number-complete-graphs/four_audit.py
python3 -IB ../research/wild-number-complete-graphs/four_examples.py
lake env bash ../research/wild-number-complete-graphs/verify_four_exceptions.sh
```

The first [Python program](four_exceptions.py) checks all 31 matching types for two homes and the joint enumeration for three. It checks the prices against the [six lists](WildFourthPrices.lean), the rectangle bounds against the threshold formula, and every one of the 1,995 component costs against the [Lean table](WildFourthStore.lean). The [independent component count](four_audit.py) reads the same table and checks 276 entries with one marked group, 1,386 with two and 333 with three. The [examples](four_examples.py) are separate.

The [Lean script](verify_four_exceptions.sh) restates the conclusions, checks the public theorem axioms and replays the modules with `leanchecker`. It uses kernel reduction on eight blocks of 256 locations. A table hit has to contain the exact key. A miss uses the recurrence itself. The [equality](WildFourthVerified.lean) between lookup and recurrence holds for **every** key. In the recurrence the slot code $`u+10v+100w`$ adds without carries because each team has nine free points. The complement of a selection of rows has the complementary slot counts in the full board. This lets the bit operations ignore subproblems whose slots cannot be filled on both sides.

* For two homes Lean checks [overlap and selection](WildFourthSeed.lean) from the two forbidden-set sizes, the bounds of three per row and column on the second set and the bound of 660 on union closures. [Individual prices](WildFourthCaps.lean) use the [weighted placement calculation](WildFourthMarks.lean). For the next mark we may take a waiting partner, or expose a new edge in as many ways as it has available endpoints in the required team. The [combined bound](WildFourthTwo.lean) uses equal index sums and checks the common upper bound of 995751.
* For three homes Lean checks the [rectangle inequality](WildFourthGrid.lean), including the option of a missing cell in each row. The calculation over 58,758,318 models is external. Its input to [`three_teams`](WildFourthFinish.lean) is the inequality on the sum of the grid bounds and the total price.
* Both conclusions use the same [accounting argument](WildFourthMass.lean) and [repair proof](WildFourthRepair.lean). The derivation from a graph of the data in [`Data`](WildFourthFinish.lean) is written. These include the size and arrangement of the filling sets, recovery of the marking from a partition, and the individual loss bounds from the component recurrence. The correspondence with the [price lists](WildFourthPair.lean) including multiplicity in the first case and with the grids in the second is also written. From these inputs Lean proves the stated counts of partitions, the two wild numbers and the two assertions about exchanges.

## Credit

This is a partial result on [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), listed under #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056). The two seeds, ordinary rows and edge prices start from [Krystian Boruszewski's three-team proof](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams). The count by the component of a distinguished group adapts his [connected matching recurrence](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/one-extra/piece-moments/check.py) and [component calculation](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/forest-sieve.md#connected-components-on-three-to-nine-blocks) to three team counts. See also the [earlier extension at order 21](three-exceptions.md), [the 31-colour bound](three-teams-33.md) and the [three-exception proof](three-exceptions-33.md). The examples use the [prism switches](sectors.md). Clear1nsight used OpenAI Codex for the extension and verification.
