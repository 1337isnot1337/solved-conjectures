# Two exchanges at orders 33 and 34

For every one-factorization on 34 vertices with a prescribed root, either there is a winning layout or the following holds.

* At least **513 layouts per million** have a single failed colour $`c`$ and at least **nine** exchanges that repair it while breaking a single colour. Choose any of these exchanges and call the new failure $`d`$.
* From the resulting layout we can reverse the exchange and then choose from at least **fifteen** second exchanges. The two moves use four distinct points and different pairs of blocks. They leave both $`d`$ and $`c`$ connected, with at most two other colours disconnected.
* At the same centre there are **three repairs with pairwise disjoint sets of new failures**, one of cost one and the other two of cost at most two. The first may be any of the nine. From any of these three neighbours, reversing its exchange and performing either of the others repairs every colour that was failing at the start and keeps $`c`$ connected at the end.

A second test gives **601 centres per million layouts** with at least **seven** cost-one repairs. Any one of these extends to [four repairs with pairwise disjoint failure sets](#four-repairs-with-disjoint-failures). If the cost-one moves all break the same colour, three of the four repairs can be selected on six distinct points. A separate count gives at least **14,438 centres per million** with four repairs of cost at most two and disjoint failure sets, with no cost-one condition.

At **2,037 centres per million** there is a further [alternative](#five-disjoint-repairs-or-three-frequent-sole-failures). Either **five** repairs have disjoint sets of at most two failures each or at least **42** cost-one repairs give at least **798** ordered paths through the centre with three different sole failures and different block pairs.

The calculation here gives a path changing the sole failure twice through three different colours for at most **366** distinct forbidden triples. The [new count](three-colours.md) gives such paths for **every** number of distinct forbidden triples whenever no layout wins, and bounds the numbers of centres, starts and pairs of endpoints. For at most **254** we can keep any three consecutive sole failures distinct on a periodic walk. For at most **203** we can do so for any **four** consecutive failures.

Without any restriction on $`m`$, either at least **471 centres per million layouts** allow the path of three different sole failures with both ends isolating a triple, or there are at least $`10^{14}`$ vertex-disjoint cycles of length at most **62** [with neither side ever reduced to one triple](#exchanges-isolating-a-triple).

These are partial results on [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). The [12 December 2026 coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056) lists orders 33 and 34 under #155. By [root completion](order-39/README.md#reduction-to-triples) they apply to every minimum proper edge colouring of $`K_{33}`$ and $`K_{34}`$, with any specified singleton in the latter case. A win gives 22 wild edges, two on each triple. The new estimates still permit a positive number of failures after the second exchange.

For several families the second exchange can reach a **win**. See the [mixed circle construction](circle-switches.md), the [fixed exchanges with edge prices](switch-prices.md) and the counts with [31 regular colours](three-teams-33.md), [30 regular colours](three-exceptions-33.md), [29 regular colours](four-exceptions-33.md) or [21 at two homes](two-homes-33.md). Their starting partitions need not be eligible in the sense used below.

[Distance exactly two](two-isolated-triples.md) follows whenever **any** winning partition exists. There are then at least **100** distinct starts from which no single exchange wins but two exchanges on four different triples win in either order. Separately, every specified win can be reached from at least 100 starts failing on two isolated triples. The [Lean proof](WildRepairDistance.lean) checks both implications.

A [bound on distinct starts](repair-density.md) holds for every factorization. If there are $`W`$ winning partitions at a fixed root, at least $`\lceil W/440\rceil`$ partitions at that root require exactly two exchanges. For instance, 29 regular colours give at least **117,840,332** such starts. The [Lean proof](WildDensityFinish.lean) also gives stronger bounds when fewer colours close the same four-set through the root.

[Five triangular prisms](prisms.md) give a family with one common failing start and two fixed exchanges on four different triples. Every single exchange fails, and the two prescribed exchanges win in either order. Each intermediate partition has exactly one failure. The [Lean proof](WildPrismRepairs.lean) checks the outcomes for all permitted matchings.

[Alternating six-cycles](six-cycles.md) give another simultaneous repair with the same pattern of failures. The [Lean proof](WildSixRepairs.lean) covers 462 partner maps. Some examples have at most 27 regular colours even if the root and the teams can be changed.

[Changes on three teams](switched-columns.md) can affect **every** matching. The individual matching test guarantees at least 1,188 different wins, with two-exchange paths to each of them. The example with all 33 colours changed is outside both the row-and-split and the near-regular three-team tests, even after relabelling.

[Switching at all five steps](cycle-moves.md) allows the same two exchanges to win for every choice in the family. Every single exchange fails. In one example the numbers of failures are exactly 7 initially, 2 or 5 after one exchange and 0 after both. [Lean excludes any one-switch description of that example](WildCycleExclude.lean), even with a different root and teams.

[Permuting 55 triangular prisms](sectors.md) allows the home to vary on each of six sets in every matching. At most eleven arbitrary triples of origins suffice for the [Lean theorem](WildSectorFinish.lean). It gives the sharp value **22** at both orders and at least **100** failing starts requiring two exchanges. A count using the orthomorphism graph gives over $`3\cdot10^{48}`$ labelled factorizations up to colour names.

## The question about two moves

Partition the 33 ordinary vertices into eleven triples. Keep the root on its own. A colour succeeds when its matching connects the blocks after contraction. A win means every colour succeeds. A layout is eligible ($`E`$) if exactly one colour fails, with exactly two components each containing at least two triples. Its failed cut has a smaller side consisting of $`k`$ triples, $`2\le k\le5`$. A forbidden triple consists of the root mate of a colour and both ends of another edge of that colour. Write $`m`$ for their number after removing duplicates, so $`176\le m\le528`$.

Krystian Boruszewski's [one-failure theorem](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure), [repair count](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/repair-distribution.md), [conditional repairs](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/conditional-repairs.md) and [order-15 swap protection](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/swap-protection) are starting points. [PR #3155](https://github.com/1337isnot1337/solved-conjectures/pull/3155) gave two repairs from the same centre with disjoint sets of at most two new failures each. [PR #3830](https://github.com/1337isnot1337/solved-conjectures/pull/3830) gave many [repairs of cost one](cost-one.md) in the absence of a win. All of those repairs could break the same colour.

[PR #3943](https://github.com/1337isnot1337/solved-conjectures/pull/3943) gave the thirteen-move example, the first two tests below, and the three-colour walk for at most 201 distinct forbidden triples. This continuation sharpens the walk bounds, gives a further alternative using short cycles and extends the sets of compatible repairs.

Here we need a first move and a compatible continuation **at the same centre**. In particular, a sequence alternating between the same two failures does not give three distinct failure colours. We test protection of a chosen colour, simultaneous cost bounds, continuation of paths and the number of distinct colours on moves isolating a triple.

First assume there is no win. We will also give a bound allowing wins. Write $`P`$ for an eligible centre with failed colour $`c`$. Let $`R`$ count the exchanges repairing $`c`$ and $`T`$ the sum of their costs, the numbers of other colours they break. For each $`d\ne c`$, write $`D_d`$ for the number of exchanges across the cut breaking $`d`$, including any that fail to repair $`c`$. Then $`T\le\sum D_d`$. Write $`L`$ for the number of cost-one repairs. As every cost is positive,

```math
L\ge 2R-T.
```

If $`s`$ is a cost-one repair breaking $`d`$, the only failure on $`P_s`$ is $`d`$. Reversing $`s`$ repairs $`d`$ and breaks $`c`$. A repair $`t`$ at $`P`$ preserving $`d`$ completes the two exchanges

```math
P_s \longrightarrow P \longrightarrow P_t .
```

The start of this path is selected along with the centre. There is no claim for an arbitrary starting layout. Distinct exchanges give distinct neighbours since each changed triple retains two points from exactly one of the original blocks.

### Thirteen repairs can all break the same colour

The [example](WildExchangeExample.lean) starts with the [one-cut example from #3155](switch33.md#two-examples). We exchanged colours on alternating cycles and repartitioned the edges of three matchings. The resulting rows give the mates directly, so the search is unnecessary to check the result. Use vertices 0 through 32 in consecutive triples and root 33. The only failure is colour 12, separating the first two triples from the rest. There are 507 distinct forbidden triples.

None of the 495 exchanges wins. Precisely the 162 exchanges across the cut repair colour 12. Their costs have the following distribution.

| Cost | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Exchanges | 13 | 99 | 36 | 10 | 2 | 2 |

**All thirteen cost-one repairs break colour 3.** Thus even the count of thirteen from #3830, taken as a local condition, cannot by itself force two cost-one repairs breaking different colours at this centre. The example has winning layouts, so it says nothing against that earlier global alternative.

Starting at the centre, each of the thirteen has at least eleven winning second moves using four different points and a different block pair. There are 512 such ordered pairs. For example exchange 0 with 18 and then 8 with 19. This path goes from one failure to another and then to a win. It differs from the paths starting at a neighbour in the general result.

## Which sets of points remain disconnected?

A failed support is a nonempty proper **set of points** closed under one matching and forming a union of blocks. Include the singleton root among the blocks. The colour and its support give different information. In the example the same colour fails on all thirteen neighbours, but none of the failed supports of any one neighbour is even a union of blocks on another.

Here is the general reason. If a set $`S`$ is not a union of blocks, **at most one exchange** can turn it into one. Only two triples change, each retaining two points. The two mixed triples would therefore have to exchange their unique minority points. This argument concerns the points in $`S`$, regardless of the colour or the labels of the triples.

Suppose the sole failure at a centre is $`c`$. Take any two different repairs $`s,t`$. A failed support at the first neighbour is closed under some $`d\ne c`$. It cannot already have been a union of blocks at the centre since $`d`$ was connected there. So it cannot be a union of blocks at the second neighbour. The second neighbour also repairs $`c`$. These statements hold for arbitrary repair costs.

This gives the following consequences in the absence of a win.

* At every one of the **468 centres per million** supplied by [#3830](cost-one.md#precise-statement), reverse any of the thirteen cost-one repairs. All twelve others dismantle the original failed support while leaving just one failure. At least **four** change the pair of triples, since at most nine exchanges use a given pair. These paths still allow a return to the original failed colour.
* On **each** of the $`10^{14}`$ disjoint [cycles of length at most 500](cost-one.md#cycles-of-repairs-when-there-is-no-win) from #3830, both preceding failed supports are split at each step. The two neighbours of a vertex on a simple cycle are distinct. This also works when the middle layout has a failure isolating a triple.
* In any of the [eligible subgraphs](cost-one.md#cycles-entirely-within-the-eligible-layouts) of minimum degree $`h`$, one can keep the last $`h`$ failed supports split at every step on a periodic walk. Record one support per vertex, using the component away from the root. Each previously split support rules out at most one move. The current support is split by every repair. Choose the step deterministically from the last $`h`$ vertices, and use the repeating part of the resulting finite-state walk. In particular for a Steiner colouring any **21** consecutive failed supports can be taken distinct, by the [20-core](cost-one.md#steiner-colourings).

## Protecting one colour at cost one

The first test in the [calculation below](#the-tests) gives eligible centres with

```math
\sum_{e\ne c}D_e + D_d < 2R-q \qquad(d\ne c).
```

Thus $`L-D_d\ge q+1`$ for **every** choice of $`d`$. This many cost-one repairs avoid $`d`$. In particular a first repair $`s`$ exists. Apply the guarantee to the colour it breaks. If $`t`$ breaks $`e`$, the successive sole failures are $`d,c,e`$, all different.

| Maximum $`m`$ | $`q`$ | Eligible centres per million layouts, at least | Choices of $`t`$ after choosing $`s`$, at least |
| ---: | ---: | ---: | ---: |
| 366 | 0 | 350 | 1 |
| 333 | 8 | 750 | 9 |
| 301 | 18 | 350 | 19 |
| 207 | 35 | 650 | 36 |
| 176 | 40 | 2,400 | 41 |

At most eight other exchanges use the same two blocks as $`s`$. From the second row on we can therefore change the pair of blocks. In the last two rows the two moves can also use four distinct points, by the count below.

## A common centre for all colourings

The second test gives at least 513 eligible centres per million layouts with the following bounds for all distinct $`d,e`$ different from $`c`$.

```math
T+9\le2R,\qquad T+2D_d+100\le3R,\qquad T+2D_d+2D_e+36\le3R.
```

In particular $`L\ge9`$. For each $`d`$, let $`N_1,N_2`$ count repairs preserving $`d`$ with cost **at most** one and two respectively. Weight each cost by adding two if the repair breaks $`d`$. It then costs at least three unless it is counted in $`N_2`$. Relative to three the possible savings are two for a repair counted in $`N_1`$ and one for a repair of cost exactly two counted in $`N_2`$. Therefore

```math
3R-N_1-N_2\le T+2D_d,\qquad N_1+N_2\ge100,\qquad N_2\ge50 .
```

Choose any cost-one repair $`s`$ and protect its new failure $`d`$. The exchange $`s`$ itself is excluded. Among all other crossing exchanges at most $`(3k-1)+(33-3k-1)=31`$ reuse one of its points. Just four more use the same two blocks while avoiding its points. Hence at least $`50-35=15`$ choices remain. In these two moves at least three blocks change. A single exchange could change only two.

If $`N_1=0`$, all $`N_2\ge100`$ choices have cost two. At most $`9(11-k)+9(k-1)=90`$ crossing exchanges touch either block of $`s`$. At least ten choices therefore use **two entirely different blocks**. Reading any of the corresponding paths backwards repairs two simultaneous failures, passes through the sole failure $`c`$ and ends with the sole failure $`d`$. All originally failed colours are then connected.

### Three repairs with disjoint failures

Keep the same $`s,d`$. The last cost bound gives

```math
N_1+N_2\ge36+2D_e\qquad(e\ne c,d).
```

Choose a **cheapest** repair $`t`$ preserving $`d`$. There are two possibilities.

* If $`t`$ breaks just $`e`$, excluding the repairs that break $`e`$ reduces the sum $`N_1+N_2`$ by at most $`2D_e`$. At least **18** repairs of cost at most two preserve both $`d`$ and $`e`$.
* If $`t`$ breaks $`e,f`$, then $`N_1=0`$. Averaging the bounds with $`e`$ and $`f`$ gives $`N_2\ge36+D_e+D_f`$. At least **36** repairs of cost two preserve $`d,e,f`$. In this case we may choose $`t`$ disjoint from both blocks of $`s`$, then a third repair avoiding the points and block pair of $`s`$.

Taking any of these third repairs gives the three neighbours in the statement. Positive costs ensure that the neighbours are distinct. The cheapest choice used here need not be one of the fifteen continuations on disjoint points.

### Allowing wins

In fact let $`w`$ be the proportion of wins and $`p`$ the proportion of eligible centres satisfying the three cost bounds and having **no** winning repair. Then

```math
497w+p\ge\frac{513}{10^6}.
```

Thus even if there are wins, whenever they account for at most one layout per million, the same conclusions about the three repairs and two exchanges hold on at least **16 centres per million**.

Indeed the [starting estimate](cost-one.md#coarsenings-of-the-components) holds for twice the proportion of wins plus the proportion of eligible centres. Test 2 gives its three inequalities without any assumption on costs being positive. Subtract the mass of eligible centres failing the test as below. This gives $`2w`$ plus the proportion of passing centres at least $`513/10^6`$. There are at most $`9\binom{11}2=495`$ centres one exchange from any particular win. Discard these neighbours for every win. All costs at the remaining centres are positive, as required.

## Four repairs with disjoint failures

Test 6 below supplies **601 centres per million** with at least **seven** cost-one moves. The argument for the first two moves applies there too. From any chosen cost-one neighbour there are at least fifteen continuations after reversal with four different points and different block pairs. At these centres four neighbours can be chosen with disjoint sets of failures. All four have cost at most two and the first can be any of the cost-one repairs. In particular one of the four repairs preserves any **three** other colours specified after seeing the centre.

### Greedy extension

Let $`A`$ be a set of remaining repairs, $`f(t)`$ the set of colours broken by $`t`$, and $`h_d(A)`$ the number of times $`d`$ occurs among these sets. For a cap $`u`$, write

```math
J(A)=\sum_{t\in A}(3-|f(t)|)-2\sum_d(h_d(A)-u)_+ .
```

If $`J(A)>0`$ a cheapest repair in $`A`$ has cost $`r=1`$ or $`2`$. Choose any such cheapest repair and remove every move meeting its failure set, including the chosen move. The loss in the first sum is at most $`(3-r)\sum_{d\in f(t)} h_d(A)`$. All the excesses on those $`r`$ colours disappear. Since $`3-r\le2`$ and $`r(3-r)=2`$, the net loss is at most $`2u`$. Thus $`J(A)>2nu`$ permits $`n+1`$ choices with disjoint failure sets.

For the full set of repairs, test 6 gives $`J>6u`$ together with the cost-one moves. Test 7 removes the cost-one requirement. With the same four caps in all three rows of the following table, it gives $`J>2(n-1)u`$ and thus **up to six repairs** of cost at most two with pairwise disjoint failure sets.

| Maximum $`m`$ | Number $`n`$ of repairs | Centres per million layouts, at least |
| ---: | ---: | ---: |
| 528 | 4 | 14,438 |
| 430 | 5 | 95 |
| 308 | 6 | 42 |

### Five disjoint repairs or three frequent sole failures

The same test gives the following alternative **at each of at least 2,037 centres per million layouts**, without restricting $`m`$ and still assuming no win.

1. Five repairs of cost at most two have pairwise disjoint failure sets.
2. At least **42** repairs have cost one. At least **three different colours** occur as sole failures at least **eight times each**. After excluding any one colour at least **27** of the cost-one moves remain. After excluding any two, at least **12** remain.

In the second outcome, start at **any** cost-one neighbour. Return to the centre and choose one of the 27 moves avoiding the initial failure colour. Thus every resulting path has three different successive sole failures. At most eight of the 27 choices reuse the pair of blocks of the first move. This gives at least $`42\cdot19=798`$ ordered two-exchange paths through that centre with different block pairs. The count allows a point to be used twice.

To prove the alternative use $`J>29u/4`$ and $`u\ge15`$. Delete the moves of cost at least three and then, whenever a colour occurs more than $`u`$ times, delete one move containing it. Each deletion in this second stage costs at most two units in the first sum and eliminates at least one unit of excess. Thus for the remaining set $`A`$,

```math
 W=|A|+\#\{\text{cost-one moves in }A\}>29u/4.
```

Let $`m_d`$ count the singletons of colour $`d`$ in $`A`$ and let $`k`$ be the maximum number of moves with disjoint failure sets. Then

```math
 2W\le3uk+\sum_d(2m_d-u)_+ .
```

Indeed, if $`m_d>0`$, remove all moves containing $`d`$. The new maximum is at most $`k-1`$ since we may add a singleton of colour $`d`$ to every remaining packing. The loss in $`2W`$ is at most $`2(u+m_d)\le3u+(2m_d-u)_+`$. All the other singleton counts stay fixed.

With just cost-two moves, draw an edge between the two colours of each move. Parallel edges count separately. The required bound follows from [Shannon’s edge-colouring theorem](https://doi.org/10.1002/sapm1949281148). Here is the direct matching argument used in Lean. Fix a maximum matching. The unmatched vertices form an independent set. For each matched edge $`xy`$, at most $`u`$ edges go from $`x,y`$ to unmatched vertices. If only one end has such edges this follows from the degree bound. If both do, all these edges must go to the **same** unmatched vertex, since two different targets would allow us to replace $`xy`$ by two edges. Again the degree bound gives at most $`u`$. Sum the degrees of the matched vertices and count edges to unmatched vertices a second time. This gives twice the number of edges and costs at most $`3u`$ per matched edge.

If $`k\le4`$, the sum of excesses in the inequality exceeds $`5u/2`$. Each is at most $`u`$, so at least three are positive. Each corresponding colour occurs more than $`u/2`$ times as a singleton. Twice the total number of singletons is greater than $`5u/2+3u`$. The singleton count thus exceeds $`11u/4`$. After excluding one or two colours it still exceeds $`7u/4`$ or $`3u/4`$, respectively. These imply the stated numbers since $`u\ge15`$.

In fact **at least 135 ordered paths use four distinct points**, keeping the different block pairs. Use the same grid as below. Fix one of the three frequent colours. Let $`S`$ consist of the $`\ge8`$ moves with this sole failure and $`B`$ of the other $`\ge27`$ cost-one moves. Then $`|S|+|B|\ge42`$. A move excludes its row and column and the four additional cells using the same pair of blocks.

* Pick two moves in $`S`$ in different rows and different columns, if possible. At most ten cells are excluded by both, the two common cells of their crosses and at most eight more. The two moves therefore give at least $`27-10=17`$ ordered pairs ending in $`B`$. Remove the two moves and repeat up to three times.
* If we stop after $`j<3`$ such steps, the remaining $`8-2j`$ or more moves are in a single row or column. This line has length at most 27. Thus at least $`42-2j-27\ge11`$ moves of $`B`$ are off the line. Each excludes at most three cells on the line, since all excluded cells there share one triple in the varying coordinate. In all there are at least $`17j+11(5-2j)\ge45`$ ordered pairs. Three completed steps already give 51.

The first moves for the three colours are disjoint groups, so these counts add.

### Three moves on six points

Stay at a centre from test 6. If there are cost-one moves with different new failures then there is already a path with three successive distinct sole failures. Suppose instead all the cost-one moves, forming a set $`S`$, break the same colour $`d`$.

Take the set $`B`$ of repairs of cost at most two preserving $`d`$. Each has cost two and $`|B|\ge100`$. For any $`t\in B`$ there are at least **51** moves $`v\in B`$ with $`f(v)`$ disjoint from $`f(t)`$. Indeed the [argument for the third move](#three-repairs-with-disjoint-failures) applies with 51 in place of 36.

For at least **78** choices of $`t\in B`$ we can select such a $`v`$ and a move $`s\in S`$ with **six distinct points** in $`s,t,v`$. All three are repairs at the same centre. To go between any two of their neighbours, undo one and perform the other. In particular we can start at a layout with two failures, pass through the sole failure $`c`$ and finish with two different failures, using four distinct points. The three chosen moves also extend to a fourth with disjoint failures by the greedy argument. After $`s`$ all remaining costs are at least two, so $`t`$ and then $`v`$ are cheapest. There is no restriction on points for that fourth move.

To see the six-point claim, view crossings as cells of a grid with $`3k`$ rows and $`33-3k`$ columns. Write $`H(t)`$ for the union of the row and column through $`t`$, including $`t`$. It has 32 cells. Two distinct cells have either just two cells in common between their sets $`H`$, or a full row or column of size at most 27.

* Discard from $`B`$ the moves $`t`$ with $`|S\setminus H(t)|\le1`$. For two different discarded moves the intersection of their sets $`H`$ contains at least five elements of $`S`$. Thus the discarded moves pairwise share a row or column. If there are at least two, all of them lie in this intersection for any such pair. At most $`27-5=22`$ moves were discarded, leaving at least 78.
* Fix a remaining $`t`$ and set $`A=S\setminus H(t)`$. Let $`U`$ be the set of at least 51 compatible choices of $`v`$ above. If no triple as required exists, every $`v\in U`$ outside $`H(t)`$ belongs to $`H(s)`$ for **every** $`s\in A`$. There are at least $`51-32>2`$ such cells. Consequently any two different cells of $`A`$ share a line. Take two of them. The intersection of their sets $`H`$ contains all of $`A`$ and is a single line meeting $`H(t)`$.
* The union of that line and $`H(t)`$ therefore contains $`S`$, $`U`$ and $`t`$. These are disjoint and require at least $`7+51+1=59`$ cells. The union has at most $`27+32-1=58`$. This contradiction proves the claim.

## Keeping the choice available

Consider the graph on eligible layouts. An edge is a cost-one repair between two such layouts. This is symmetric by reversal. Each vertex is labelled by its sole failed colour. Let $`l(P)`$ denote the degree in this graph. Under the assumption of no win we obtain the following periodic walks.

| Maximum $`m`$ | Earlier labels to avoid, $`h`$ | Choices after the exclusions, at least $`b`$ | Consecutive distinct failure colours |
| ---: | ---: | ---: | ---: |
| 254 | 1 | 1 | 3 |
| 221 | 1 | 10 | 3 |
| 208 | 1 | 13 | 3 |
| 193 | 1 | 16 | 3 |
| 203 | 2 | 1 | 4 |
| 192 | 2 | 5 | 4 |
| 178 | 2 | 10 | 4 |

In each row there is a nonempty subgraph offering at least $`b`$ choices at every vertex **after** banning any $`h`$ labels. At each step ban the labels of the preceding $`h`$ vertices. The next label also differs from the current one because an exchange repairs the failed colour. When $`b`$ is at least ten we can also avoid the most recent pair of blocks. Repeat a state consisting of the last $`h+1`$ vertices and take the resulting periodic walk. It need not be a simple cycle.

### Which moves leave the graph?

A newly failed colour has exactly two components since adding an edge between the exchanged positions restores connectivity. Its smaller side may contain just one triple. Such an isolated triple must contain the root mate and a whole edge of the colour by parity. For $`d\ne c`$, write $`r_d`$ for the number of crossings breaking $`d`$ by isolating a triple and $`A_d=D_d-r_d`$ for the other damaging crossings. At most $`A_d`$ neighbours have label $`d`$. With a cap $`u`$ depending on the cut size, put

```math
B_h(P)=hu+\sum_{d\ne c}(A_d-u)_+.
```

This bounds the total number of neighbours carrying any of $`h`$ specified labels.

The earlier [periodic walk estimate in #3943](https://github.com/1337isnot1337/solved-conjectures/pull/3943) subtracted a bound for all moves leaving the graph. Here we incorporate the loss into the charges. An isolation of a multiply labelled triple breaks **every** colour labelling the triple. If the exchange repairs $`c`$, none of those labels can be $`c`$.

Give each new failure the following weight.

| Failure | Weight |
| --- | ---: |
| No isolated triple | 1 |
| Isolated triple with one label | 2 |
| Isolated triple with two labels | 1 |
| Isolated triple with three labels | $`2/3`$ |

Each repair has weight at least two except for the $`l(P)`$ internal moves, which have weight one. Indeed a triply labelled isolation contributes three times $`2/3`$, and any doubly labelled isolation contributes twice one. Let $`s_d,t_d`$ count isolations by $`d`$ on **repairs** with one and two labels respectively. Before the correction the weight $`D_d-r_d/3`$ over all crossings counts every isolation with weight $`2/3`$. Hence

```math
2R-l(P)\le \sum_{d\ne c}\left(D_d-\frac{r_d}{3}+\frac{4s_d+t_d}{3}\right).
```

### Bounding the extra charge

Tests 3 and 5 below use $`h=1,2`$ respectively. Put $`\alpha=78,100`$ respectively. At each cut size set

```math
v_d=D_d-r_d/3+2(A_d-u)_+,\qquad V_d=v_d+(4s_d+t_d)/3,\qquad \sigma=\alpha+2hu .
```

Thus the [total charge below](#the-tests) satisfies $`F\ge\alpha+2B_h(P)-l(P)`$. The base charge at $`v_d`$ is bounded on layouts avoiding forbidden triples as before. To bound its increase, put $`f(x)=(x-Q\cdot Z_d)_+`$. For $`r_d>0`$, by convexity,

```math
f(V_d)-f(v_d)
\le (s_d+t_d/4)\,
   \frac{f(v_d+4r_d/3)-f(v_d)}{r_d}.
```

For zero isolations take zero increase. Use the [marked edge count from #3830](cost-one.md#counting-the-increase) with the displayed quotient in place of its $`\lambda`$. The new quotient still depends only on the matching on positions and the cut. It is at most $`4/3`$. The scale $`72\cdot840`$ still works since $`r_d\le8`$. Upper-bound the increase without imposing avoidance.

For a singly labelled triple with label $`d`$ the earlier count gives the three groups of possible failed colours $`c\ne d`$ of sizes 28, 2 and 2. They have neither the root mate nor a pair in the triple, only the root mate, or only a pair, respectively. For a doubly labelled triple **omit the other label** since the move must repair $`c`$. Of the remaining colours, 29 have neither feature, one has only the root mate and one has only a pair. The three maxima over alternating cycle lists in the earlier count therefore give a bound at most $`29/28`$ times the single-label bound for either incidence, before multiplying by $`1/4`$.

With $`n_j`$ triples of multiplicity $`j`$, the increase is thus bounded using a factor

```math
\frac{29}{28}\left(n_1+\frac{2n_2}{4}\right)
=\frac{29}{28}\frac{3m-528}{2}
```

times that single-label bound. The equality follows by counting triples and labels.

### Pruning

Let $`N`$ be the number of layouts, $`e=\Pr(E)`$ and $`C_m`$ the upper bound on the expected total charge on eligible layouts, including the increase. The checker verifies

```math
\big(\alpha-2(b-1)\big) B_m>C_m
```

in each row, where $`B_m\le e`$ is the [starting estimate](cost-one.md#coarsenings-of-the-components). The coefficient of $`B_m`$ is positive. Summing the pointwise inequality for $`F`$ gives

```math
\sum_{P\in E}l(P)\ge 2\sum_{P\in E}B_h(P)+N(\alpha e-C_m)
>2\sum_{P\in E}(B_h(P)+b-1).
```

Successively delete vertices of current degree at most $`B_h(P)+b-1`$. Emptying the graph would count every edge once, contradicting the strict inequality. In the remaining subgraph deleting neighbours of any $`h`$ labels still leaves at least $`b`$ choices.

## Exchanges isolating a triple

For **all** $`176\le m\le528`$, still assuming no win, one can choose between a change of sole failure twice and a large supply of short cycles **entirely within** $`E`$. More precisely, each row gives an alternative. Either at least the indicated proportion of all layouts are eligible centres with $`t+1`$ cost-one repairs whose new failures have **different colours** and each isolate a triple with the root, or there are at least $`10^{14}`$ vertex-disjoint cycles in $`E`$ of at most the indicated length.

| $`t`$ | Centres per million | Length | Degree threshold $`a`$ |
| ---: | ---: | ---: | ---: |
| 1 | 471 | 62 | 6 |
| 2 | 239 | 188 | $`8/3`$ |

In the first alternative, go from one of the $`t+1`$ neighbours back to the centre and out to a different one. This gives three different sole failures. In the first row's cycle alternative there is also a nonempty subgraph of minimum degree **four**. If there is no path of three different sole failures anywhere, each connected component containing an edge in $`E`$ must alternate just two colours, so all those cycles are even. Indeed at each vertex its neighbours must all have the same label.

For the proof let $`D_E=\sum_{P\in E}l(P)`$ be the degree sum inside $`E`$, and $`j(P)`$ the number of distinct new failure colours on cost-one moves leading to $`J`$, the layouts with one failed colour consisting of two components, one a single triple with the root. Let $`r_d`$ count all the damaging crossings for colour $`d`$ that isolate such a triple, as in [the earlier cycle bound](cost-one.md#counting-the-increase). Charge four per distinct colour, plus the excess over four for individual colours. Then

```math
L\le l(P)+4j(P)+\sum_{d\ne c}(r_d-4)_+ .
```

In test 4 below add $`(r_d-4)_+`$ to $`D_d`$ in the score. It follows that

```math
F\ge\sigma_k-l(P)-4j(P)\ge\tau_k-l(P)-4(j(P)-t)_+,\qquad
\tau_k=\sigma_k-4t.
```

Take $`\tau=\min_k\tau_k`$ and let $`C_{mk}`$ bound the expected total charge for this cut size, in unscaled units per layout. Divide by $`\tau_k`$ and sum. Since both contributions from $`l(P)`$ and the excess label count are nonnegative, we have

```math
\frac{D_E+4\sum_{P\in E}(j(P)-t)_+}{N}
\ge \tau\left(e-\sum_k\frac{C_{mk}}{\tau_k}\right).
```

Write $`p`$ for the table's proportion (the second column divided by a million) and $`b`$ for its length. The checker verifies $`\tau>a`$ and

```math
(\tau-a)B_m-\tau\sum_k\frac{C_{mk}}{\tau_k}
>4(32-t)p+\frac{540 b\cdot10^{14}}N.
```

If fewer than $`pN`$ centres have $`j(P)>t`$, use $`j(P)\le32`$ and $`e\ge B_m`$. The result gives $`D_E>a|E|+540 b\cdot10^{14}`$. Each vertex has at most 270 neighbours since a repair crosses its failed cut. Removing the vertices of fewer than $`10^{14}`$ cycles of length at most $`b`$ thus leaves a graph with mean degree greater than $`a`$.

Here is an integer form of the [non-returning walk argument in #3830](cost-one.md#cycles-of-repairs-when-there-is-no-win), following [Alon, Hoory and Linial](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf#page=2). Delete vertices of degree at most one. This preserves the strict mean-degree inequality and leaves a nonempty graph. Write $`v`$ for its order, $`d_x`$ for the remaining degrees and $`D=\sum_x d_x`$.

Let $`f_n(x,y)`$ be the number of walks starting with the directed edge $`xy`$ and continuing for $`n`$ further steps without immediate reversal. Write $`P_n=\prod_{xy} f_n(x,y)`$ over directed edges. At a vertex $`x`$ of degree $`d`$, multiply

```math
f_{n+1}(y,x)=\sum_{z\sim x,\ z\ne y} f_n(x,z)
```

over $`y\sim x`$. By AM-GM each sum is at least $`d-1`$ times the geometric mean of its summands. Each outgoing count appears in $`d-1`$ of the means. Thus $`P_{n+1}\ge H P_n`$ with $`H=\prod_x(d_x-1)^{d_x}`$, so $`P_n\ge H^n`$.

* In row one use $`(d-1)^d\ge 5^d(7/2)^{d-6}`$. Check $`2\le d\le18`$ directly and use $`d-1\ge35/2`$ thereafter. Thus $`H\ge5^D`$ since $`D\ge6v`$. Take $`n=30`$, so $`5^n>N`$.
* In row two use $`(d-1)^d\ge8^d/2^6`$ by checking through degree eight. Thus $`H^4\ge8^D`$ since $`3D\ge8v`$. Take $`n=93`$, so $`8^n>N^4`$.

In each case $`P_n>N^D`$. Without a cycle of length at most $`2(n+1)`$, the walks would be simple paths unique for their ordered endpoints. Each initial edge would give at most $`v\le N`$ paths, a contradiction. Thus we can always choose the next cycle. Different cycles can use different pairs of failure colours when there is no path of three different sole failures.

## The tests

Use the [crossing enumeration](repair.md#what-can-these-exchanges-break) and its notation. In particular $`Z_d`$ records the constant one, the position of the root mate, the numbers of loops on the two sides and the number of edges between distinct triples on the smaller side. The sum $`M`$ of these vectors over $`d\ne c`$ is determined by the two loop counts of $`c`$. The correction $`b(R)`$ below is separate from the number $`b`$ of choices in a walk.

For a price vector $`Q`$, real threshold $`\sigma`$, cap $`u`$, multiplier $`w`$ and correction $`b(R)`$ use

```math
\begin{aligned}
V_d &= D_d+w(D_d-u)_+,
\\ F_d &= (V_d-Q\cdot Z_d)_+\qquad(d\ne c),
\\ F_c &= (\sigma+Q\cdot M-2R+b(R))_+.
\end{aligned}
```

All parameters are given in [two-exchange.h](two-exchange.h) and the original [All rows](repair.cpp). Price entries and thresholds are stored multiplied by 72. Caps and all exchange counts are unscaled. With $`F=\sum F_d`$, the positive parts imply

```math
F\ge\sigma+\sum_{d\ne c}V_d-2R+b(R).
```

The [marked-block calculation](cost-one.md#which-charges-can-be-discarded) uses only nonnegativity of the charges and their dependence on the matching on positions and on the sides. Both conditions still hold. In particular the charge for $`c`$ uses the same exact bridge-end counts on the two connected sides. This gives an upper bound on the expected charge contributed by eligible centres of each cut size, by summing over all labelled supports and retaining the same avoidance deductions. Each eligible centre occurs with its unique failed cut.

1. In test 1 take $`w=1`$, $`b=0`$ and $`s_k=\sigma-u`$. For any $`d`$, $`D_d\le u+\sum_{e\ne c}(D_e-u)_+`$. Hence $`F\lt s_k-q`$ gives the first test's strict inequality.
2. In test 2 take $`w=2`$, $`s_k=\sigma`$, $`q=8`$ and $`b=(\max(100+2u,36+4u)-9-R)_+`$. If $`F\lt s_k-q`$, dropping both corrections gives $`T\lt2R-8`$. Keeping the correction for one colour and using $`b\ge100+2u-9-R`$ gives $`T+2D_d\lt3R-99`$. Keeping both $`d,e`$ terms and using $`b\ge36+4u-9-R`$ gives $`T+2D_d+2D_e\lt3R-35`$. All the costs are integers.
3. In test 3 use $`b=0`$ and [the weights for a periodic walk](#bounding-the-extra-charge) with $`h=1`$ in place of the first line. This subtracts a third of each isolation before adding the increase for singly and doubly labelled triples. The cap applies to $`A_d`$.
4. In test 4 use the original All prices, $`b=0`$ and $`V_d=D_d+(r_d-4)_+`$ in place of the first line of the display. The subtraction of [the crossing counts](repair.md#what-can-these-exchanges-break) gives $`r_d`$ since every damaging crossing creates exactly two components. Use the same marked-block calculation as in test 2 to bound $`C_{mk}`$.
5. Test 5 uses the same formula as test 3, with $`h=2`$ and the corresponding prices.
6. In test 6 take $`w=2`$, $`s_k=\sigma`$, $`q=6`$ and $`b=(\max(100+2u,1+6u)-7-R)_+`$. The caps are $`25,31,36,38`$, so $`1+6u\ge51+4u`$. As in test 2, $`F\lt s_k-q`$ gives at least seven cost-one moves and the two protection bounds with 100 and 51. Also $`J\ge3R-\sum V_d>6u`$ since $`h_d\le D_d`$ and the quantities on the left of the strict inequality are integers.
7. In test 7 take $`w=2`$, $`b=-R`$, $`s_k=\sigma-2(n-1)u`$ and $`q=0`$, with $`n=4,5,6`$. The four caps are $`15,20,24,25`$. The enumeration prints the normalization for $`n=5`$. Adjust it by $`2(5-n)u`$ in unscaled units. For the alternative using a maximum matching, subtract $`29u/4`$ from the raw threshold, or add $`3u/4`$ to the printed one. This tests $`J>29u/4`$. All charges remain nonnegative. With the integer values of $`n`$, $`F\lt s_k`$ gives $`J\ge3R-\sum V_d>2(n-1)u`$.

For tests 1, 2, 6 and 7 divide the expected charge bound at size $`k`$ by $`s_k-q>0`$ and sum over $`k`$. Subtracting this from $`B_m`$ lower-bounds twice the proportion of wins plus the proportion of eligible centres passing the test. For tests 3 and 5 divide by $`\alpha`$ instead. This gives $`C_m/\alpha`$ after summing and including the increase.

### Bounds for disjoint partners

In the [two-term calculation](cost-one.md#two-terms-of-inclusion-and-exclusion) fix the matching being charged. Work on the larger side of $`y=33-3k`$ points. A triple of type $`t=(r,b,\ell,f)`$ has $`r`$ root mates, $`b`$ cross endpoints, $`\ell`$ whole internal pairs and $`f`$ single ends of internal pairs. Here $`b`$ counts points, independently of the score correction above. Write $`n_b,n_i`$ for the numbers of cross endpoints and internal pairs.

Remove the forced triples consisting of the root mate together with a whole internal pair, if the root mate is on this side. For a pair containing this mate, or a whole internal pair, at most **two** remaining forbidden triples contain that pair. Indeed one of its three labels uses the matching being charged, so that label was removed or uses a point outside the side. Thus at most $`y-1`$ remaining triples contain the mate, by counting pairs through it. At most $`2n_i`$ contain a whole pair.

For a given triple of type $`t`$, refine the upper bounds on its disjoint partners of type $`u=(r',b',\ell',f')`$. Use each of these limits alongside the original type capacity.

* If $`r'=1`$, there are no partners when $`r=1`$. Otherwise there are at most $`y-4`$, by counting pairs through the mate on the remaining $`y-3`$ points. When $`b'\gt0`$ there are at most $`2(n_b-b)/b'`$ by counting the pairs with cross endpoints.
* If $`\ell'=1`$, there are at most $`2(n_i-\ell-f)`$, since $`\ell+f`$ internal pairs are unavailable.
* If $`b'\ge2`$, at most $`3\binom{n_b-b}2/\binom{b'}2`$ are possible by counting cross-endpoint pairs.
* Each of the $`f`$ available matching partners belongs to at most $`\lfloor3(y-4)/2\rfloor`$ disjoint triples, again using only the remaining points. This bounds the fee for links. When subtracting the forced triples that meet the first triple, their exact number is all of them if $`r=1`$, and $`\ell+f`$ otherwise if the mate is present.

Finally let $`L`$ be an upper bound on $`528-m`$. Through each point at least $`48-3(33-y)=3(y-17)`$ labels lie entirely on this side. Over three points, the sum of the losses when passing from labels to distinct triples is at most $`L+6`$. A forbidden triple meeting these points in $`j`$ places contributes at most $`1+\binom j2`$ times its multiplicity excess. The constant terms sum to at most $`L`$ and the three pairs each carry at most two excess labels. Thus use

```math
\max\{3(y-17),\,9(y-17)-L-6\}
```

in place of $`3(y-17)`$ in the disjoint-partner limit. In tests 2, 4, 6 and 7, starting at $`m=464`$, use $`L=528-a`$ on each interval starting at a multiple $`a`$ of eight through 520, including 528 in the last interval. Elsewhere use 352. The same nonnegative fees from [cost-one.prices](cost-one.prices) are checked against the new one- and two-block counts in each test.

## Verification

From this directory run the seven exact calculations with Bash, Python 3.8 or later and a C++17 compiler supporting 128-bit integers.

```sh
set -euo pipefail
work=$(mktemp -d)
for test in 1 2 3 4 5 6 7; do
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -DTWO_EXCHANGE="$test" cost-one.cpp -o "$work/check"
    "$work/check" | python3 -I -B two-exchange.py
done
python3 -I -B two-exchange-example.py
```

[The driver](two-exchange.py) recomputes the bounds for every integer $`m`$ between 176 and 528, using integer arithmetic and exact fractions. The new price choices came from numerical optimization. The proof requires only their checked inequalities.

[The example checker](two-exchange-example.py) reads the packed palette and uses the graph traversal from [switch33.py](switch33.py) to verify the counts, including all 512 winning paths with the stated restrictions.

The Lean modules use the existing [factorization definition](WildFourDefs.lean). They cover [the cost bounds](WildExchangeBudget.lean), [choosing the third repair](WildExchangeChoices.lean), [counts of overlapping moves](WildExchangePositions.lean), [the two exchanges on actual layouts](WildTwoExchanges.lean), [the finite counting implication](WildExchangeMass.lean), [the simultaneous score](WildExchangeScore.lean) and [the pruning argument](WildExchangeCore.lean). From the repository's `lean/` directory run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_two_exchanges.sh
```

For the [explicit example](WildExchangeExample.lean) the [cut test](WildExchangeCuts.lean) represents all 4,096 subsets of the blocks, including the root block, as bits of a natural number. Each port marks the cuts that its edge leaves. A missing nontrivial bit is equivalent to failure in the layout definition. The Lean proof checks the factorization and the sole initial failure, rules out every one-exchange win and verifies thirteen cost-one moves with the same new failure and a winning continuation for each. It checks two distinct failed colours for each remaining crossing move. The checks use kernel reduction. Python additionally checks the full histogram.

The theorem `paths_count` verifies the lower bound of eleven and the sum of 512. For each first exchange, list the separate second exchanges in increasing order of their two block numbers. For a batch of second exchanges concatenate 4,096 bits per exchange. The column for a point gives its membership in each cut after each exchange. For a matching edge the exclusive-or of the columns at its ends marks the cuts it crosses. Take the union over edges. The theorem `winning_spec` proves that filtering with these tests gives exactly the winning exchanges. The calculation splits the list by the first block of the second exchange to control kernel memory.

The theorem `periodic` constructs the periodic walk from the surviving choices. For the alternative involving isolated triples, `isolated_score` proves the charge implication, `isolated_core` proves the pruning criterion and `remove_vertices` bounds the degree lost in repeated deletions.

Both rows use [integer AM-GM](WildExchangeProduct.lean) and [counts of simple paths](WildExchangeCycles.lean). The theorem `isolate_or_pack` takes the lower bounds of 64,068 and 45,687 millionths on the normalized degree surpluses in the respective rows, as supplied by test 4. It proves both alternatives from these inputs and the vertex and degree caps. [CSLib Frontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Combinatorics/SimpleGraph/IrregularMooreBound.html) formalizes the general irregular Moore bound using entropy. Here the integer estimates use the degrees individually, including the stronger factor $`8^{1/4}>5/3`$ in the second row. The proofs use the pinned Mathlib and need no external Lean library.

The theorem `centres_of_mass` takes the aggregate estimate on the sum of normalized scores as a hypothesis. It includes the count of neighbours of wins. The theorem `three_repairs` gives the disjointness and the 18 or 36 choices from any specified cost-one move. The labels of the positions distinguish permutations within and among triples. Every unlabelled layout has the same number of these labellings, so a proportion bound transfers unchanged.

[The support proof](WildExchangeSupports.lean) covers `support_unique`, `break_support` and the count when thirteen choices are given. [The greedy proof](WildExchangeGreedy.lean) gives the extensions from tests 6 and 7. [The matching proof](WildExchangeMatching.lean) proves the alternative from the score threshold in `five_or_many`. [The grid argument](WildExchangePoints.lean) proves `six_points` with the 78 choices, assuming the cost bounds at a centre. The same file proves `point_pairs`, the lower bound of 45 per frequent colour in the matching alternative.

[The transfer](WildExchangeLift.lean) constructs a one-factorization from a proper colouring of the original graph and 22 edges from a layout. The theorems `order33` and `order34` identify exactly which colours meet every nontrivial cut together with those edges. They also give the matching lower bound when there is a win. The enumeration of crossing graphs and the avoidance and price calculations remain written or computer-assisted parts of the proof. Clear1nsight used OpenAI Codex to develop the argument and verification.
