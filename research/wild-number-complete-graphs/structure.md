# Four starts at 44 and avoidance of a prescribed vertex

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In every one-factorization of $`K_{16}`$, fix any root $`z`$. At least **four distinct six-sets** of ordinary vertices have no tripled colour together with the root and admit a legal split of score at most **44**. For every prescribed ordinary vertex $`p`$, some such six-set avoids $`p`$. Also, **any two vertices** of the factorization lie together in at least **eight rainbow five-sets**. The last assertion has a counting proof independent of the score searches.

Use [Boruszewski's endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md). A colour occurring twice on the seven points is a double. Each of the $`h`$ doubles touching the root forbids the split putting its other three vertices together. On any remaining split into triples, the score is $`36+h+3j`$, where $`j`$ counts the other doubles meeting each side twice. Call the six-set **good** when it satisfies the theorem's score and no-triple conditions. This improves the [guarantee of one good six-set](exchanges44.md). Completion at order 15 of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) remains open.

## Rainbow sets with a vertex excluded

Write $`w(a,b,c)`$ for the number of colours pairing the root with one of $`a,b,c`$ and pairing the other two together. This is symmetric and zero for repeated arguments. For any two distinct ordinary vertices $`a,b`$,

```math
\sum_c w(a,b,c)=3.
```

Indeed each of the three edges on $`z,a,b`$ gives one mate of the remaining point. Let $`L(a,b)`$ be the support of this sum.

If $`w(a,b,c)=0`$, the four-set $`z,a,b,c`$ is rainbow. Its twelve exterior points receive twelve marks in total, one for every colour repeated upon adjoining the point. Each of the six internal colours sends its two uncovered vertices outside. At point $`x`$, at least $`w(a,b,x)+w(a,c,x)`$ marks occur. These are distinct occurrences because the two different four-sets cannot be the same double. Whenever a point receives at least two marks, some point receives none and makes a rainbow five-set. This uses [Boruszewski's rainbow extension count](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/five.md).

**Claim.** For any prescribed $`p`$ there is a rainbow five-set containing the root but missing $`p`$, on which adding $`p`$ repeats a colour.

Suppose otherwise. On the fourteen ordinary points other than $`p`$, join $`a,b`$ when $`p\in L(a,b)`$. Whenever a rainbow four-set containing the root but missing $`p`$ contains such an edge, **each** exterior point receives exactly one mark. Indeed $`p`$ receives a mark, and any unmarked point would give the claim.

For an edge $`ab`$, choose $`c`$ outside $`L(a,b)`$ and distinct from $`a,b,p`$. The preceding equality implies $`w(a,b,x)\le1`$ for every $`x`$. Thus the graph is simple cubic, with neighbours $`L(a,p)`$ at $`a`$. In fact $`|L(a,b)|=3`$ for every pair. For a nonedge, either $`L(a,b)`$ contains all three neighbours of $`a`$, or a missing neighbour supplies $`c`$ for the same argument.

Take an edge $`ab`$ and $`c\in L(a,b)`$ different from $`p`$. Then
```math
L(a,c)\subseteq \{b\}\cup(L(a,b)\setminus\{c\}).
```
Otherwise some $`d`$ outside the right side gives a rainbow $`z,a,b,d`$ receiving two marks at $`c`$, from $`w(a,b,c)`$ and $`w(a,d,c)`$. Both sides have size three, hence $`p\in L(a,c)`$. The two points of $`L(a,b)`$ other than $`p`$ are therefore the two other neighbours of $`a`$, and likewise of $`b`$. Adjacent vertices have identical closed neighbourhoods. The graph would be a union of four-cliques on fourteen vertices, impossible.

Call the root and five ordinary vertices a **core**. A core is **productive** if no colour triples there and at most two double. To obtain a productive core avoiding $`p`$, take the five-set from the claim. Its five absent colours each occur in five of the eleven stars from exterior points, giving 25 uses. The star at $`p`$ uses at most four by the claim. Since $`25>4+10\cdot2`$, some other star uses at least three, creating at most two doubles. If the star at $`p`$ could use all five, this strict inequality would be lost.

## Eight rainbow five-sets through a prescribed pair

Fix the root and any ordinary point $`x`$. Give the graph on the other fourteen points edge multiplicities $`w(x,b,c)`$. It has degree three everywhere. A nonedge $`bc`$ gives a rainbow $`z,x,b,c`$. If a vertex $`b`$ has a repeated neighbour, each of its at least eleven nonneighbours $`c`$ therefore gives a four-set receiving at least two marks at that neighbour. Each extends to a rainbow five-set. Each resulting five-set contains only two choices for $`c`$, giving at least six through $`b`$. The repeated neighbour gives another six, disjoint as families since a rainbow set cannot include both ends of the repeated edge.

In the simple case every common neighbour of nonadjacent $`b,c`$ receives at least two marks. The number of unmarked points is at least the number of these common neighbours, by the total of twelve marks. Thus each unordered two-edge path whose endpoints are nonadjacent demands a rainbow extension of its endpoints together with $`z,x`$. For fixed endpoints the extensions can be chosen distinct. Each five-set pays for at most three paths, one per pair among the three vertices besides $`z,x`$.

Delete all components isomorphic to $`K_4`$. The remaining simple cubic graph has $`n=6,10`$ or $`14`$ vertices. With $`t`$ triangles there are $`3n-3t`$ paths of the required kind. For $`n=10,14`$ triangles are isolated from each other or come in pairs sharing an edge. Indeed two triangles meeting at a vertex share an edge by degree three. Their common endpoints already have full degree, and another touching triangle would require a four-clique component. Thus $`t=u+2d`$ with $`3u+4d\le n`$. In particular $`n-t\ge8`$ when $`n=14`$, and also for $`n=10`$ if $`t\le2`$.

For $`n=6`$ the complement on those six vertices is a six-cycle or two triangles. In the former case the graph has just two triangles, the two independent triples of the six-cycle. Moreover it has no independent triple itself. The three vertices besides $`z,x`$ in a rainbow five-set are independent, so each such set pays for at most one of the twelve paths. In the latter case the graph is $`K_{3,3}`$. In each part choose two pairs. Each pair has three common neighbours, and at most one five-set contains both pairs. The two parts therefore give at least five sets apiece, with no overlap.

### The five small residual graphs

Suppose $`n=10`$ and $`t\ge3`$. Call two triangles sharing an edge a diamond. Here an isolated triangle means one sharing no vertex with another triangle. Only its two nonadjacent tips can meet the rest of the graph, by one edge each. The possibilities are as follows.

1. With two diamonds, the two remaining vertices must be adjacent to supply their six incidences. Each receives two tips, either from the same diamond or one from each. These are rows 1 and 2.
2. With one diamond and one isolated triangle, the three remaining vertices must form a path. At least two edges are needed among them by their nine incidences and just five available edges from the diamond and triangle. An extra edge would give another triangle. Each of the three vertices receives one edge from the isolated triangle, since two at the same vertex create another diamond. So the two tips attach to the ends of the path, giving row 3.
3. With one diamond and two isolated triangles, the respective outgoing degrees are 2, 3 and 3, so one tip meets each triangle and two edges join the triangles. This is row 4.
4. With three isolated triangles, the remaining vertex is adjacent to one point of each. The remaining edges join the triangles in pairs, one per pair, giving row 5.

In the table $`ij`$ means the edge on vertices $`i,j`$. In each row, no independent triple contains two listed nonedges. Indeed if two share a vertex, their other endpoints are adjacent. The last column sums the common-neighbour counts on the listed nonedges, giving a lower bound on the number of distinct rainbow five-sets. The table uses all edges of the residual graph, which is a union of components.

| Row | Edges | Selected nonedges | Sum |
| ---: | --- | --- | ---: |
| 1 | 01 02 03 12 13 24 34 45 56 57 68 69 78 79 89 | 04 14 23 58 59 67 | 14 |
| 2 | 01 02 03 12 13 24 35 45 46 57 68 69 78 79 89 | 04 05 14 15 23 25 34 67 | 10 |
| 3 | 01 02 03 12 13 24 35 46 47 56 58 69 78 79 89 | 05 15 23 48 49 67 68 | 11 |
| 4 | 01 02 03 12 13 24 35 46 47 58 59 67 68 79 89 | 05 15 23 48 49 69 78 | 10 |
| 5 | 01 02 09 12 14 27 34 35 39 45 58 67 68 69 78 | 07 17 24 36 38 56 59 89 | 8 |

This proves the pair bound. Summing over fifteen choices of $`x`$ and counting each rainbow five-set through $`z`$ four times gives at least **30 through any one vertex**.

## Five exterior choices

Write $`C`$ for the five ordinary points of a productive core. A point outside the core is valid if adjoining it creates no triple. With $`d`$ old doubles at least $`10-2d`$ points are valid because each double can invalidate only the mates of its two uncovered core vertices. Use the [six-choice result](exchanges44.md) throughout. From any six valid points there is a good six-set using one or two of them and otherwise points of $`C`$.

**Local claim.** Suppose $`d=2`$. Choose any five valid points. Either replacing one ordinary core vertex by one chosen point gives a core with at most one double, or there is a good six-set using one, two or three of the chosen points and otherwise points of $`C`$.

[structure.cpp](structure.cpp) proves this claim by finite search. The [earlier five-choice test at 45](exchanges.md#two-distinct-starts-at-45) permits a separate colouring for each triangle. Here we impose one colouring of all ten edges between the five centres.

1. For each [two-double representative](extensions.md#two-old-doubles), use [the score-44 star and pair tests](exchanges44.md#the-local-test). If the claim fails, every chosen star avoids 44 on the whole core. Discard it if any single replacement gives at least fourteen colours on a core. No triple is possible there since the star was valid.
2. List the possible joining colours for each pair as at 44. Keep five stars with pairwise nonempty lists, using each of the two missing core colours at least once between them. Indeed each missing colour occurs at six exterior points so cannot miss five. Apply the same incident-edge and matching capacity tests on every prefix. Each realizable selection of $`k`$ stars contains at least $`k-2`$ edges of each colour on the $`6+k`$ points.
3. Assign colours from the lists, choosing an edge with fewest options after removing colours used at either endpoint. For every colour count the existing edges and every unassigned list still containing it. Fewer than three is impossible by the capacity bound at $`k=5`$. When a triangle is completed, combine it with the root and each of the ten choices of three old ordinary vertices. Reject if any resulting seven-set has no tripled colour and reaches 44.

The order of the stars is decreasing by presence of the absent colours (both, 13 only, 14 only, neither), then lexicographic on the six colours. Only later compatible stars are visited, stopping when a needed absent colour cannot occur later. Permutations of the five old ordinary vertices preserving the two doubles induce permutations of the used colours. Extend these in both ways on the absent colours. Retain as a possible first star only one that has no earlier image. This preserves a representative with earliest possible first star among all relabellings of a selection.

The checker finds no surviving assignment. Counts record the group size, retained stars before the first-star restriction, pairs with nonempty lists, five-star selections passed to the colouring test and triangle calls, including repeats across branches.

| Row | Group | Stars | Pairs | Selections | Triangle calls |
|---:|---:|---:|---:|---:|---:|
| 1 | 8 | 5,268 | 3,353,456 | 26,753 | 92,772 |
| 2 | 4 | 6,896 | 5,687,741 | 188,129 | 466,830 |
| 3 | 2 | 7,718 | 7,468,463 | 1,199,163 | 2,954,650 |
| 4 | 4 | 6,458 | 5,077,415 | 232,344 | 694,244 |
| 5 | 2 | 11,016 | 12,842,551 | 10,508,057 | 64,289,980 |
| 6 | 4 | 6,904 | 5,467,168 | 743,010 | 4,131,618 |
| 7 | 4 | 8,362 | 8,617,170 | 1,224,305 | 3,104,747 |
| 8 | 2 | 7,717 | 6,885,172 | 3,424,361 | 19,366,594 |
| 9 | 4 | 5,614 | 3,554,631 | 46,528 | 195,520 |
| 10 | 16 | 3,204 | 894,912 | 31 | 139 |
| 11 | 4 | 14,567 | 19,870,047 | 18,307,882 | 144,098,758 |

## Avoidance and multiplicity

**Avoidance.** Choose a productive core missing $`p`$ as above. If one with at most one double exists avoiding $`p`$, the six-choice result applies after omitting $`p`$ from the at least eight valid points. Otherwise choose five valid points avoiding $`p`$. Each single replacement also avoids $`p`$, so the local claim supplies a good six-set avoiding it.

**At least three.** If a core with at most one double exists, eight valid points give three distinct good six-sets each retaining at least four points of $`C`$, by [the six-choice count](exchanges44.md). They share at least two points of $`C`$, so avoidance already gives a fourth.

Henceforth every productive core has exactly two doubles. For each such $`C`$ let $`\mathcal A_C`$ consist of the good six-sets meeting $`C`$ in at least three points. It includes one meeting $`C`$ in at least four points. For each point outside $`C`$ we may choose five valid points omitting it, so the intersection of $`\mathcal A_C`$ lies inside $`C`$. In particular there are at least two members. Any two meet in $`C`$, so avoiding a common point gives a third good six-set.

**Excluding exactly three.** Suppose the only good six-sets are $`A,B,D`$. They have empty common intersection by avoidance. Every $`\mathcal A_C`$ contains a pair with overlap at least two, from their hits of at least four and three inside five points.

If the three sets cover all fifteen ordinary points, the three pairwise intersection sizes sum to three. There is just one pair with overlap at least two. No $`\mathcal A_C`$ can contain all three sets since at most $`5+3=8`$ incidences lie in $`C`$, but $`4+3+3=10`$ would be required. Thus every productive core contains the intersection of the same pair. This contradicts existence of a productive core avoiding any specified point.

Otherwise let $`x`$ be an ordinary point in none of the three sets. Let $`R`$ be the four ordinary points of a rainbow five-set containing $`z,x`$. It extends to at least three productive cores by [Boruszewski's three-extension count](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/five.md#three-extensions-of-a-rainbow-five-set). Indeed the eleven stars use the five absent colours 25 times, each at most three times by the no-smaller-core hypothesis.

For any such extension $`C`$, the four points of $`C`$ other than $`x`$ give at most eight incidences with the three good sets. Again $`\mathcal A_C`$ has exactly two members. Their intersection lies inside $`C`$, misses $`x`$, and has size at least $`4+3-4=3`$. Thus at least two of its points lie in $`R\setminus\{x\}`$. But the three possible pairwise intersections are disjoint. Two different extensions of $`R`$ must therefore give the same intersection. It lies in both extensions, hence in $`R`$, and so equals $`R\setminus\{x\}`$. This gives at most three possibilities for $`R`$, contradicting the eight rainbow five-sets through $`z,x`$.

## Replay and scope

From the repository root run the following with C++17 and the [pinned Lean environment](extensions.md#verification-and-scope).

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++17 -O3 "$dir/exchanges44.cpp" -o "$work/six"
c++ -std=c++17 -O3 "$dir/structure.cpp" -o "$work/five"
"$work/six"
"$work/five"
cd lean
lake env lean -j1 "../$dir/WildStructure.lean"
```

[WildStructure.lean](WildStructure.lean) proves the repeated-slot and avoidance arguments for symmetric ternary counts with the stated slot identities, the absent-colour inequality, the surplus and triangle-count inequalities, the five ten-vertex tables, the three-start implication under its local hypotheses and the recovery of a pairwise intersection from two extensions. The graph interpretations, path counting, case divisions and search coverage are written proofs. The local exclusion uses C++, with the [score packing](exchanges44.md#replay) cross-checked against the direct scorer on a deterministic sample of pairs and triangle calls. This is partial Lean verification.

On 26 December 2026 I checked [the issue](https://github.com/1337isnot1337/solved-conjectures/issues/155), [the current score-44 work](https://github.com/1337isnot1337/solved-conjectures/pull/2961), the earlier research notes and Boruszewski's rooted rainbow and endgame results. The earlier rainbow-five theorem prescribes one vertex. The additional pair count and avoidance arguments above are specific to order 16. No independent mathematical review is claimed.
