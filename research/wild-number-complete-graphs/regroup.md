# Regrouping the same six points to avoid a star

**Partial result for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In any one-factorization of $`K_{16}`$, fix **any** root $`z`$ and **any** seven-set $`U`$ containing it with at most two edges of each colour. One can split the other six points of $`U`$ into two legal triples so that **each of the nine exterior points lies in at least two unmarked triples**. Thus even a star missing one triple cannot persist through all legal splits, even with the centre varying from split to split.

## Statement and application

Use [the order-15 reduction](README.md) and [Krystian Boruszewski's nine-point endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md). A set is closed if some matching pairs all its points internally. Write $`U=zAB`$ with $`A,B`$ triples, using juxtaposition for union, and let $`W`$ be the nine remaining points. The split is legal when neither $`zA`$ nor $`zB`$ is closed. Mark an exterior triple $`T`$ if any of $`zT,AT,BT,W\setminus T`$ is closed. Let $`D`$ be the largest number of distinct marks through any exterior point. There are 28 possible triples through a point.

A colour with two edges in $`U`$ is a double. There are $`h`$ root doubles meeting $`z`$ and $`d`$ ordinary doubles avoiding it. Call an ordinary double balanced if its four endpoints meet each side twice. Let $`j`$ count balanced doubles and $`u=d-j`$. The [score](start-cuts.md) is $`s=36+h+3j`$, counting marks with multiplicity.

**Theorem.** From any legal split of score $`s`$ on the given seven-set, one can reach a legal split satisfying either requested row. Both score increases are best possible, even starting at a unique minimum of 44.

| Required maximum $`D`$ | Maximum score |
| ---: | ---: |
| 27 | $`s+6`$ |
| 26 | $`s+9`$ |

At [exactly 43](#starting-at-exactly-43), the first row improves to 46. Thus any start at 43 or below gives $`D\le27`$ by 48. The [prescribed-root bound](exchanges43.md) therefore gives a split with $`D\le27`$ at score at most 48, and one with $`D\le26`$ at score at most 52.

**Completion criterion.** Use the [distinct-mark statistics](completion.md). Let $`b`$ be the total number of distinct marks, $`P`$ the maximum number meeting a five-set oddly, and $`Y`$ the maximum contained in a seven-set of $`W`$. For either row below, check the three caps on **every legal split of this seven-set up to the indicated score**. Then at least one of those splits has the stated number of completions, each a partition of $`W`$ into three unmarked triples. This supplies ten wild edges.

| Score ceiling | Maximum $`b`$ | Maximum $`P`$ | Maximum $`Y`$ | Completions |
| ---: | ---: | ---: | ---: | ---: |
| $`s+6`$ | 45 | 29 | 23 | 1 |
| $`s+9`$ | 44 | 28 | 22 | 2 |

Indeed, the [blocker enumeration](completion.md#proof) with the added assertion in [completion.cpp](completion.cpp) gives the following alternative for any family of at most 45 triples meeting all 280 partitions.

```math
D=28\qquad\text{or}\qquad P\ge30\qquad\text{or}\qquad Y\ge24.
```

The three statistics are monotone, and the assertion holds at all 176,849 leaves covering the minimal blockers. The first row now follows by choosing a split with $`D\le27`$. For the second choose one with $`D\le26`$. If at most one partition succeeds, add one mark from it if necessary. Each statistic increases by at most one, giving an impossible blocker. The checker requires witnesses for each of the three cutoffs when the other two alternatives fail. At size 46 the triples meeting a fixed three-set oddly give a blocker with $`(D,P,Y)=(16,24,20)`$, since the intersections in a partition sum to three. These cutoff examples concern abstract families only.

## The degree bound

Each root double has an ordinary edge, its chord. Let $`r`$ count chords internal to a side. Fix $`p\in W`$. Among those $`r`$ colours count $`a`$ in which the third vertex on that side is paired to $`p`$. Write $`m`$ for the number of mark occurrences through $`p`$, counting the contributing colour and closed set. Then

```math
m+u\le24+2a\le24+2r,\qquad r+u\le6.
```

To see this, restrict one matching to $`U`$, giving zero, one or two edges. There are $`t`$ exterior edges where $`t`$ is one more than that number. Call a point of $`U`$ free when paired to the exterior. A double contributes a mark on the exterior mates of its three free points, since the other six exterior points are paired. For each block $`z,A,B`$, an edge to another block inside $`U`$ prevents a mark from that block. Otherwise three free points force their three exterior mates. One free point gives $`t`$ marks, formed by adjoining each exterior edge to its mate.

For this colour let $`i`$ count edges internal to $`A`$ or $`B`$, let $`R,V,E`$ indicate respectively that the root is paired in $`U`$, that $`p`$ is paired into $`U`$, and that $`p`$ is paired to the root. With subscripts denoting this colour's contributions the local inequality is

```math
m_c+R+u_c\le1+i+V+2E+2a_c,\qquad a_c\le r_c,\qquad r_c+u_c\le i.
```

[WildRegroup.lean](WildRegroup.lean) checks the rule just described for the empty matching, 21 single edges and 99 legal disjoint pairs of edges. Two of the 35 possible four-point supports are forbidden and each support has three pairings. The partner of $`p`$ is any free vertex or exterior, giving $`8+21\cdot6+99\cdot4=530`$ cases. Summing uses $`\sum R=\sum i=6`$, $`\sum V=7`$, $`\sum E=1`$. This proves the bound. If $`D\ge28`$, then $`28+u\le24+2(6-u)`$ forces $`u\le2`$. For $`D\ge27`$ it forces $`u\le3`$. Every other split has at most $`d=j+u`$ balanced doubles. Consequently, **once a split with $`D\le26`$ exists**, both score bounds follow by changing the starting split only when necessary.

## At most four root doubles

There are ten unordered splits. Each root double forbids the split putting its three ordinary endpoints together, so at least $`10-h`$ splits are legal. Each chord is internal in four splits, including its own forbidden one. Thus $`\sum_{\rm legal} r\le3h`$. For $`h\le3`$ some legal split has $`r\le1`$, giving $`D\le26`$. For $`h\le2`$ one can even take $`r=0`$, giving $`D\le24`$.

For $`h=4`$, suppose all legal splits have $`r\ge2`$. There must be exactly six legal splits with $`r=2`$ and four forbidden ones with $`r=1`$, since $`\sum r=16`$ over all splits. Thus $`\sum\binom r2=6`$. Two incident chords are internal together once, two disjoint chords twice. All six pairs of chords must therefore be incident. Four distinct pairwise incident edges form a star, since a triangle admits no fourth edge meeting all three. This leaves one ordinary point outside the star. For each forbidden split the centre must be grouped with one leaf and this outside point, or more than one chord would be internal. All four root doubles would pair the root with the same outside point, a contradiction.

## Starting at exactly 43

At $`s=43`$ one can attain $`D\le27`$ by score **46**. Thus in the first row of the completion criterion it suffices here to check the caps through 46. Indeed $`h=1`$ or $`h=4`$. The former gives $`D\le26`$ immediately. In the latter case $`j=1`$. We may assume $`D=28`$, so $`u\le2`$. If $`u\le1`$, every split has at most two balanced doubles, so use the preceding result.

Otherwise $`d=3`$. For each of the 6,742 labelled lists of four root chords, take every disjoint pair from the eleven ordinary edges other than those chords. Call the pair exceptional if every legal split making it unbalanced has $`r\ge3`$. The `score43` loop in [regroup.cpp](regroup.cpp) tests all ten splits. It finds respectively 5,944, 534 and 264 lists with zero, one and two exceptional pairs, exhausting the lists. Hence one of the three actual ordinary doubles is unbalanced on a legal split with $`r\le2`$. There $`j\le2`$, giving score at most 46, and $`D\le24+4-1=27`$.

This increase by three is necessary in [the example `low`](WildRegroup.lean), obtained by four alternating-cycle exchanges in [Boruszewski's example](completion.md#trapped-splits-at-all-three-scores). The unique minimum at $`123,456`$ has all 28 marks through 15. The other legal splits have scores 46, 46, 46, 49 and 49. The three at 46 admit 29, 30 and 31 completions in some order.

## Five or six root doubles

Suppose every legal split has at least 27 distinct marks through some point. The [simultaneous search](regroup.cpp) excludes even the following necessary conditions. The method builds on Boruszewski's comparisons of centres and pair incidences for [score 40](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity40.md) and the regrouping arguments at [41](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity41.md) and [42](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity42.md). Here all legal splits of a fixed seven-set participate, without any score assumption.

**Interior edges.** Number the root 0 and the ordinary endpoints of the doubled root edges $`1,\ldots,h`$. Enumerate all ordered lists of distinct chords, avoiding the corresponding root endpoint. Retain only lists with $`r\ge2`$ on every legal split. Keep the lexicographically least list under permutations preserving the two groups of ordinary points, using sums of endpoint bits as edge labels. Pair any number of unused ordinary edges into disjoint-edge doubles, increasing the first edge index at each step. All other edges are singles. Complete to 15 colours with empty restrictions, discarding choices needing more colours. Adding a double can only lower $`24+2r-u`$, so discard as soon as this drops below 27 on any legal split.

**A centre for each split.** Represent its proposed centre by fifteen entries, one per colour. Each entry is its mate in $`U`$ or an exterior symbol. Every interior label occurs once and must be free in its colour. The rule above computes $`m`$ from these entries. For a singleton free point it gives $`t`$ occurrences if that point is the entry, one if the entry is exterior and zero otherwise. Enumerate all arrays with $`m\ge27`$. The maximum suffix sum indexed by remaining labels tries the exterior symbol and each available free label, requiring no unused label at the end. Branch on a shortest list, discarding incompatible choices as follows.

**Distinct centres.** Equal arrays identify the same point since the root has a unique mate in each colour. Different centres cannot share an interior entry in any colour. Their joining colour must have two exterior entries, and is forced by such a colour with $`t=1`$. For each proposed joining colour count occurrences through both centres on each of their assigned splits. A forced triple contributes when both interior entries lie in its defining three-set. A singleton contributes once when one entry is that singleton and the other is exterior, or when the centres are joined in this colour. At least six of the seven triples through both and at least twenty of the 21 through just the chosen centre must occur. Hence the pair count must lie between 6 and $`m-20`$ inclusive. Intersect the resulting lists for each pair of centres.

**Repeated centres.** Suppose several splits choose $`p`$. Put $`L=\sum(m-27)`$ over those splits. Count two kinds of occurrences.

1. Count the common occurrences through $`p`$ from closed exterior complements and from the singleton root when $`p`$ has an exterior entry.
2. Whenever $`p`$ is the mate of a singleton free point on **any** of its splits, include the $`t`$ exterior edges in that colour, each joined to $`p`$. Include each such colour once. These edges are distinct across colours.

For any one triple, some split sees all the occurrences counted for it. Indeed the first kind is always present and the second adds at most one occurrence of that triple. The excess beyond one copy per triple therefore totals at most $`L`$, by summing the repetition allowances of the individual splits. The total count is at most $`28+L`$, and at most $`7+L`$ through any other chosen centre $`q`$. To test the latter, the included edges in a colour meet $`q`$ exactly once if its entry is exterior, and otherwise miss it. A complementary mark contains $`q`$ if its entry is interior. A common root mark contains $`q`$ if paired to the root or to $`p`$ in that colour. If the bound is already tight before this last possibility, the joining colour must pair the root internally.

**Joining edges.** Require at most nine distinct centres. In a colour with $`f`$ exterior entries among them, $`f\le2t`$ and at least $`f-t`$ of the $`t`$ edges must join two selected centres. Try every proper colouring of the joining edges from their lists until these quotas are attained or all choices fail. These tests apply also to every partial selection of centres, so a genuine obstruction would survive every step.

| $`h`$ | Chord lists | Retained | Representatives | Interior patterns | Every split has a candidate | Search nodes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 50,740 | 236 | 5 | 1,009 | 900 | 1,579,835 |
| 6 | 349,060 | 37,180 | 65 | 4,306 | 2,999 | 311,826 |

No selection survives. The checker asserts these counts and also checks $`h=0,\ldots,4`$.

## Sharp examples and replay

[Two complete factorizations](WildRegroup.lean) use root 0 and ordinary points 1 through 6. Each has five legal splits, with unique minimum at $`123,456`$. The code records every edge by the sum of its endpoint bits, following [WildTraps.lean](WildTraps.lean).

| Example | Minimum score | Marks through 15 at minimum | Completions at minimum | Score of every other legal split | Completions at $`124,356`$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| `full` | 44 | 28 | 0 | 50 | 34 |
| `near` | 44 | 27 | 6 | 53 | 23 |

Both admit $`789`$, $`\{10,11,12\}`$, $`\{13,14,15\}`$ at the second split. Thus the increase by six can be necessary even for completion. The increase by nine concerns the stronger degree requirement alone. Neither example constrains a change of the seven-set.

[The Python replay](regroup.py) counts completions directly among all 280 partitions. It also tests every valid seven-set at root 0 in the following [examples](anchor.py) and [three switched colourings](completion.md#trapped-splits-at-all-three-scores). The middle column counts sets where every legal split has $`24+2r-u\ge27`$. The final columns count sets certified by the two rows of the completion criterion, using their minimum score as $`s`$.

| Colouring | Seven-sets | Degree bound inconclusive | One completion | Two completions |
| --- | ---: | ---: | ---: | ---: |
| Binary | 1,960 | 280 | 1,960 | 1,960 |
| Cyclic | 2,010 | 0 | 1,470 | 630 |
| Boruszewski's score-40 trap | 2,118 | 10 | 2,072 | 1,773 |
| Score-43 switch | 2,109 | 10 | 2,064 | 1,725 |
| Score-44 switch | 2,148 | 11 | 2,111 | 1,847 |
| Score-45 switch | 2,161 | 9 | 2,130 | 1,858 |

Run from the repository root with C++20, Python 3.10 or later and the [pinned Lean environment](extensions.md#verification-and-scope).

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
for check in regroup completion; do
    c++ -std=c++20 -O3 "$dir/$check.cpp" -o "$work/$check"
    "$work/$check"
done
python3 "$dir/regroup.py"
cd lean
lake env bash "../$dir/verify_extensions.sh"
```

Lean checks the local rule and its sum under the incidence totals, the score implication, pair and quota arithmetic, the repetition bound and the three sharp examples including one successful layout each. The counts of successful partitions are Python checks. The simultaneous exclusion and the blocker enumeration are C++ computations with written coverage arguments. The completion criterion is conditional. Whether every colouring has a suitable seven-set remains open, as does the order-15 case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6).
