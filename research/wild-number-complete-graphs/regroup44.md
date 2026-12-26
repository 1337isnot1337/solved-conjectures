# Completing a score-44 start with four unbalanced doubles

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In a one-factorization of $`K_{16}`$ fix a root $`z`$ and six ordinary points. Suppose no colour occurs three times among these seven points. If a legal split of the six has **score at most 44** and **at least four ordinary doubles meeting its sides three to one**, some legal split of the **same six points** completes to ten wild edges for the prescribed deletion.

The [four starts through 44](structure.md) and [one start through 43](exchanges43.md) need not have four unbalanced ordinary doubles, as the [binary example](regroup46.md#why-a-prescribed-root-still-needs-other-tests) shows. The [extension to higher scores](regroup46.md) removes the score condition. Order 15 of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) remains open. This argument extends the [score-43 regrouping theorem](regroup43.md). At the last step it uses a new restriction on simultaneous covers. Each cover has an edge budget of six. The [example below](#a-failed-split-at-44) has four disjoint covers before this budget is imposed and has no successful split below score 50.

## What a failure would force

Write $`A,B`$ for the sides of the initial split. Each is a triple. A set is closed in a colour when the matching pairs all its points internally. The split is legal if neither $`zA`$ nor $`zB`$ is closed, with juxtaposition denoting union. A double is a colour used twice on the seven points. Let $`h`$ count doubles touching the root. Of the other doubles, let $`j`$ count those meeting the two sides twice each, and $`k`$ those meeting them three to one. With $`x`$ colours absent we have

```math
s=36+h+3j,\qquad h+j+k=6+x.
```

The [earlier local tests](rootcount.md#which-seven-sets-supply-a-winning-root) thus gain two rules. For $`h=2`$ with at least eight doubles, a legal split with $`j\le2`$ suffices. For $`h=5`$ with ten doubles, $`j\le1`$ suffices.

Only $`s=44`$ needs proof. On the remaining nine points $`W`$, mark a triple $`T`$ if some matching closes one of $`zT,AT,BT,W\setminus T`$. These tests come from [Boruszewski's closed-pair reduction](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md). In particular, for two triples of a partition of $`W`$, their union is the complement in $`W`$ of the third. The set $`AB`$ cannot be closed without a tripled colour. Thus any partition into unmarked triples completes the split, using two tree edges in each of the five triples.

Assume the initial split fails. Its 44 marks counted with multiplicity hit all 280 partitions. The distinct marks contain a minimal blocker. Use the [blocker search](completion.md#proof) and [thirteen prices](profile.md#checking-a-price). Each leaf representing such a blocker must have at most 44 triples. Each price is nonnegative on triples, so its maximum over relabellings of the leaf must be at most the budget for this profile.

The [profile theorem](profile.md) gives a five-set $`S`$ on which at least 38 of the marked triples are odd, meaning that they meet $`S`$ oddly. More precisely [regroup44.py](regroup44.py) checks the following refinement on the surviving leaves. After labelling $`S=01234`$ and $`L=W\setminus S=5678`$, the marks must **contain** one of six targets. Each starts with the forty odd triples and makes the listed changes.

| Target | Remove | Add |
| --- | --- | --- |
| Full | None | None |
| Four | 234 | 015, 016, 017, 018 |
| Three | 234 | 015, 016, 017, 567 |
| Pair | 378, 478 | 015, 025, 125, 016, 026, 126 |
| Left | 012, 013 | 245, 345, 246, 346, 567, 568 |
| Right | 012, 034 | 125, 345, 126, 346, 567, 568 |

Use the [matching types](profile.md#matching-types-and-prices). Here $`y`$ counts root doubles whose ordinary edge is internal to a side, and $`J`$ counts ordinary doubles with one edge in each side. The nine letters give the types of the colours pairing the root into $`W`$. The other colours are $`6-h`$ of type G, $`h-y`$ of type F and $`y`$ of type H. The twelve arithmetic profiles for $`s=44, k\ge4`$ all have $`k=4`$. The last six columns count passing leaves, grouped by the target found.

| $`(h,j,x,y,J)`$ | Partners | Profiles | Full | Four | Three | Pair | Left | Right |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $`(2,2,2,2,0)`$ | `CDDDDDDOO` | 2 | 9 | 7 | 0 | 3 | 0 | 0 |
| $`(2,2,2,1,0)`$ | `DDDDDDIOO` | 4 | 9 | 7 | 5 | 3 | 0 | 0 |
| $`(2,2,2,0,1)`$ | `CDDDDDJOO` | 2 | 16 | 7 | 5 | 3 | 1 | 1 |
| $`(5,1,4,2,0)`$ | `DDDDDOOOO` | 3 | 9 | 7 | 0 | 3 | 0 | 0 |
| $`(5,1,4,0,1)`$ | `DDDDJOOOO` | 1 | 16 | 7 | 5 | 3 | 0 | 0 |

## Two bounds on repeated or omitted marks

Fix a target contained in the marks. Every triple of that target must occur at least once. An occurrence failing to supply a new target mark either misses the target or repeats a mark already supplied. There can be at most 4, 1, 1, 0, 0, 0 such occurrences respectively.

For Full there is a second bound. With multiplicity let $`u,v,e`$ count marks lying inside $`S`$, meeting it once or meeting it evenly. The [parity prices](regroup42.md#the-tight-parity-count) for O, I, C, D, J, G, F, H bound each colour's contribution to $`u+2e`$ below by $`1,1,0,2,4,0,0,2`$ respectively. In each row above the sum of the minima is $`16+y`$. Since $`u+v+e=44`$,

```math
\big(u+2e-(16+y)\big) + (u-10) + 2(v-30) = 2-y.
```

The first term sums the excesses over the colour minima. The next terms charge one for each repeated mark inside $`S`$ and two for each repeated mark meeting $`S`$ once, beyond the first occurrence. All terms are nonnegative. In particular every prefix of a placement order must stay within this budget.

Leave colours F and G to the end. They supply one mark apiece. Once one such colour is assigned to each still missing target triple, **at most one F or G can be left over**. Outside Full this follows from the first bound. In Full any unused F or G costs two in the second bound. Its mark costs two in excess if even, one in excess and one in repetition if inside $`S`$, and two in repetition otherwise.

## Assigning the exterior matchings

The [C++ replay](regroup44.cpp) uses [the shared matching templates](projection.hpp) from the [score-43 computation](regroup43.md#assigning-the-exterior-edges). We only need the exterior edges of each matching, the partner of the root when exterior and the marks it supplies to the target.

1. Take a partner row from the table and place the nine letters at the points of $`W`$. Within each consecutive group of interchangeable points sort the letters. The program checks each adjacent transposition used for this sorting against the target.
2. For each partner choose disjoint exterior edges avoiding that partner, one edge for O, two for I or C and three for D or J. For O split the remaining six exterior mates into two triples. For I choose the distinguished mate among the remaining four. For H take a D placement with an arbitrary centre. These are the choices in the [matching table](profile.md#matching-types-and-prices).
3. Group placements of one colour according to their target marks and price excess. First choose the groups. Check the two bounds above as each group is taken, and reject conflicts between exterior edges mandatory in their respective groups. For two H colours take their target masks in nondecreasing order. Expand each surviving sequence to **all** choices of exterior edges in the groups without edge reuse.
4. For each still missing target triple choose an F or G to supply it, using a matching of three or two edges respectively on its six-point complement. There are 15 or 45 possibilities before forbidding edge reuse. Take a missing triple with fewest available placements. If one spare colour remains, its edges must be the unused ones. Check that they form a matching of the required size. Ignore its mark.

The last step may forget a repeated mark. At least one branch always represents any actual assignment. For each required triple still missing in step 4 one can designate any remaining colour that supplies it, and a colour supplying only one mark cannot be designated twice.

**Symmetry in Full.** Order the positions of step 3 by increasing number of groups, breaking ties by position. It suffices to retain a lexicographically least sequence of target masks under permutations preserving $`S`$ and the nine partner types. The partner positions move with their points, and the H positions can stay fixed. All H positions come after the partners for these rows. They can be sorted again after relabelling. To compare a prefix with a relabelling, the program takes the inverse image of a position and moves the corresponding mask forward. It stops when an inverse image is still unassigned. Only a strictly smaller image at the first difference rejects the prefix. The stabilizers stored at the ends of blocks of equal partner type on the same side of $`S,L`$ keep permutations tying the preceding sequence. Thus every rejection is witnessed by a comparison of known masks. Sorting the H positions again can only decrease a relabelled sequence.

## Four disjoint covers, each using at most six ordinary edges

For each partition of $`W`$ use the [cut price](regroup42.md#counting-across-all-ten-splits) $`q`$ from the exterior edges and the exterior root partners. For each of the three triples $`T`$ in the partition, charge ten for each closure of $`zT`$ or $`W\setminus T`$, called common marks. Charge one for each closure of $`XT`$ with $`X`$ an ordinary interior triple. Sum over the colours. Since each $`X`$ belongs to just one split and at most $`h`$ splits are illegal, there are at least $`\max(0,10-h-q)`$ successful splits for that partition.

**Quantitative conclusion for $`h=2`$.** For every complete placement in the first three rows, summing this lower bound over all partitions gives at least 32, 31 and 16 respectively. Thus when the original score-44 split fails and $`h=2`$, there are at least **16** successful layouts after regrouping, at least **31** when $`y=1`$ and at least **32** when $`y=2`$. A layout consists of an unordered split and an unordered partition of the exterior.

For $`h=5`$ we need a further test when all the cut prices are at least five. Use [the lists of entries for each matching](regroup43.md#disjoint-covers-for-different-splits). For each split its entry consists of all marks of that colour on the split, excluding the colour's common marks. Omit empty entries and retain repeated copies separately. The lists are determined by the exterior edges and exterior root partner. If an entry meets the colour's target marks recorded on the initial split, remove one such entry. The entries of the colour are disjoint apart from the two identical copies in the last row of the cited table. Forgetting a mark may leave an extra entry, which only relaxes the test.

A cover uses at most one remaining entry per colour and meets every partition avoiding the common marks. If all legal splits fail, the other legal splits give at least $`9-h=4`$ covers using disjoint indexed entries. There is an additional constraint on every such cover.

**Edge bound.** Charge an entry of a colour with $`n`$ exterior edges and exterior root-partner indicator $`p`$ the amount

```math
n-2+p.
```

This is the number of ordinary interior edges of that matching, since there are $`n-1`$ interior edges including $`1-p`$ meeting the root. A nonempty entry witnesses a closed $`XT`$ with $`X`$ one side of the split. No ordinary interior edge in this colour can cross the split, as it would leave $`XT`$. All its ordinary interior edges therefore lie inside the two sides. They are distinct across colours. **Every cover arising from a split has total charge at most six**, the number of edges within two triples.

For the four-cover test make one clause per exterior partition avoiding common marks. It lists the entries meeting that partition. For a shortest clause order the four covers by their least selected entry in it. Try these four entries in increasing order, excluding skipped smaller entries from the current and later covers. This retains every feasible solution up to permuting the covers. Thereafter choose an unhit clause in one cover with fewest available entries. Branch on its entries, skipping earlier choices for this clause in this cover. A choice uses that entry globally, uses its colour in this cover and subtracts its charge from this cover's budget. Whenever the four covers meet all their clauses the search can stop, since no extra entries are required.

The first pass uses a budget of 40, which exceeds the total number of ordinary edges. Of the 2,115 assignments needing this test, three admit four disjoint covers. For those three, requiring a charge of at most six per cover leaves none.

A separate check of these 2,115 assignments used the same assignment generator but formed the entries directly from matching closures. It enumerated covers of charge at most six by branching on an uncovered clause and allowing each colour once. Stopping as soon as all clauses are covered suffices since any cover contains such a subcover. Joining disjoint subcovers gave no four-clique. The three assignments surviving the unweighted test gave 45, 10 and 5 terminal candidates, respectively.

## Counts

The table lists all target and partner combinations surviving step 3. Counts record search paths, so multiplicities need not be one. The third numerical column counts assignments needing the cover search, the fourth those admitting four disjoint covers before applying the edge bound.

| Target | Partners | Step 3 | Complete | Need covers | Pass without bound |
| --- | --- | ---: | ---: | ---: | ---: |
| Full | `CDDDDDDOO` | 6,129,188 | 589,706 | 0 | 0 |
| Full | `DDDDDDIOO` | 3,447,000 | 760,858 | 0 | 0 |
| Full | `CDDDDDJOO` | 4,882,033 | 6,264,827 | 0 | 0 |
| Full | `DDDDDOOOO` | 9,157,114 | 7,296 | 234 | 0 |
| Full | `DDDDJOOOO` | 14,337,002 | 56,729 | 1,881 | 3 |
| Four | `CDDDDDJOO` | 24,240 | 3,504 | 0 | 0 |
| Four | `DDDDJOOOO` | 6,696 | 0 | 0 | 0 |
| Three | `CDDDDDJOO` | 24,240 | 0 | 0 | 0 |
| Three | `DDDDJOOOO` | 6,696 | 0 | 0 | 0 |
| Pair | `CDDDDDJOO` | 3,552 | 6,072 | 0 | 0 |
| Pair | `DDDDDOOOO` | 3,508,800 | 0 | 0 | 0 |

Thus every realization of a complete assignment admits a successful split. Moreover, except for `CDDDDDJOO`, failure of the **initial** split requires all forty odd triples to be marked.

## A failed split at 44

Take the fifteen explicit perfect matchings `exampleRows` in [WildRegroup44.lean](WildRegroup44.lean). Use root 0, ordinary points 1 through 6 and exterior five-set $`S=\{7,8,9,10,11\}`$. The initial split $`123,456`$ has profile $`(h,j,x,y,J)=(5,1,4,0,1)`$. It gives 44 distinct marks including all forty odd triples. Every exterior partition contains an odd triple because $`|S|`$ is odd. This split fails.

The minimum cut price is $`5=10-h`$. Moreover [regroup44.py](regroup44.py) gives four disjoint covers for this example, directly indexed by splits in the individual colours. Their charges are 8, 7, 8 and 9. Thus both the cut-price and earlier unweighted cover tests can be inconclusive even on a full factorization.

The five legal splits have scores $`44,50,50,50,56`$ and respectively $`0,18,21,25,21`$ successful exterior partitions, listing the splits by increasing bit mask of the side containing 1. One successful layout at score 50 is

```math
\{1,3,4\},\quad\{2,5,6\},\quad\{7,9,10\},\quad\{8,11,12\},\quad\{13,14,15\}.
```

## Replay and scope

Run from the repository root with Python 3.10 or later, C++20 and the [pinned Lean toolchain](extensions.md#verification-and-scope).

```sh
dir=research/wild-number-complete-graphs
python3 -B "$dir/regroup44.py"
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/regroup44.cpp" -o "$work/regroup44"
"$work/regroup44"
cp "$dir/WildProfile.lean" "$dir/WildTraps.lean" "$work/"
cp "$dir/WildRegroup42.lean" "$dir/WildRegroup43.lean" "$dir/WildRegroup44.lean" "$work/"
cp lean/lean-toolchain "$work/"
cd "$work"
for m in WildProfile WildTraps WildRegroup42 WildRegroup43 WildRegroup44; do
    LEAN_PATH=. lean -j1 -M1750 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
```

Python checks all 176,849 leaves from the C++ blocker search against the prices and six targets. It also checks the example's completion counts, minimum price and four disjoint covers. The C++ assignment and cover searches take a few minutes on one core locally. All 30 target and partner combinations are tested. The output adds a final column for recursive calls across both cover passes.

Lean checks the parity budget identity, the edge charge on the five representative matchings and the example's factorization, initial failure by parity, gap to the other legal scores and one successful layout. The global search, its coverage and the reduction to the graph statement are computational and written arguments. These use the [score-43 entry lists](regroup43.md), the [score-42 cut counts](regroup42.md) and Krystian Boruszewski's [exterior matching method](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity42.md#regrouping).
