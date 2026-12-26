# Completing a score-43 start with four unbalanced doubles

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** Fix a one-factorization of $`K_{16}`$, a root $`z`$ and six ordinary points. Suppose no colour occurs three times among these seven points. If some legal split of the six has **score at most 43** and **at least four ordinary doubles meeting its sides three to one**, then some legal split of the **same six points** completes to ten wild edges.

The split may have to change. In the [example below](#a-unique-low-score-split) the initial split is the only legal one with score at most 43, and the smallest score of a successful split is 46.

A double is a colour appearing twice among the 21 edges. A split into triples $`A,B`$ is legal if neither $`zA`$ nor $`zB`$ is closed in a colour. Here juxtaposition denotes union and closed means paired internally by the matching. Write $`h`$ for the number of doubles meeting the root. The remaining doubles are ordinary. Write $`j,k`$ for their counts meeting the sides two to two and three to one respectively. For $`x`$ absent colours, the [counting identities](profile.md#the-inside-edge-test) give

```math
s=36+h+3j,\qquad k=6+x-h-j.
```

The [score-42 theorem](regroup42.md) covers $`s\le42`$. At $`s=43`$ the condition $`k\ge4`$ means exactly one of

- $`(h,j)=(1,2)`$ with at least one absent colour,
- $`(h,j)=(4,1)`$ with at least three absent colours.

The [prescribed-root theorem](exchanges43.md) gives a start through 43. It does not guarantee $`k\ge4`$. Order 15 of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) remains open.

## What a failed split must mark

Assume $`s=43`$, $`k\ge4`$. The [fixed-split theorem](profile.md#the-inside-edge-test) already handles five of the nineteen count profiles. Assume the original split fails. On the remaining nine points $`W`$ mark a triple $`T`$ when some colour closes one of $`zT,AT,BT,W\setminus T`$. There are 43 marks counting multiplicities across colours, by the [matching table](profile.md#matching-types-and-prices).

The distinct marks must hit each partition of $`W`$ into triples. Delete redundant marks to obtain a minimal blocker. Apply the [thirteen prices](profile.md#checking-a-price) to the [blocker search](completion.md#proof) as in the fixed-split argument. For the remaining fourteen profiles, [regroup43.py](regroup43.py) checks that one of the following holds for some $`S\subset W`$ of size five. Put $`L=W\setminus S`$. A triple is odd if it meets $`S`$ oddly.

1. **Full.** All forty odd triples occur.
2. **Four.** Delete one triple $`R\subset S`$ from the forty. Put $`P=S\setminus R`$. Add all four triples $`Pv`$ for $`v\in L`$.
3. **Three.** Delete $`R`$ as above. For a triple $`K\subset L`$, add $`K`$ and the three triples $`Pv`$ for $`v\in K`$.

In the last two cases the 43 triples exhaust the marks and each occurs exactly once. The checker compares survivors with all 1,260 and 5,040 choices respectively. The first case passes to supersets. No assumption of distinctness is made in that case.

Write $`y`$ for the number of root doubles with their ordinary edge internal to a side, and $`J`$ for the number of ordinary doubles with one edge inside each side. The nine letters in each row give the types of the colours pairing the root to $`W`$, in sorted order. Count I by $`6-k-y-2J`$ using the six edges within the sides. Of the other six colours there are $`6-h`$ of type G, $`h-y`$ of type F and $`y`$ of type H. The last columns count surviving leaves in each group.

| $`(h,j,x,y,J)`$ | Root partners | Full | Four | Three |
| --- | --- | ---: | ---: | ---: |
| $`(1,2,1,0,0)`$ | `DDDDDDIIO` | 2 | 2 | 1 |
| $`(1,2,1,0,1)`$ | `CCDDDDDJO` | 2 | 2 | 1 |
| $`(1,2,1,1,0)`$ | `CDDDDDDIO` | 4 | 2 | 0 |
| $`(4,1,3,0,1)`$ | `CDDDDJOOO` | 2 | 2 | 1 |
| $`(4,1,3,1,0)`$ | `DDDDDIOOO` | 4 | 2 | 0 |

## The near-equality count in Full

Count marks with multiplicity. Let $`u,v,e`$ count marks inside $`S`$, meeting $`S`$ once, and meeting it evenly. The [parity prices](regroup42.md#the-tight-parity-count) for O, I, C, D, J, G, F, H are lower bounds $`1,1,0,2,4,0,0,2`$ on their contributions to $`u+2e`$. Summing with the multiplicities in the table gives

```math
15+y\le u+2e,\quad u+v+e=43,\quad u\ge10,\quad v\ge30.
```

This leaves only $`(u,v,e)=(11,30,2)`$ or $`(10,30,3)`$. In the former case $`y=0`$, all colours attain their minima and exactly one odd triple occurs twice. It lies in $`S`$ and cannot come from F or G since those colours have minimum zero. In the latter case every odd triple occurs exactly once. Each colour is at most one above its minimum, with equality at the minimum required for every colour when $`y=1`$.

At these prices the only even marks come from D and H with centre in $`L`$, exactly one each. This is checked by placing $`S`$ in all 126 ways on each of the eight templates in [WildRegroup43.lean](WildRegroup43.lean). The centre of D is its exterior root partner. H has the same four marks through a centre which can lie anywhere. Hence two or three D partners lie in $`L`$. For $`y=0`$ their count is $`e`$, and for $`y=1`$ it must sum with the indicator of an H centre in $`L`$ to three.

## Assigning the exterior edges

We use Krystian Boruszewski's earlier method of assigning exterior matchings and counting closed cuts over all ten splits, as in his [score-41](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity41.md#regrouping-the-six-points) and [score-42](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity42.md#regrouping) arguments. Here we add a test for simultaneous covers when those counts are inconclusive.

[regroup43.cpp](regroup43.cpp) and [projection.hpp](projection.hpp) enumerate a relaxation. Individual interior mates need never be assigned.

1. Label $`S`$ first. Permute the row of root-partner types, keeping it sorted within each interchangeable cell. The cells are $`S,L`$ for Full, $`P,R,L`$ for Four, and $`P,R,K,L\setminus K`$ for Three.
2. For each partner enumerate all disjoint exterior edges of its colour avoiding that point. Choose one edge for O, two for I or C, three for D or J. For O partition the remaining six points into two triples. For I distinguish one of the remaining four points. This determines all marks by the matching table. Also include H if present, choosing its centre freely and using a D placement with that centre.
3. Reject any reuse of an exterior edge. In Four and Three use only the specified marks, without repetitions. In Full apply the near-equality count, tracking only odd marks and allowing the one possible repetition inside $`S`$. Even marks need not be distinct.
4. There must now be $`6-y`$ unfilled required marks, one for each F or G. For each such mark choose three disjoint edges for F or two for G on its six-point complement. Enforce disjointness across colours and the counts of F and G. This accounts for all 36 exterior edges. Every actual matching assignment gives a choice at each step.
5. For each complete assignment compute the [cut price](regroup42.md#counting-across-all-ten-splits) $`q`$ of each exterior partition. It counts ten for each closure of $`zT`$ or $`W\setminus T`$, and one for each closure of $`XT`$ with $`X`$ an ordinary interior triple, summed over its three $`T`$ and all colours. Some split succeeds if $`q<10-h`$, since at most $`h`$ splits are illegal.

The implementation takes colours with fewest placements first, then unfilled marks with fewest available placements. It uses bit masks to test disjointness. In Full it suffices to keep a lexicographically least sequence of exterior edge masks in the order of step 2, among relabellings preserving $`S`$ and the row of types. At each step the test discards a choice only if a permutation fixing all partner positions processed so far, including the current position, preserves the earlier edge masks individually and decreases the current one. The relabelled assignment is still in the search space even if some earlier marks change.

Four and Three have no survivors at step 3. Full gives the following counts. The last column counts those complete assignments with minimum price at least $`10-h`$.

| Root partners | After step 3 | Complete | Need another test |
| --- | ---: | ---: | ---: |
| `DDDDDDIIO` | 127,120 | 151,082 | 0 |
| `CCDDDDDJO` | 286,256 | 579,718 | 0 |
| `CDDDDDDIO` | 649,196 | 418,564 | 0 |
| `CDDDDJOOO` | 3,292,029 | 86,736 | 12 |
| `DDDDDIOOO` | 5,408,238 | 28,093 | 0 |

**Consequence for a fixed split.** At score 43 with $`k\ge4`$, failure requires **42 or 43 distinct marks**, including all forty odd triples. Indeed only Full remains. In a D or H with centre in $`L`$, three of the four pairs must cross from $`S`$ to $`L`$ to give the three odd marks. The fourth pair lies in $`S`$. The even mark therefore determines its centre as the unique point in $`L`$. At least two such marks are distinct because the D partners are distinct.

## Disjoint covers for different splits

The price counts single closures. It can lose information when several closures in one colour must belong to the **same** split. We recover this information without specifying the individual interior mates.

Call marks from $`zT`$ and $`W\setminus T`$ common. In one colour form a list with one entry per split. Its entry contains all $`T`$ closing with either side of that split, excluding common marks of the colour. Drop empty entries and keep repeated copies. Let $`E`$ be the exterior edges of that colour, $`n=|E|`$, and $`p`$ its exterior root partner if present. Let $`M`$ consist of the other exterior points outside $`E`$, namely those paired to ordinary interior points. Use $`D(a)=\{ae:e\in E\}`$ in the table.

| $`n`$ | $`p`$ present | Entries | Indexing |
| ---: | --- | --- | --- |
| 1 | yes | $`\{T,M\setminus T\}`$ | Ten unordered partitions of $`M`$ into triples |
| 2 | no | $`\{T\}`$ | Ten triples $`T\subset M`$ |
| 2 | yes | $`D(a)\cup\{M\setminus\{a\}\}`$ | Four points $`a\in M`$ |
| 3 | no | $`D(a)`$ | Three points $`a\in M`$ |
| 3 | yes | $`\bigcup_{a\in M}D(a)`$ | Two identical copies |

Indeed $`XT`$ is closed either by three crossing edges, or by one crossing edge and one pair on each side. For $`n=2`$ with $`p`$ present, one side containing the ordinary pair and the mate of $`a`$ leaves the other side paired to $`M\setminus\{a\}`$. For $`n=3`$ with $`p`$ absent, the triple $`M`$ itself is common. In the last row the two ordinary pairs must lie on opposite sides to give any entry. There are two ways to put one of the two remaining ordinary points with each pair. Up to separate permutations of the six ordinary and nine exterior points, a matching is determined by this row of the table. The five representative checks in [WildRegroup43.lean](WildRegroup43.lean) compare the lists directly to the closed-set definition.

Remove one entry if it meets the marks recorded for that colour in the initial split. Such an entry belongs to that split since entries of the colour are disjoint except for the two identical copies, either of which can be removed. In Full we may miss a removal by ignoring an even mark. This only enlarges the remaining lists.

Consider the exterior partitions avoiding all common marks. A **cover** chooses at most one remaining entry of each colour and hits every such partition, meaning some triple of the partition belongs to a chosen entry. If every legal split fails, there must be at least $`9-h`$ pairwise disjoint covers. Indeed, after the initial split at least $`9-h`$ other legal splits remain. Each uses its own indexed entries to cover every partition. Identical entries in the last row count as separate copies.

For the twelve remaining assignments we need five such covers. To build one, take an unhit partition with fewest available entries and branch over these entries. Exclude other entries of the chosen colour from this cover. On later branches exclude earlier choices for this partition from the current cover to avoid duplicating sets. Once all partitions are hit, remove the selected entries and recurse for one fewer cover. Extra entries in a completed cover can only reduce later choices.

Prune if any partition has fewer unused entries than the number of further covers required. At the start of a cover, if a partition has exactly as many entries left as covers required, they must all be used in distinct covers. We can choose the first one now by permuting the covers. This search visits 4,416 nodes over the twelve assignments and finds no system of five disjoint covers. Hence a legal split completes in every case.

## A unique low-score split

The fifteen matchings `trap` in [WildRegroup43.lean](WildRegroup43.lean) realize one of the twelve residual assignments. Take root 0, ordinary points 1 through 6, and $`S=\{7,8,9,10,11\}`$. For $`123,456`$ the score is 43 with $`(h,j,x,y,J)=(4,1,3,0,1)`$. Its 43 occurrences give 42 distinct marks including all forty odd triples. Every exterior partition contains an odd triple since $`|S|=5`$. The minimum cut price is exactly $`6=10-h`$.

The other five legal splits all have score at least 46. The split $`125,346`$ has 29 successful completions, including

```math
\{7,8,13\},\quad\{9,10,15\},\quad\{11,12,14\}.
```

The score-46 split $`156,234`$ has 26 completions. Thus even a unique minimum-score legal split can fail on an instance where the simultaneous test proves success after regrouping.

## Verification and scope

Run from the repository root with Python 3.10 or later, C++20 and the [pinned Lean toolchain](extensions.md#verification-and-scope).

```sh
dir=research/wild-number-complete-graphs
python3 "$dir/regroup43.py"
work=$(mktemp -d)
c++ -std=c++20 -O3 "$dir/regroup43.cpp" -o "$work/regroup43"
"$work/regroup43"
cp "$dir/WildProfile.lean" "$dir/WildTraps.lean" "$work/"
cp "$dir/WildRegroup42.lean" "$dir/WildRegroup43.lean" "$work/"
cp lean/lean-toolchain "$work/"
cd "$work"
for m in WildProfile WildTraps WildRegroup42 WildRegroup43; do
    LEAN_PATH=. lean -j1 -M2400 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
```

Lean checks the near-equality arithmetic and template tests, the five lists of entries and the full example including a successful layout and the uniqueness of the legal split through 43. Python checks the three blocker alternatives against the 176,849 leaves from the C++ blocker search. It also checks the legal scores, counts successful layouts in the example and computes its minimum cut price. The exterior assignments and the search for disjoint covers are C++ checks. The reductions, search coverage and graph implication are written arguments.

This builds on the [fixed-split prices](profile.md), the [score-42 computation](regroup42.md) and [Boruszewski's regrouping method](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame). The additional score-43 argument handles the fourteen remaining profiles with $`k\ge4`$, using near-equality and the requirement of disjoint covers for different splits.
