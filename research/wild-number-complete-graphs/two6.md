# Three winning deletions among seven vertices of weight six

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In a one-factorization of $`K_{16}`$, every seven-set $`B`$ of weight six contains at least three winning deletions. Here $`W(B)`$ counts unordered pairs of same-coloured edges in $`B`$. A winning deletion is a vertex whose removal allows ten wild edges connecting each colour class in the remaining graph. The ten edges may depend on the deletion.

The [earlier weight-six search](seven.md#one-exception-and-six-collisions) used other ordinary vertices outside the seven-set. Here we specify only five vertices in $`B`$ and show that one of these five wins. We use no exterior vertex as a candidate root. Indeed, if at most two vertices win, we can choose five avoiding them. In particular, if a set of ordinary vertices has no winners, every seven-set with at most two vertices outside that set has weight at least seven.

## Bases

Suppose that all five specified vertices fail. Call the other two vertices of $`B`$ exceptional. We use Krystian Boruszewski's [four winning deletions on a rainbow six-set](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) and the [three winners on a fourteen-colour six-set](rootcount.md). Thus any six-set containing at least three specified vertices misses at least one colour. If it contains at least four, it misses at least two. Apply the [local tests](rootcount.md#which-seven-sets-supply-a-winning-root) strengthened by [regrouping with four unbalanced doubles](regroup46.md) on every seven-set examined without a tripled colour. They must fail at each specified vertex present.

The 21 edges use at most 15 colours, so weight six forces exactly six doubled colours, nine single colours and no triples. On deleting one vertex, the seven possible residual weights sum to 18 since each collision survives three deletions. Each weight is at least two by the six-set bound. If fewer than three deletions had weight two, the seven weights would sum to at least $`2\cdot2+5\cdot3=19`$. Thus at least three deletions leave exactly two doubles.

Use the [four shapes](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/exact.md#reduction-to-six-vertices) from Boruszewski's six-vertex reduction, as in [the four-winner proof](four.md). With one double on edges 01 and 23 the other can be taken on 02 and 13, 02 and 14, 02 and 45, or 04 and 25. Append the seventh vertex, using six distinct permitted spoke colours including both missing colours and avoiding both doubles. Check every deletion weight. Choose the two exceptions in all ways and apply the local tests on the five remaining roots. Record the two edges of each doubled colour. Other colours are singletons, so the sorted list of pairs determines the colouring up to colour names. Put the specified vertices first and the exceptions last, in nondecreasing order of incidence with doubles within each group. Minimize the list over the remaining permutations.

## Which exterior vertices suffice?

Each exterior vertex has a star of seven spokes into $`B`$. Let $`r`$ count its spokes in colours doubled on $`B`$. Each double leaves three base vertices uncovered and sends one spoke out of each. Consequently the nine values of $`r`$ sum to 18. Call a star low for $`r<2`$ and level for $`r=2`$. Then
```math
d=\sum_{r<2}(2-r)=\sum_{r>2}(r-2).
```
At most $`d`$ stars have $`r>2`$. This permits a search using only low and level stars.

A slot is a base position together with a colour missing there. At each position the nine slots receive one star each by properness. Enumerate all nonempty compatible collections of low stars in increasing index order, stopping at four. If four are found, retain the collection after the tests below. At each shorter prefix of $`k`$ stars also consider the case that these are all the low stars, so $`d`$ is known. With no low stars, all stars are level. In that case take a slot with fewest level candidates and try each candidate there first, giving $`k=1,d=0`$.

If $`d>5`$, allow the prefix to survive the extension step automatically. Otherwise, among the $`9-k`$ slots still open at one position choose any $`4-k+d`$. At most $`d`$ can receive stars above level, so at least $`4-k`$ receive distinct level stars. The checker chooses the position and slots minimizing the total number of level candidates, then searches the union of their lists for $`4-k`$ compatible stars. It can discard the branch immediately if more than $`d`$ of the chosen slots have no compatible level candidate. Once the low stars of a true completion have been chosen, this search must retain some prefix.

## Compatibility

The [checker](two6.cpp) adapts [one6.cpp](one6.cpp). Each star has distinct colours avoiding those already incident at the corresponding vertices of $`B`$. Test the six-set colour bounds on all choices of five base vertices and the centre. Apply the local tests on replacing each single base vertex by the centre.

Two stars must disagree at every position. For their joining edge list all colours absent from both stars which pass the local tests on every choice of five base vertices with the two centres. Require a nonempty list for every chosen pair. For three or four chosen stars also impose two necessary conditions.

* Each colour has at least $`k-1`$ edges among $`B`$ and the $`k`$ centres, since at most $`9-k`$ edges can touch the other vertices. Bound possible joins of that colour by both the number of lists containing it and half the number of centres incident with those lists, rounded down. Adding this upper bound to the known edges must reach $`k-1`$.
* For each three centres, some choice of distinct colours on their joining triangle from the three pair lists must pass the local tests on each of the 35 ways of adjoining four base vertices. Different triangles can have different witnesses.

Every true extension supplies these witnesses. The program uses the direct scorer for the bases and triangles and cross-checks deterministic samples of the faster single-star and pair tests.

## Packed scores

Use the [packed comparison](rootcount.md#checking-the-seven-set-calculations) with ten-bit fields. For $`n`$ doubles of which $`h`$ meet the root, let $`j`$ count balanced doubles avoiding the root and $`w`$ count root doubles whose opposite edge crosses the split. The extra success condition $`n-h-j\ge4`$ increases each table entry for the largest allowed $`j`$ to at least $`\min(n-h-4,4)`$. The cap is harmless since $`n-h\le7`$ on an actual split. The special test at $`(n,h)=(6,4)`$ is unchanged. The extra condition also respects the shortcut of increasing $`n`$ alone for an unassigned join. If it fails in that comparison, the actual $`n`$ can only be smaller, $`h,j`$ can only increase and a legal split can only become illegal.

A legal field holds $`7j+h-w`$. A root double making the split illegal contributes 48. Thresholds $`L`$ lie between $`-7`$ and $`34`$. The field is at most $`10\cdot48=480`$, so adding $`511-L`$ cannot carry and the bit of value 512 is clear exactly when the field is at most $`L`$. The special test accepts a value at most two or two values at most three.

Before joining two centres, skip a seven-set already having a triple. Otherwise its doubles come from four disjoint sources. These are doubles among the five base vertices, base edges matching a spoke of the first or of the second centre, and common spoke colours. The checker precomputes the contributions of the first three sources, switching the local bit for the second centre from 32 to 64. A joining colour can already occur only on the base. A base double becomes a triple, a base singleton supplies one further double, and an absent colour changes no double.

## Replay and scope

From the repository root, run with C++20 and assertions enabled.

```sh
set -e
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/two6.cpp" -o "$work/two6"
"$work/two6"
```

The generator gives 35,342 presentations and 2,078 representatives. The checker retained 15,445,880 stars, including 331,922 low stars. It made 696,534,395 pair checks after rejecting equal colours at a common position, 18,750,558 calls to `fill` and 397,113 calls to `triangles`. No selection survived. An actual extension would have survived, so at least one of any five specified vertices wins. Single-threaded replays took about six minutes of CPU time.

In [WildNineSix.lean](WildNineSix.lean), `six_spoke_rule` proves the slot count. The theorem `many_at_weight_six` gives the three winners from `RichThree`, `RainbowFour` and `SixCandidateTest 5`. Those are external inputs. The C++ search supplies the last input and has no kernel verification. The [nine-deletion theorem](nine-deletions.md) uses the five-candidate conclusion. The question whether every prescribed deletion wins remains open.
