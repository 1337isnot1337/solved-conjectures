# Three winning deletions in every one-factorization of order 16

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In every one-factorization of $`K_{16}`$ there are at least **three distinct vertices** whose deletion gives a colouring of $`K_{15}`$ admitting ten wild edges. Equivalently, given any two vertices one can find a winning deletion outside that pair. We also show by counting that at least **28 rainbow five-sets** avoid any two prescribed vertices. A vertex set is rainbow when all its edges have distinct colours.

Krystian Boruszewski's [exact order-16 result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/exact.md) implies one winning deletion. Indeed ten wild edges have at least six components. A two-vertex component would stay isolated in the matching containing its edge. Two singletons would be cut off together in the matching pairing them. The only remaining sizes are one singleton and five triples. The singleton is a leaf after adding any matching, so deleting it preserves connectivity for every colour. Here we guarantee three choices of singleton, allowing the ten edges to change.

For the [order-15 case](README.md) of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), the missing vertex in the completion is prescribed. That case remains open. Boruszewski's [prescribed-candidate rainbow search](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) gives four winning deletions in any rainbow six-set. The [fourteen-colour result](rootcount.md) gives three in any six-set using fourteen colours. Here we address factorizations with neither kind of six-set.

## At least 28 rainbow five-sets avoiding two vertices

Fix distinct vertices $`p,q`$. Write $`O`$ for the other fourteen. On four distinct points let $`w(a,b,c,d)`$ count the colours occurring twice. For fixed $`a,b,c`$ the sum over the thirteen choices of $`d`$ is three. Each edge of the triple supplies one term, by taking the mate of the third vertex in that edge's colour. Several terms can use the same $`d`$. This is the [slot count](structure.md#rainbow-sets-with-a-vertex-excluded).

Fix a pair $`a,b`$ in $`O`$. The edge multiplicities $`w(a,b,c,d)`$ on the fourteen other vertices give a cubic multigraph. Let $`e=w(a,b,p,q)`$. Delete $`p,q`$ and replace each positive multiplicity by one to obtain a simple graph $`H`$ on twelve vertices. For $`c`$ in $`H`$ put $`\delta_c=3-\deg_H(c)`$ and $`D=\sum_c\delta_c`$. Then $`D\ge6-2e`$, since removing the two vertices costs this much degree at the remaining vertices. Over the 91 choices of $`a,b`$ we have $`\sum e=21`$, by the same cubic count with $`p,q`$ fixed.

A nonedge $`cd`$ gives a rainbow four-set $`B=\{a,b,c,d\}`$. Give this nonedge the value
```math
L_{ab}(cd)=6-|N_H(c)\cup N_H(d)|
=\delta_c+\delta_d+|N_H(c)\cap N_H(d)|.
```
Write $`W`$ for the number of unordered pairs of nonadjacent neighbours of a vertex, summed over all vertices of $`H`$. The graph has $`48+D/2`$ nonedges and $`c`$ lies on $`8+\delta_c`$ of them. Thus
```math
\sum_{cd\text{ nonedge}}(L_{ab}(cd)-1)
=\frac{15}{2}D+\sum_c\delta_c^2+W-48 \ge 9-19e.
```

To see the inequality, use $`\delta_c^2\ge\delta_c`$ if $`D>6`$. For $`D\le6`$, write $`s,y,i`$ for the numbers of vertices of degrees three, two and zero, and $`t`$ for the triangle count. Then $`s\ge6`$, $`W=3s+y-3t`$, and
```math
W+\sum_c\delta_c^2-2D=3(s+i-t).
```
We claim $`t\le s+i`$. Outside four-clique components each degree-three vertex lies in at most two triangles.

- With no four-clique we have $`3t\le 2s+y\le3s`$.
- With exactly one four-clique, $`3(t-4)\le 2(s-4)+y`$ gives $`t\le s`$ unless $`s=y=6`$. In that case three or more triangles among the remaining eight vertices would require one of the two remaining degree-three vertices to lie in two triangles. Their shared edge must join the two degree-three vertices. These triangles then form a whole component, since the two other vertices have degree two. This leaves a four-cycle, hence only two triangles among those eight vertices.
- After removing two four-cliques the remaining four vertices satisfy the claim directly. A single triangle has either a degree-three vertex or an isolated fourth vertex. Two triangles give two degree-three vertices and four triangles give four.

Thus for $`D\le6`$ the lower bound is at least $`19D/2-48\ge9-19e`$. Summing over the 91 pairs gives at least $`91\cdot9-19\cdot21=420`$.

Now sum by rainbow four-set $`B`$. Let $`r(B)`$ count its rainbow extensions by a point of $`O\setminus B`$. Each of the other $`10-r(B)`$ points $`x`$ forms a nonrainbow four-set with some triple of $`B`$, by taking the endpoints of a repeated colour. For each of the three pairs $`a,b`$ in that triple, $`x`$ therefore belongs to the union of neighbourhoods defining $`L_{ab}(cd)`$ for the complementary pair $`c,d`$ of $`B`$. The six contributions $`L_{ab}(cd)-1`$ from $`B`$ sum to at most $`6\cdot5-3(10-r(B))=3r(B)`$. A rainbow five-set in $`O`$ is counted by five of these extension counts, giving at least $`420/15=28`$ such sets.

## Finding a seven-set outside the two possible winners

Suppose for a contradiction that only $`p,q`$ can win. Call these vertices exceptional and all vertices in $`O`$ ordinary. In a seven-set call a colour used twice a double and one used three times a triple. Whenever there is no triple, the [local tests](rootcount.md#which-seven-sets-supply-a-winning-root) must fail at every ordinary vertex of the seven-set.

Every six-set uses at most thirteen colours by the rainbow and fourteen-colour results. Choose a rainbow five-set in $`O`$ as above. Each of its five missing colours joins the five vertices to five distinct exterior points. This gives 25 occurrences among eleven exterior points, with at most three at each by the six-set bound. Thus at least three exterior points supply three occurrences apiece, since $`2\cdot11+2<25`$. One such point lies in $`O`$. Adjoining it gives a six-set $`C\subset O`$ with exactly two doubled colours, eleven single colours and two missing colours. No triple can arise from adding one point to a rainbow set.

Call an exterior vertex valid when adjoining it to $`C`$ creates no triple. Each doubled colour has two uncovered vertices in $`C`$, so at most four exterior vertices are invalid. If a valid vertex in $`O\setminus C`$ supplies a missing colour, adjoining it gives the required seven-set with six or seven doubles, no triple and a two-double deletion.

Suppose there is no such vertex. Each missing colour joins $`C`$ to six distinct exterior vertices. These six all lie in the set of invalid vertices together with $`p,q`$, which has size at most six. Equality forces exactly four invalid vertices, all ordinary, and both missing colours go to the same six vertices. Each invalid vertex supplies exactly one spoke in a doubled colour of $`C`$, since there are just four such spokes. In particular **both $`p`$ and $`q`$ are valid and supply both missing colours**.

For this **forced case** take $`U=C\cup\{p\}`$. It has six doubles and no triple. Test the six ordinary roots, allowing $`p`$ to win. Of the nine exterior vertices ignore $`q`$. For the remaining eight, the six spokes to $`C`$ have just two possible forms.

- Four ordinary valid vertices use no doubled or missing colour of $`C`$.
- Four invalid vertices use both missing colours and exactly one doubled colour of $`C`$.

Call the colours from a centre to the seven vertices of $`U`$ its star. For each such star, count $`r`$ using **all seven spokes** and the doubled colours of $`U`$. Each double leaves three vertices uncovered. Thus the sum of $`r`$ over the nine exterior stars is 18, so the sum of $`3-r`$ over the eight ordinary stars is at least six. Retain just the positive weights, as in the six-double search. Test all ordinary roots for each one- and two-star replacement. When $`p`$ is replaced, every vertex in the new seven-set is eligible. When $`p`$ remains, only $`p`$ is ineligible. In forming representatives keep $`p`$ distinguished. The search finds no pairwise compatible selection attaining weight six, excluding this case.

## Counting the exterior stars

We may now take $`U\subset O`$ with $`n=6`$ or $`7`$ doubles, no triple and a two-double six-set on deleting some vertex. In fact every seven-set with six doubles and no triple has this deletion property. Each double survives exactly three deletions. The sum of the seven counts is $`3\cdot6=18`$, less than $`7\cdot3`$, and every count is at least two. Once the six-double case is excluded we may therefore forbid **every seven-set contained in $`O`$ with six doubles and no triple**. This extra prohibition never applies to a set containing $`p`$ or $`q`$.

For each of the nine exterior vertices $`x`$ record the seven colours of its edges to $`U`$, called its star. Write $`r_x`$ for the number in colours doubled on $`U`$. Each double leaves three vertices uncovered, so $`\sum_x r_x=3n`$. Put $`e_x=1`$ for the two exceptional stars centred at $`p,q`$ and zero otherwise. When $`n=6`$ the weight $`3-r_x-e_x`$ sums to $`27-18-2=7`$. We need only the positive weights to reach seven.

When $`n=7`$, let $`c_x=1`$ if the star carries the unique colour absent on $`U`$, and zero otherwise. Seven stars carry that colour. The other two centres are joined in that colour. Define three weights as follows.

| Weight | Formula | Sum over the nine stars |
| --- | --- | ---: |
| $`a`$ | $`2-r_x+c_x-e_x`$ | 2 |
| $`b`$ | $`3-r_x-e_x`$ | 4 |
| $`d`$ | $`3-r_x+c_x-2e_x`$ | 9 |

These totals follow from $`\sum_x r_x=21`$, $`\sum_x c_x=7`$, $`\sum_x e_x=2`$. Omit stars with no positive weight. For each remaining star all three weights are nonnegative. Indeed $`a=b+c_x-1`$ and $`d=b+c_x-e_x`$, so if $`b\le0`$ only the case $`b=0,c_x=1,e_x=0`$ remains. First expose stars with $`a>0`$ until the total reaches two. Next allow stars with $`a=0,b>0`$ as well until the second total reaches four. Finally also allow stars with $`a=b=0,d>0`$ to reach nine. No star reserved for a later stage can help with an earlier target. A selection may include at most two exceptional centres and at most two stars lacking the missing colour.

## What the checker tests

The [C++20 checker](three.cpp) uses the direct scorer and packed arithmetic from [the fourteen-colour search](rootcount.cpp), extended to all seven root positions. The [bounds on the packed fields](rootcount.md#checking-the-seven-set-calculations) apply separately at each position. The scoring rules include the [score-43 regrouping](regroup43.md).

**Bases.** Start with the four two-double shapes of [Boruszewski's reduction](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/exact.md#reduction-to-six-vertices). The edges in the two colours form alternating paths or an alternating four-cycle. Up to relabelling vertices and colours the first matching is $`01,23`$ and the second is one of $`02,13`$, $`02,14`$, $`02,45`$, $`04,25`$. Extend by a seventh vertex as above. Use distinct spoke colours available at the corresponding vertices, avoiding the two doubled colours and including at least one of the two missing colours. Check every six-set for at most thirteen colours and require failure of the local tests for all ordinary vertices. In the forced case the seventh vertex is $`p`$ and must bring in both missing colours. In the other cases the seventh vertex is ordinary. The six starting vertices may be any two-double set without a triple, so this includes the bases obtained by the deletion count. These are the retained presentations.

To remove duplicates, record each doubled colour by its two edge masks. All other edges carry pairwise distinct colours, so the unordered list of these pairs suffices. Among all relabellings in order of nondecreasing number of incident doubled colours, use the least sorted encoding. In the forced case keep vertex $`p`$ last and sort only the other six. The code numbers the doubled colours first, then the single colours, leaving colour 14 absent when $`n=7`$.

**Single stars.** Enumerate distinct colours available at the corresponding vertices. For the forced case retain only ordinary stars with $`r\le2`$ of the two required types. For the cases with $`U\subset O`$, keep ordinary stars with $`r\le2`$ and exceptional stars with $`r\le1`$, plus ordinary carriers with $`r=3`$ when $`n=7`$. A tuple usable in both roles gives two candidates. In each allowed role test every seven-set formed from the centre and six base vertices. Require failure of the local tests and apply the extra six-double prohibition when applicable. Use the six-set colour bound on all choices of the centre with five base vertices.

**Pairs.** Reject any two stars agreeing at a base position. For their joining edge try colours absent from both stars, imposing the required joining colour for two noncarriers when $`n=7`$. On each of the 21 choices of five base vertices with the two centres, apply the same seven-set tests as for single stars. A pair is compatible when some colour survives all 21 choices. The search may still allow incompatible joins for different pairs. A real selection must pass every pair test.

Before the join, a choice of five gives twenty known edges. A triple makes further tests on that choice unnecessary. For the extra prohibition in the absence of a triple, if all fifteen colours occur, the join must create a triple to avoid six doubles. If fourteen occur, it must use a colour already present. In either case, any occurrence of the joining colour lies on a base edge, since the colour is absent on both stars. For the local tests the checker may first increment the double count alone by one. If even that gives no win, actually adding the edge cannot give a win, by the [packed-test argument](rootcount.md#checking-the-seven-set-calculations).

**Selections.** Use any fixed order within each group of stars, with earlier groups first. On selecting a star, keep later compatible candidates and stop if even all their weights together would miss the current target. Upon reaching a target, keep the remaining suffix and append all newly allowed stars compatible with the selection. This includes the increasing sequence of the actual stars having any positive weight until all targets are attained. On opening the second group the checker saves the list compatible with the first chosen star and tests its members against the other selected stars. All stars in this group lack the missing colour, so none can be added if two such stars have already been chosen. The last group, ordinary carriers with $`r=3`$, needs enumeration only when the first two targets have been met.

## Checked counts

The checker labels the forced case 0. The other two labels give the number of doubled colours on the ordinary seven-set.

| Case | Presentations | Representatives | Stars by group | Prefix calls by stage | Survivors |
| ---: | ---: | ---: | --- | --- | ---: |
| 0 | 1,446 | 240 | 202,642 | 87,151 | 0 |
| 6 | 578 | 42 | 72,175 | 31,580 | 0 |
| 7 | 51,350 | 3,680 | 2,303,104 / 6,788,257 / 10,457,034 | 3,851,970 / 2,786,387 / 2,310 | 0 |

Stars count retained tuples summed over the representatives, counting the ordinary and exceptional roles separately. Prefixes count entries into the selection procedure, including the empty selection and transitions between stages. The last group was generated for 1,033 representatives. The forced case cannot occur. No ordinary seven-set with six doubles and no triple is possible under the failure hypothesis. The remaining seven-double case is also excluded. This contradiction proves the result.

## Lean scope

[WildThreeRainbow.lean](WildThreeRainbow.lean) proves `rainbow_pair_count` for every one-factorization of order sixteen. At least 28 rainbow five-sets avoid each prescribed pair, with no hypothesis about six-sets or search outcomes. The [graph estimate](WildThreeDeficit.lean) counts ordered pairs of nonadjacent neighbours. For total deficit at most six, it uses degree-three vertices when there is no four-clique component and charges pairs to degree-two vertices when there is no triangle component. If [both components occur](WildThreeBlocks.lean), the proof restricts to the five remaining vertices.

For complementary pairs of a rainbow four-set, each failed extension is seen by at least one pair, so $`L_{ab}(cd)+L_{cd}(ab)\le 2+r(B)`$. Each rainbow five-set contributes $`5\cdot4\cdot3\cdot2=120`$ ordered quadruples, giving the bound $`2(182\cdot18-38\cdot42)/120=28`$.

The [reduction](WildThreeWitness.lean) works with the original labels and a parameter $`J`$ representing the local seven-vertex test. Assuming the six-set colour bound and passage of every labelled seven-set through $`J`$, `branch` supplies one of the three kinds of seven-set and proves success of any ordered search covering its admissible stars and pairs. This includes the [forced case](WildThreeCore.lean), the [weight targets](WildThreeQuotas.lean) and [completeness of the abstract selection procedure](WildThreeStages.lean). The corollary `local_obstruction` assumes that a covering search excludes every such presentation. It concludes that some six-set uses at least fourteen colours or a labelled seven-set fails $`J`$.

The instantiation of $`J`$ by the local completion criteria, reduction to representatives, coverage by the implemented search and its output are outside this formal proof. From the repository’s `lean/` directory with Mathlib built, run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_three.sh
```

The [script](verify_three.sh) compiled all fifteen `WildThree` modules on Lean 4.35.0 with warnings treated as errors. Seven statement checks, 57 public theorem axiom checks and kernel replay of all fifteen modules passed. The axiom lists contain only subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction and scope

From the repository root run the following with a C++20 compiler, leaving assertions enabled.

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/three.cpp" -o "$work/three"
"$work/three"
```

One replay took 504 seconds on one thread with peak memory under 8 MiB. The checker compares the packed win tests with direct split enumeration on deterministic samples of stars and joins. The exclusion uses complete enumeration. It relies on the written reduction, [the earlier root counts](rootcount.md) and their cited local completion tests. The C++ search has no formal verification.

On 26 December 2026 I compared the result with the linked order-16 proof, the prescribed-candidate rainbow result and the existing order-15 work here. This result gives three winning deletions without any hypothesis on the colours of six-sets. The bound need not be sharp.
