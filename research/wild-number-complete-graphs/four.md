# Four winning deletions in every one-factorization of order 16

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In every one-factorization of $`K_{16}`$ there are at least **four distinct vertices** whose deletion gives a colouring of $`K_{15}`$ admitting ten wild edges. Equivalently, given any three vertices one can find a winning deletion outside that triple. We also show by counting that at least **28 rainbow five-sets** avoid any two prescribed vertices and at least **11** avoid any three. A vertex set is rainbow when all its edges have distinct colours.

Krystian Boruszewski's [exact order-16 result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/exact.md) implies one winning deletion. Indeed ten wild edges have at least six components. A two-vertex component would stay isolated in the matching containing its edge. Two singletons would be cut off together in the matching pairing them. The only remaining sizes are one singleton and five triples. The singleton is a leaf after adding any matching, so deleting it preserves connectivity for every colour. Here we guarantee four choices of singleton, allowing the ten edges to change.

For the [order-15 case](README.md) of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), the missing vertex in the completion is prescribed. That case remains open. Boruszewski's [prescribed-candidate rainbow search](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) gives four winning deletions in any rainbow six-set. We will obtain four globally without assuming such a set exists.

## Rainbow five-sets avoiding two or three vertices

Exclude a set $`E`$ of $`u=2`$ or $`3`$ vertices and write $`O`$ for the other $`m=16-u`$. On four distinct points let $`w(a,b,c,d)`$ count the colours occurring twice. For fixed $`a,b,c`$ the sum over the thirteen choices of $`d`$ is three. Each edge of the triple supplies one term, by taking the mate of the third vertex in that edge's colour. Several terms can use the same $`d`$. This is the [slot count](structure.md#rainbow-sets-with-a-vertex-excluded).

Fix a pair $`a,b`$ in $`O`$. The edge multiplicities $`w(a,b,c,d)`$ on the fourteen other vertices give a cubic multigraph. Let $`e`$ count its edges internal to $`E`$, with multiplicity. Summed over the choices of $`ab`$, this gives 21 when $`u=2`$ and 54 when $`u=3`$. Indeed each pair of $`E`$ defines its own cubic multigraph with 21 edges, of which 18 remain upon deleting one further vertex.

Delete $`E`$ from the graph for $`ab`$ and replace each positive multiplicity by one, obtaining a simple graph $`H`$ on $`m-2`$ vertices. Put $`\delta_c=3-\deg_H(c)`$ and $`D=\sum_c\delta_c\ge3u-2e`$, since that much degree is lost to deleted vertices.

A nonedge $`cd`$ gives a rainbow four-set $`B=\{a,b,c,d\}`$. Give this nonedge the value
```math
L_{ab}(cd)=6-|N_H(c)\cup N_H(d)|
=\delta_c+\delta_d+|N_H(c)\cap N_H(d)|.
```
Write $`W`$ for the number of unordered pairs of nonadjacent neighbours of a vertex, summed over all vertices of $`H`$. The graph has $`((m-2)(m-6)+D)/2`$ nonedges and $`c`$ lies on $`m-6+\delta_c`$ of them. Thus
```math
\sum_{cd\text{ nonedge}}(L_{ab}(cd)-u/2)
=(m-6-u/4)D+\sum_c\delta_c^2+W-u(m-2)(m-6)/4.
```

For $`D\le3u`$, write $`s,y,i,t`$ for the numbers of degree-three vertices, degree-two vertices, isolates and triangles. Then $`s\ge m-2-3u`$, $`W=3s+y-3t`$, and
```math
W+\sum_c\delta_c^2-2D=3(s+i-t).
```
We claim $`t\le s+i+u-2`$. Outside four-clique components each degree-three vertex lies in at most two triangles.

- For $`u=2`$, $`s\ge6`$. With no four-clique we have $`3t\le 2s+y\le3s`$. With exactly one four-clique, $`3(t-4)\le 2(s-4)+y`$ gives $`t\le s`$ unless $`s=y=6`$. In that case three or more triangles among the remaining eight vertices would require one of the two remaining degree-three vertices to lie in two triangles. Their shared edge must join the two degree-three vertices. These triangles then form a whole component, since the two other vertices have degree two. This leaves a four-cycle, hence only two triangles among those eight vertices.
- For $`u=3`$, $`s\ge2`$. With no four-clique, $`3t\le2s+y\le s+11`$ gives the claim unless $`s=2,y=9,t=4`$. As above, two triangles then form a whole four-vertex component. The remaining seven degree-two vertices give at most one further triangle. With exactly one four-clique, let $`s',t'`$ be the corresponding counts on the remaining seven vertices. Now $`3t'\le s'+7`$ gives $`t'\le s'+1`$ if $`s'\ge1`$. Otherwise two triangles leave an isolate.
- After removing two four-cliques the remaining graph has three or four vertices. On three vertices there is at most one triangle. On four vertices a single triangle has either a degree-three vertex or an isolated fourth vertex. Two triangles give two degree-three vertices and four triangles give four.

Substitute $`\sum\delta_c^2+W\ge2D-3(u-2)`$ and $`D\ge3u-2e`$ in the nonedge sum. When $`D>3u`$, use $`\sum\delta_c^2\ge D`$ and $`D\ge3u+2`$ instead, since $`D\equiv m-2\pmod2`$. The resulting lower bounds are as follows.

| $`u`$ | Pairs $`ab`$ | Lower bound per pair | Total lower bound |
| ---: | ---: | ---: | ---: |
| 2 | 91 | $`9-19e`$ | $`91\cdot9-19\cdot21=420`$ |
| 3 | 78 | $`(27-33e)/2`$ | $`(78\cdot27-33\cdot54)/2=162`$ |

Now sum by rainbow four-set $`B`$. Let $`r(B)`$ count its rainbow extensions by a point of $`O\setminus B`$. Each of the other $`m-4-r(B)`$ points $`x`$ forms a nonrainbow four-set with some triple of $`B`$, by taking the endpoints of a repeated colour. For each of the three pairs $`a,b`$ in that triple, $`x`$ therefore belongs to the union of neighbourhoods defining $`L_{ab}(cd)`$ for the complementary pair $`c,d`$ of $`B`$. The six contributions $`L_{ab}(cd)-u/2`$ from $`B`$ sum to at most $`6(6-u/2)-3(m-4-r(B))=3r(B)`$. A rainbow five-set in $`O`$ is counted by five of these extension counts. Dividing the lower bounds by fifteen and rounding up gives 28 and 11.

## Six families of seven-sets

Suppose for a contradiction that all winning deletions lie in a set $`E`$ of size three. Call these vertices exceptional and the vertices of $`O`$ ordinary. A colour used twice on a set is a double, and one used three times is a triple. On every seven-set with no triple the [local tests](rootcount.md#which-seven-sets-supply-a-winning-root) must fail at every ordinary vertex. The [fourteen-colour theorem](rootcount.md) and the rainbow result imply that **every six-set missing at least one exceptional vertex uses at most thirteen colours**. The argument leaves open the possibility that a six-set containing all three exceptions uses fourteen colours.

Call a six-set with two doubles and no triple a core. It uses thirteen colours. For an exterior vertex $`x`$, let $`h_x,m_x`$ count its six edges to the core in doubled and missing colours of the core respectively. Say $`x`$ is valid if $`h_x=0`$. Adjoining a valid vertex gives a seven-set $`U`$ with no triple and $`n=8-m_x`$ doubles. Over the ten exterior vertices the totals of $`h_x,m_x`$ are 4 and 12. Each double has two uncovered vertices, and each missing colour has six.

### When there is an ordinary core

Choose such a core $`C\subset O`$. If a valid ordinary vertex brings in a missing colour, take it as the seventh vertex. The resulting $`U\subset O`$ gives **O6** or **O7** according as $`n=6`$ or $`7`$.

Otherwise let $`e_x`$ be the indicator that $`x`$ is exceptional. Then
```math
s_x=2(h_x+e_x)-m_x\ge0,\qquad \sum_xs_x=2(4+3)-12=2.
```
Consequently every $`s_x\le2`$. One of the three exceptional vertices, say $`p`$, has $`s_p=0`$, forcing $`h_p=0,m_p=2`$. Take $`U=C\cup\{p\}`$, case **P** with $`n=6`$. Keep $`0\le s_x\le2`$ for the remaining vertices using their six edges to $`C`$.

### When there is no ordinary core

Take a rainbow five-set $`F\subset O`$ as proved above. For each exterior vertex call the number of its edges into $`F`$ in the five missing colours its rank. Adding a vertex of rank $`j`$ creates $`5-j`$ doubles and no triple. Hence the rank is at most three by the six-set colour bound and at most two for an ordinary exterior vertex by the absence of an ordinary core. The sum of ranks is $`25=8\cdot2+3\cdot3`$ by the perfect matchings. Thus every ordinary exterior vertex has rank two and every exception rank three.

Fix an exception $`p`$. The six-set $`C=F\cup\{p\}`$ is a core. If a valid ordinary vertex brings in a missing colour, take it as the seventh vertex. This gives **S6** or **S7** according as $`n=6`$ or $`7`$. Deleting $`p`$ leaves three doubles.

Otherwise the six distinct exterior mates of $`C`$ in each missing colour lie among the invalid vertices and the two remaining exceptions $`q,r`$. There are at most four invalid vertices. Equality forces exactly four ordinary invalid vertices, each carrying both missing colours and exactly one doubled colour since $`\sum h_x=4`$. Both $`q,r`$ are valid and carry both missing colours. Take $`U=C\cup\{q\}`$, case **S0** with six doubles. Deleting either $`p`$ or $`q`$ leaves two doubles. In this case ignore $`r`$ and keep only the eight ordinary exterior vertices, each with $`(h_x,m_x)=(0,0)`$ or $`(1,2)`$.

### Two extra exclusions

A seven-set without a triple and with six doubles has a core among its six-subsets whenever it contains at most two exceptions. Each double survives three deletions, so the sum of the seven surviving double counts is $`3\cdot6=18<7\cdot3`$. Each count is at least two by the six-set bound. Thus after excluding O6 we forbid every such ordinary seven-set when testing O7.

When testing S7 we also exclude any seven-set with six doubles and no triple consisting of $`F`$ and two vertices with at most one exception. If all are ordinary, the core just found is impossible. With one exception this is S6 by the ranks on $`F`$, so run S6 before S7. The test in S7 requires $`F`$ itself.

## Counting the exterior stars

For each exterior vertex $`x`$ record its seven edges to $`U`$, called its star. Write $`r_x`$ for the number of these edges in colours doubled on $`U`$. Each double leaves three vertices uncovered, so $`\sum_x r_x=3n`$ over the nine stars. As before, $`e_x=1`$ at exceptional vertices and zero elsewhere. Use weight
```math
b_x=3-r_x-e_x.
```
For $`n=7`$ let $`c_x=1`$ if the star carries the unique colour absent on $`U`$ and zero otherwise. Seven stars carry this colour. The remaining two centres must be joined in it. Use two further weights
```math
a_x=b_x+c_x-1,\qquad d_x=b_x+c_x-e_x.
```

The following are lower bounds on the weight totals needed from a selection. In all cases except S0 use the nine stars and the identities above, counting the indicated number of exterior exceptions. In S0 the eight ordinary stars have total $`r_x`$ at most 18.

| Case | Exceptions in $`U`$ | Exterior exceptions used at most | $`n`$ | $`a`$ | $`b`$ | $`d`$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| O6 | None | 3 | 6 | — | 6 | — |
| O7 | None | 3 | 7 | 1 | 3 | 7 |
| P | $`p`$ | 2 | 6 | — | 7 | — |
| S0 | $`p,q`$ | 0 | 6 | — | 6 | — |
| S6 | $`p`$ | 2 | 6 | — | 7 | — |
| S7 | $`p`$ | 2 | 7 | 2 | 4 | 9 |

Omit stars with no positive weight. All the remaining weights are nonnegative. Indeed for $`n=7`$, if $`b_x\le0`$ only the case $`b_x=0,c_x=1,e_x=0`$ remains. First expose stars with $`a_x>0`$ until the first target is met. Then also allow stars with $`a_x=0,b_x>0`$ to reach the second target. Finally add the group with $`a_x=b_x=0,d_x>0`$ to reach the last target. No star in a later group can help meet an earlier target. With $`n=6`$ just use stars with $`b_x>0`$.

## What the checker tests

The [C++20 checker](four.cpp) uses the direct scorer and packed arithmetic from [the fourteen-colour search](rootcount.cpp), extended to all seven root positions. The [bounds on the packed fields](rootcount.md#checking-the-seven-set-calculations) apply separately at each position. The scoring rules include the [score-43 regrouping](regroup43.md).

**Bases.** Start with the four two-double shapes of [Boruszewski's reduction](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/exact.md#reduction-to-six-vertices). The edges in the two colours form alternating paths or an alternating four-cycle. Up to relabelling vertices and colours the first matching is $`01,23`$ and the second is one of $`02,13`$, $`02,14`$, $`02,45`$, $`04,25`$. Extend by a seventh vertex as above. Use distinct spoke colours available at the corresponding vertices, avoiding the two doubled colours and including at least one of the two missing colours. Check every six-set for at most thirteen colours and require failure of the local tests for all ordinary vertices. In P the seventh vertex is exceptional and brings in both missing colours. For each S case designate $`p`$ at any common vertex of the two original doubles. Deleting it from the core leaves the rainbow five-set. Run the S0 test if $`n=6`$ and deleting $`p`$ from the seven-set leaves two doubles, and S6 or S7 if deleting it leaves three. Count each retained designation as a presentation.

To remove duplicates, record each doubled colour by its two edge masks. All other edges carry pairwise distinct colours, so the unordered list of these pairs suffices. Among all relabellings in order of nondecreasing number of incident doubled colours, use the least sorted encoding. In P fix $`p`$ last and sort only the other six. In the S cases use positions zero through four for $`F`$, five for $`p`$ and six for the added vertex, permuting just $`F`$. The code numbers the doubled colours first, then the single colours, leaving colour 14 absent when $`n=7`$.

**Single stars.** Enumerate distinct colours available at the corresponding vertices. Keep ordinary stars with $`r\le2`$ and exceptional stars with $`r\le1`$, plus ordinary carriers with $`r=3`$ when $`n=7`$. Use the role restrictions of P and S0 and the exact ranks on $`F`$ in every S case. A tuple usable in both roles gives two candidates. Check every seven-set formed by the centre with six base vertices. The local tests must fail at every ordinary vertex. Apply the two extra exclusions where applicable. Use the thirteen-colour bound on every six-set consisting of the centre and five base vertices. Each such six-set contains at most two exceptions, since in S0 all chosen centres are ordinary. In the S cases also reject every ordinary core formed this way.

**Pairs.** Reject any two stars agreeing at a base position. For their joining edge try colours absent from both stars, imposing the required joining colour for two noncarriers when $`n=7`$. On each of the 21 choices of five base vertices with the two centres, apply the same seven-set tests as for single stars. A pair is compatible when some colour survives all 21 choices. The search may still allow incompatible joins for different pairs. A real selection must pass every pair test.

Before the join, a choice of five gives twenty known edges. A triple makes further tests on that choice unnecessary. For the extra prohibition in the absence of a triple, if all fifteen colours occur, the join must create a triple to avoid six doubles. If fourteen occur, it must use a colour already present. In either case, any occurrence of the joining colour lies on a base edge, since the colour is absent on both stars. For the local tests the checker may first increment the double count alone by one. If even that gives no win, actually adding the edge cannot give a win, by the [packed-test argument](rootcount.md#checking-the-seven-set-calculations).

**Selections.** Use any fixed order within each group of stars, with earlier groups first. On selecting a star, keep later compatible candidates and stop if even all their weights together would miss the current target. Upon reaching a target, keep the remaining suffix and append all newly allowed stars compatible with the selection. This includes the increasing sequence of the actual stars having any positive weight until all targets are attained. For $`n=7`$ the checker orders the first group by decreasing $`b_x`$ and saves the lists of candidates in each later group compatible with the first chosen star, then tests their members against the rest of the selection. The middle group consists only of noncarriers. None can be added if two noncarriers have already been chosen. Only the last group requires an extra star enumeration.

**Matching capacity.** When all targets are reached with $`k`$ chosen centres, every colour must have at least $`k-1`$ edges among these centres together with $`U`$, since at most $`9-k`$ of its eight edges can touch a remaining vertex. For a fixed colour let $`j`$ count pairs of centres allowing that joining colour, and $`v`$ count distinct centres on those pairs. At most $`\min(j,\lfloor v/2\rfloor)`$ of the joins can use the colour. Add this upper bound to the known count on $`U`$ and the selected stars. Reject the selection if any colour falls short. Every subset of the actual centres passes this test.

**Triangles.** In O7 apply one further check after capacity. For each three selected centres try all assignments of distinct colours on their three joins from the respective pair lists. For a surviving assignment, every one of the 35 choices of four base vertices and the three centres must give no local win at any ordinary vertex. As before, a triple disables the local tests, and a wholly ordinary seven-set with six doubles and no triple is forbidden. Different triangles may use different assignments. The actual joining colours would satisfy every triangle simultaneously.

## Checked counts

Stars count the retained tuples summed over the representatives, with ordinary and exceptional roles counted separately. Prefix calls include the empty selection and transitions between stages. For O7 and S7 the three entries run in order of the $`a,b,d`$ stages.

| Case | Presentations | Representatives | Stars by group | Prefix calls by stage | Survivors |
| --- | ---: | ---: | --- | --- | ---: |
| O6 | 578 | 42 | 72,175 | 36,032 | 0 |
| O7 | 51,350 | 3,680 | 2,303,104 / 6,788,257 / 34,118,266 | 2,306,784 / 3,213,707 / 616,125 | 0 |
| P | 1,446 | 240 | 481,492 | 294,938 | 0 |
| S0 | 3,348 | 534 | 288,111 | 126,999 | 0 |
| S6 | 842 | 193 | 155,856 | 63,473 | 0 |
| S7 | 74,252 | 11,766 | 2,184,878 / 9,168,284 / 5,680,213 | 2,558,883 / 1,712,029 / 2,724 | 0 |

The last group was enumerated for 3,606 representatives of O7 and 1,461 of S7. In O7 the triangle test was needed on two selections. One forced the same colour on two incident joins. The only assignment for the other gave a local win. No family admits a selection passing all the required tests. The failure assumption would provide one in at least one family, so this proves the theorem.

## Lean scope

For every one-factorization of order sixteen, [WildFourRainbow.lean](WildFourRainbow.lean) proves `rainbow_pair_count` and `rainbow_triple_count`. These give the bounds 28 and 11 above without any assumption on six-sets or the outcome of a search. The formal proof uses [ordered nonedges](WildFourDeficit.lean) and counts complementary pairs of a rainbow four-set. Each failed extension is seen on at least one side of every pairing. Each rainbow five-set contributes 120 ordered quadruples with an extending vertex.

The [reduction](WildFourWitness.lean) keeps the original vertex labels. It takes a predicate $`J`$ on a labelled seven-set and its exceptional vertices. Assume that every six-set omitting at least one exception uses at most thirteen colours and every labelled seven-set passes $`J`$. Then `branch` gives one of the six families and proves that every ordered search covering that presentation succeeds. This uses [saturation](WildFourSaturation.lean), the [weight bounds](WildFourQuotas.lean), [matching capacity](WildFourCapacity.lean), the [triangle constraints](WildFourReduction.lean) and [completeness of the staged search](WildFourStages.lean).

The corollary `local_obstruction` assumes that every such presentation admits a covering search with no success. It concludes that a six-set omitting at least one exception has at least fourteen colours or that some labelled seven-set fails $`J`$. The application to winning deletions uses the written local completion tests, the reduction to representatives and the concrete search. Lean checks the abstract implication. The coverage and output of the C++ program are separate computational evidence.

Run the [Lean verification](verify_four.sh) from the repository root with the pinned dependencies built.

```sh
cd lean
lake env bash ../research/wild-number-complete-graphs/verify_four.sh
```

Lean 4.35.0 compiled nineteen modules, including the [ten-vertex example](rainbow11.md#why-ten-vertices-do-not-suffice), with warnings treated as errors. Twelve statement checks, 76 public theorem axiom checks and kernel replay of all nineteen modules passed. The axiom lists contain only subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction and scope

From the repository root run the following with a C++20 compiler, leaving assertions enabled.

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/four.cpp" -o "$work/four"
"$work/four"
```

An optional single argument such as `O7` runs just that family. All six are required for the proof. Replaying them separately took about 32 minutes of single-threaded computation in total. A second run of all six families took 28 minutes 10 seconds and reproduced the counts for every family. The checker compares the packed win tests with direct split enumeration on deterministic samples of stars and joins. The triangle test uses direct enumeration of splits. The exclusion itself uses the complete search and the cited local completion results. No formal verification of the C++ search is claimed.

Clear1nsight used OpenAI Codex for the proof, implementation and verification. A separate Codex audit independently reconstructed the presentations, sampled 63,860 retained star roles and 270,000 pair tests, and reconstructed both O7 triangle rejections. On 26 December 2026 I compared the statement with the linked order-16 proof, the prescribed-candidate rainbow search and the existing order-15 work here. We guarantee four winning deletions without a hypothesis on the colours of any six-set. The bound need not be sharp, and the argument does not specify a successful deletion in advance.
