# Nine collisions on seven ordinary vertices

**Seven winning deletions for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** Every ten vertices of a one-factorization of $`K_{16}`$ contain a vertex whose deletion admits ten wild edges on the remaining $`K_{15}`$. Equivalently there are at least **seven winning deletions**. The wild edges may depend on the deletion. The [prescribed-deletion problem](README.md) remains open.

The earlier [six-deletion result](six.md) uses a seven-set with at most seven collisions. To go further we allow a vertex outside the ten-set. Krystian Boruszewski’s [order-seven symmetry result](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/seven-deletions) and [stronger symmetry test](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/order-four/README.md#klein-four-group-actions) already give all sixteen deletions in their respective classes. The bound here makes no symmetry assumption.

This completes the [reduction on ten vertices](seven.md). Use its notation, including $`O`$ for the ten ordinary vertices and $`E`$ for the other six. Assume no ordinary vertex is a winning deletion. Every ordinary six-set has weight at least three, and some attain three. Every seven-set with no exceptions has weight at least nine and one with a single exception has weight at least seven.

Call an ordinary six-set $`C`$ of weight three tight. For $`x\notin C`$ put $`R_C(x)=W(C\cup\{x\})-W(C)`$. The [equality for tight sets](seven.md#remaining-alternative) forces
```math
W(C\cup\{x\})=
\begin{cases}
9 & x\in O,
\\ 7 & x\in E.
\end{cases}
```
Indeed $`\sum_{x\notin C}R_C(x)=48`$, exactly the sum of four lower bounds of six and six lower bounds of four.

Choose an ordinary seven-set $`B`$ containing as many tight six-sets as possible. Write $`m`$ for this maximum. We have $`m\ge1`$ and $`W(B)=9`$. We use all the tight six-sets of $`B`$ to constrain stars extending it.

## Bases and tests

The [checker](nine.cpp) generates bases in two steps.

1. On six vertices choose either one tripled colour or three doubled colours. These are the only ways to have three collisions. In the first case choose a perfect matching. In the second choose an unordered collection of three pairs of disjoint edges, with no edge chosen twice. Give each remaining edge a separate colour. Identify choices up to vertex and colour permutations.
2. Append a seventh vertex using distinct colours available at the corresponding positions. Require $`R_C(x)=6`$. For colours missing on $`C`$ use consecutive new labels in order of first occurrence. Require all six-subsets to have weight at least three and the [local split tests](rootcount.md#which-seven-sets-supply-a-winning-root) to fail at every vertex. Count these choices as seven-set presentations.

To identify isomorphic colourings the program reads edges $`ij`$ with $`i<j`$ by increasing $`j`$, then $`i`$, naming colours by first appearance. It uses the least sequence over all vertex orders on six points. On seven points it first sorts vertices by the weight remaining after deletion, breaking ties by the number of incident edges in tripled colours. It tries every order within ties. These sorting keys are invariant under isomorphism. An actual maximizing set $`B`$ occurs by starting with any of its tight six-subsets.

Use the following lower bounds. As in the earlier reduction, the weight of any seven-set is at least six. For each subsequent row, sum the bounds on all single-vertex deletions and divide by the number of deletions that preserve a given collision, rounding up.

| Size | No exceptions | One exception | Two exceptions |
| --- | ---: | ---: | ---: |
| Seven | 9 | 7 | 6 |
| Eight | 18 | 15 | 13 |
| Nine | 33 | 28 | 25 |

On every seven-set tested after replacing one or two base vertices, require the applicable lower bound. Each six-subset must have weight at least three if ordinary and at least two otherwise. Require the exact extension weight above for every tight six-subset present. In an ordinary seven-set at most $`m`$ of the six-subsets may be tight. Apply the same local tests at every ordinary vertex, including any ordinary centre. A colour occurring three times disables the split tests on that seven-set. The weight conditions remain in force.

## Three pivots

Use the [pivot method](seven.md#eight-collisions-on-seven-ordinary-vertices) with the new bounds. For each of the nine centres outside $`B`$, write $`r=R_B(x)`$ for the weight added by its star. Each of the three ordinary centres has $`r\ge9`$ and each of the six exceptional ones has $`r\ge6`$. Call a centre attaining its lower bound a pivot. Since
```math
\sum_{x\notin B}R_B(x)=5\cdot21-4\cdot9=69=3\cdot9+6\cdot6+6,
```
at most six centres exceed their bounds. So there are at least three pivots.

For each type of pivot enumerate sets $`M`$ of seven spoke colours with $`\sum_{c\in M}t_c(B)=r`$. Write $`Q_i`$ for the colours incident with $`i`$ in $`B`$, and $`d_i=W(B\setminus\{i\})`$. The spoke colour $`c_i`$ at $`i`$ must avoid $`Q_i`$. Replacing $`i`$ by the centre yields weight
```math
d_i+r-t_{c_i}(B)-|M\cap Q_i|.
```
Indeed a new collision lost on deleting $`i`$ uses either its spoke or a base edge at $`i`$. These are disjoint possibilities by properness. Require this expression to be at least nine for an ordinary centre and at least seven for an exceptional centre, with equality if $`d_i=3`$. Assign all seven colours bijectively to eligible positions. Require all seven replacements to pass the tests above.

Two stars must disagree at every base position. For their joining edge try colours $`c`$ absent from both stars. Require that the nine-set weight
```math
9+r+r'+|M\cap M'|+t_c(B)
```
meets its bound in the table. The intersection counts collisions between the two stars. The last term counts collisions involving their join, which can only pair with a base edge. A pair is compatible if one joining colour survives this test and all 21 replacements of two base positions by the two centres. We may allow choices on different pairs to be independent since the actual joins would pass simultaneously.

Enumerate all triangles of compatible pivots in increasing index order. For each triangle count a survivor in any of the following cases.

1. All three pivots are ordinary.
2. Another pivot is compatible with all three.
3. Some ordinary star with $`r=10`$ passes the same single-star tests and is compatible with all three.

These tests cover an actual triangle. If the first two cases fail, there are exactly three actual pivots, including an exception. The other six centres must each exceed their own lower bound by exactly one because the total excess is six. At least one is ordinary and therefore gives the third case.

## Counts and replay

| Six-set presentations | Six-set representatives | Seven-set presentations | Seven-set representatives |
| ---: | ---: | ---: | ---: |
| 6,240 | 20 | 383,062 | 55,652 |

| Ordinary pivots | Exceptional pivots | Compatible pairs | Triangles | Ordinary stars at ten | Survivors |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3,698,171 | 812,634 | 26,192 | 175 | 2,718 | 0 |

The second table sums counts over the seven-set representatives. Of the 175 triangles, 103 have three exceptional centres and 72 have two. None admits a fourth pivot. The ordinary stars at ten are generated for the six representatives with a triangle. None of these stars is compatible with an entire triangle. This excludes the last alternative and proves the claim.

Run from the directory containing the file with assertions enabled.

```sh
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native nine.cpp -o "$work/nine"
"$work/nine"
```

A single-threaded replay took about 132 seconds. The program uses the [packed comparison](rootcount.md#checking-the-seven-set-calculations) through score 43, as in [four.cpp](four.cpp). It checks the packed result against direct split enumeration at every 65,537th evaluation on a seven-set without a tripled colour. The exclusion uses a written reduction and the full C++ computation. The checker and its output have no proof-assistant verification.


## What is proved in Lean

The [ten-set alternative](WildSevenCore.lean) is unconditional. In every ten-set $`O`$ there is either a six-set of weight at most three, or a six-set in $`O`$ that can be extended by one point outside $`O`$ to a seven-set of weight at most six. Under the lower bounds in [the reduction](seven.md) this forces an ordinary six-set of weight exactly three.

The [final theorem](WildSeven.lean) uses the [cut definition of a win](WildSix.lean) and three groups of inputs.

* [`RichThree`](WildSevenOne.lean) supplies three winners in each six-set using at least fourteen colours. See the [fourteen-colour proof](rootcount.md) and [Boruszewski's rainbow result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six).
* [`SevenTests`](WildSix.lean) supplies the previous [three seven-set exclusions](six.md).
* [`TenTests`](WildSevenTests.lean) states the three additional exclusions proved using [one6.cpp](one6.cpp), [seven8.cpp](seven8.cpp) and [nine.cpp](nine.cpp).

Lean derives the weight bounds, equality on every tight six-set, the choice of base, the required pivot counts and the final implication. The finite exclusions, including the enumeration of representatives and the compatibility tests, remain computer-assisted written proofs. Run the [replay](verify_seven.sh) from the repository root with the pinned Lean dependencies built.

```sh
cd lean
lake env bash ../research/wild-number-complete-graphs/verify_seven.sh
```

The script rebuilds fourteen supporting and nine new modules, checks three explicit statements, audits all forty public theorems of the new modules and runs kernel replay.
