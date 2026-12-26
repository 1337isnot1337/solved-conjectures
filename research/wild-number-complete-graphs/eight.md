# Eight winning deletions in every one-factorization of order 16

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In every one-factorization of $`K_{16}`$, at least **eight distinct vertices** have the following property. After deleting that vertex, one can add ten wild edges to connect each colour class on the remaining $`K_{15}`$. The wild edges may depend on the deletion. Equivalently, any nine proposed vertices contain a winning deletion. Indeed, if there were at most seven winners, one could choose nine vertices avoiding them.

This strengthens the [seven-deletion bound](nine.md) without requiring symmetry or a team split. The order-15 case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) asks whether **every prescribed deletion** works. That problem remains open. The [two-team result](four-mixed.md) covers every prescribed deletion if some partition into teams of eight has at most four colours mixing internal and crossing edges.

## Inputs and strategy

Krystian Boruszewski’s [order-16 theorem](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/exact.md) already implies one winning deletion by the [component argument](four.md). He obtained [four choices in a rainbow six-set](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) and all sixteen choices under [order-seven symmetry](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/seven-deletions) or [a Klein four-group action](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/order-four/README.md#klein-four-group-actions).

We use his rainbow six-set result together with [the fourteen-colour six-set theorem](rootcount.md), [the seven-set exclusions](six.md#locating-a-winner-within-the-seven-set) and [the local split tests](rootcount.md#which-seven-sets-supply-a-winning-root). Those tests combine his [endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md), his refinements at [score 40](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity40.md), [41](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity41.md) and [42](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity42.md), and [regrouping at 43](regroup43.md).

Let $`O`$ consist of nine ordinary vertices and $`E`$ of the other seven, called exceptional. Suppose no ordinary vertex is a winning deletion. Write $`W(S)`$ for the number of unordered pairs of same-coloured edges in $`S`$ and $`R_S(x)=W(S\cup\{x\})-W(S)`$ for the increment at an exterior vertex. We use the [weight identities](seven.md). A six-set containing at most two exceptional vertices must miss at least two colours, since otherwise it contains at least three winners and one must be ordinary. Thus its weight is at least two. The seven-set exclusions give weight at least eight on every ordinary seven-set.

The [ten-vertex argument](seven.md#remaining-alternative) had a forced equality for every extension of a six-set of weight three. With nine ordinary vertices the same averaging permits two units of excess at minimum seven-set weight nine. We first force a six-set of weight three using the incidences of repeated colours. We then use the unfilled colours at individual vertices to find enough exterior stars to test together.

Clear1nsight used OpenAI Codex to develop this reduction, implement the searches and check the written and Lean arguments.

## One exceptional vertex

Repeat the [search for one exception and six collisions](seven.md#one-exception-and-six-collisions), which uses [Boruszewski’s four shapes on six vertices](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/exact.md#reduction-to-six-vertices). The base is $`B=C\cup\{p\}`$ of weight six, with $`C`$ an ordinary six-set of weight $`d`$ and $`p`$ exceptional. Here $`r`$ counts spokes of an exterior star coloured with one of the six doubled colours of $`B`$, and $`e`$ is 1 for an exceptional centre and 0 otherwise. Two changes are needed.

* If an ordinary six-set $`C`$ has weight two, its three ordinary exterior vertices each have $`R_C(x)\ge6`$. Some exceptional vertex contributes at most $`\lfloor(52-18)/7\rfloor=4`$. This gives a seven-set of weight at most six, hence exactly six. We can therefore exclude $`d=2`$ first and then assume all ordinary six-sets have weight at least three when testing $`d\ge3`$.
* On a seven-set with one exception, six of the nine exterior vertices are exceptional. Each doubled colour of the base has three spokes leaving it. Thus the sum of $`3-r-e`$ is now $`27-18-6=3`$. The positive terms alone sum to at least three. Select stars giving positive terms until the sum reaches at least three, permitting up to six exceptional centres. As before, extend to four centres using the residual average of $`r`$. While fewer than four are selected, at least six stars remain and their total $`r`$ is at most eighteen, so one can always add a star with $`r\le3`$.

With `ORDINARY=9`, the [checker](one6.cpp) gives 6,752 presentations and 429 representatives, 574,927 positive star roles, 1,244,410 selection prefixes, 11,270,448 additional stars, 138,709 calls to the triangle routine and zero survivors. Thus every ordinary six-set has weight at least three, and every seven-set with one exception has weight at least seven.

## Six-sets of weight at least four

Suppose all ordinary six-sets have weight at least four. Then every ordinary seven-set has weight at least ten by summing the weights on its seven single deletions. Each collision belongs to ten of the 36 seven-sets. Thus $`10W(O)\ge360`$.

A matching can send at most seven edges from $`O`$ into $`E`$, so every colour occurs between one and four times on $`O`$. Write $`a,b,h`$ for the numbers occurring twice, three and four times respectively. The 36 edges and 15 colours give
```math
 a+2b+3h=21,\qquad W(O)=a+3b+6h=42-a-b.
```
Thus $`a+b\le6`$. Call the $`a+b+h`$ colours repeated and the $`h`$ colours of frequency four frequent. For each ordinary vertex $`i`$, let $`A_i`$ be the set of repeated colours meeting it within $`O`$. Let $`t_c`$ be the frequency of colour $`c`$ within $`O`$. Put
```math
 L_i=\sum_{c\in A_i}(t_c-1),\qquad I_{ij}=|A_i\cap A_j|.
```
The number of collisions lost by deleting $`i`$ is $`L_i`$. Thus $`W(O)-L_i\ge20`$, by averaging on eight points. For an edge $`ij`$ of repeated colour $`c`$ put $`b_{ij}=t_c-2`$ and $`g_{ij:k}=b_{ij}-\mathbf1_{c\in A_k}`$. For a singly used colour both quantities are zero.

Each common repeated colour contributes one collision containing $`i,j`$, except the colour of the edge $`ij`$, which contributes $`t_c-1`$. Thus
```math
 W(O-i-j)=W(O)-L_i-L_j+I_{ij}+b_{ij}.
```
A collision containing $`i,j,k`$ has exactly one edge within that triple. The second edge must match the remaining vertex in the same colour. The corresponding formula is
```math
 W(O-i-j-k)=W(O)-L_i-L_j-L_k
   +I_{ij}+I_{jk}+I_{ki}+g_{ij:k}+g_{jk:i}+g_{ki:j}.
```
We impose the lower bounds ten and four respectively.

### Enumerating supports

Each colour of frequency four omits a unique vertex of $`O`$. Put $`m_i`$ equal to the number of such omissions at $`i`$. Generate every nondecreasing sequence of nine nonnegative integers with sum $`h`$. Label these colours by the order of their omitted vertices. For the remaining $`a+b`$ repeated colours enumerate the binary incidence matrix on the nine vertices, with column sums four and six respectively. Order the rows decreasingly by binary value within equal values of $`m_i`$ and the columns lexicographically decreasingly within each frequency. Such an ordering exists by maximizing the matrix read row by row, most significant bit first in each row, over the permitted row and column permutations. In the enumeration two adjacent columns of the same frequency must be ordered at the next row if still tied.

As each row is added, require $`|A_i|\le8`$ and $`W(O)-L_i\ge20`$. For each available pair, the lower bound ten requires
```math
 b_{ij}\ge d_{ij}=\max(0,10-W(O)+L_i+L_j-I_{ij}).
```
Discard a pair with $`d_{ij}>2`$, or one with $`d_{ij}\ge1`$ having no common colour of frequency at least $`2+d_{ij}`$. At each vertex the number of incident pairs with $`d_{ij}\ge s`$ cannot exceed the number of available incident colours of frequency at least $`2+s`$, for $`s=1,2`$. For each available triple test the lower bound four using the upper bounds $`g_{ij:k}\le 1+\mathbf1_{m_k>0}`$. Indeed a contribution two is possible only for a colour of frequency four missing $`k`$.

### Assigning edges

For each pair try its common repeated colours and a symbol for a fresh colour, keeping options meeting the lower bound on $`b_{ij}`$. Require every repeated colour in $`A_i`$ once at $`i`$, and $`8-|A_i|`$ fresh colours there. Propagate singleton assignments, force a colour for which only one edge remains at a vertex, and discard options violating any of the triple lower bounds even with the largest currently available contributions on the two other edges. In the implementation each contribution is increased by one to lie between zero and three, increasing the required sum by three. Repeat until stable and branch on an edge with fewest remaining options among those still unresolved.

### One exception missing every frequent colour

Record each completed colouring by reading the edges $`ij`$ with $`i>j`$, in increasing $`i`$ then $`j`$, renaming colours by first occurrence. After testing one colouring, the program can skip any equal record obtained by a vertex permutation. It stores such records for permutations preserving $`m_i,L_i,I_{ij}`$.

The [checker](highten.cpp) gives the following counts. It includes the redundant $`h=7`$ row as a check. A pattern is a sequence of omissions and a support is a completed incidence matrix after the preliminary bounds. Nodes count calls to the edge assignment procedure. Assignments count its complete solutions before the record comparison, and tested counts those remaining afterwards.

| $`a,b,h`$ | Patterns | Supports | Nodes | Assignments | Tested | Stars |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0,0,7 | 15 | 0 | 0 | 0 | 0 | 0 |
| 0,3,5 | 7 | 24 | 353,586 | 0 | 0 | 0 |
| 0,6,3 | 3 | 0 | 0 | 0 | 0 | 0 |
| 1,1,6 | 11 | 3 | 2,209,624 | 175,392 | 717 | 0 |
| 1,4,4 | 5 | 18 | 218 | 0 | 0 | 0 |
| 2,2,5 | 7 | 77 | 46,330 | 0 | 0 | 0 |
| 3,0,6 | 11 | 41 | 1,271,511 | 55,296 | 300 | 0 |
| 3,3,4 | 5 | 0 | 0 | 0 | 0 | 0 |
| 4,1,5 | 7 | 0 | 0 | 0 | 0 | 0 |
| 6,0,5 | 7 | 1 | 46,785 | 24,192 | 13 | 0 |

One can also see $`h\le6`$ directly. If $`h=7`$, all remaining colours occur once. Seven omissions leave two ordinary vertices incident with every frequency-four colour. Deleting both vertices leaves two edges per such colour, except possibly three for the colour of their common edge. The resulting seven-set has weight at most nine, a contradiction.

Each colour of frequency four sends just one edge from $`O`$ to $`E`$. Hence some $`e\in E`$ receives none of those colours. Every colour of frequency one sends seven edges to $`E`$, so all of them occur on the spokes from $`e`$ to $`O`$.

For this centre choose every possible nine-colour spoke set $`M`$ with these restrictions. Assign its colours bijectively to the nine ordinary positions, avoiding colours already incident there. For $`C=O-\{i,j,k\}`$ require $`W(C+e)\ge7`$. Writing $`c_i`$ for the spoke colour at $`i`$, this is precisely
```math
 t_{c_i}(C)+t_{c_j}(C)+t_{c_k}(C)
 \le W(C)+\sum_{c\in M}t_c(C)-7.
```
Indeed those three spokes are omitted when passing to $`C`$. The last column counts the full assignments meeting these inequalities. There are none, ruling out the assumption that every ordinary six-set has weight at least four.

## Covering the unused spoke colours

Let $`C`$ be an ordinary six-set of weight three, called tight. The ten exterior vertices have total increment $`60-4\cdot3=48`$. If every ordinary seven-set had weight at least ten, the three ordinary exterior vertices would each contribute at least seven and the seven exceptional ones at least four, giving $`49`$. Thus the minimum ordinary seven-set weight $`w`$ is eight or nine.

Choose an ordinary seven-set $`B`$ attaining $`w`$. Such a set contains a tight six-set since its deletion weights sum to $`3w<28`$. For $`w=9`$ choose $`B`$ with the largest possible number of tight six-sets among the sets of weight nine.

The [checker](spokes.cpp) starts with the [six-set generator](nine.md#bases-and-tests). Take a tight six-set and append one vertex of increment $`w-3`$. Require all six-subsets to have weight at least three and all seven ordinary vertices to pass the tests for absence of a local win. Identify isomorphic colourings as in that generator. There are 6,240 presentations and 20 representatives of the tight six-sets.

We use the following lower bounds as in [the weight-eight case](seven.md#eight-collisions-on-seven-ordinary-vertices) and [the weight-nine case](nine.md#bases-and-tests).

| Size | No exceptions | One exception | Two exceptions |
| --- | ---: | ---: | ---: |
| Seven | $`w`$ | 7 | 6 |
| Eight | $`2w`$ | 15 | 13 |
| Nine | $`30`$ if $`w=8`$, $`33`$ if $`w=9`$ | 28 | 25 |

To get each new row, sum the lower bounds on single deletions and divide by the number of times a collision survives. Thus when $`w=9`$ the ordinary nine-set has weight at least $`\lceil 9\cdot18/5\rceil=33`$. When $`w=8`$, an ordinary nine-set of weight at most 29 has total seven-set excess over eight at most $`10\cdot29-36\cdot8=2`$. Within each eight-subset this excess is a multiple of four and therefore zero. All nine single deletions would have weight sixteen, impossible since $`9\cdot16`$ is not divisible by five.

For each $`x\notin B`$, call its edges to $`B`$ a star and write $`r=R_B(x)`$. By the eight-set bounds we have $`r\ge w`$ for an ordinary centre and $`r\ge15-w`$ for an exceptional one. Call a centre attaining its bound a pivot. The next value for its role is one above that bound. There are two ordinary and seven exceptional centres. The sum of all nine increments is $`105-4w`$. Subtracting this from the sum of the nine next values gives
```math
 2(w+1)+7(16-w)-(105-4w)=9-w.
```
Each pivot contributes one to this difference. Thus for $`k`$ pivots we have $`k\ge9-w`$, and at most $`k-(9-w)`$ nonpivots exceed their next value.

Generate stars at the pivot and next values using the [single-star and pair tests](seven.md#eight-collisions-on-seven-ordinary-vertices) with the bounds in this table. Require the seven-set bounds on all one- and two-position replacements, with no local win detected at any ordinary vertex. A tripled colour disables the local split tests on that seven-set. If the spoke to $`i`$ has colour $`c_i`$ and $`Q_i`$ is the set of colours incident with $`i`$ in $`B`$, the weight of the single replacement at $`i`$ is
```math
W(B-i)+r-t_{c_i}(B)-|M\cap Q_i|,
```
where $`M`$ is the set of colours on the seven spokes. The two subtractions count collisions lost through the removed spoke and the removed base edges respectively. Properness prevents overlap. For an ordinary pivot the eight-set has weight $`2w`$. Its eight seven-subsets have total weight $`4\cdot2w`$ and each has weight at least $`w`$, so require equality on every single replacement. Each six-subset after a single replacement must have weight at least three if ordinary and at least two otherwise.

Two stars must disagree at each position. Retain each joining colour absent from both stars that gives the nine-set bound and satisfies the tests on all 21 two-position replacements. A pair is compatible if at least one colour remains. The nine-set weight for spoke colour sets $`M,M'`$ and join $`c`$ is $`w+r+r'+|M\cap M'|+t_c(B)`$. Different pairs may choose their joining colours independently.

When $`w=9`$ two additional constraints apply.

1. Any ordinary single replacement of weight nine has at most as many tight six-sets as $`B`$.
2. For each tight $`C=B-i`$, every star contributes a nonnegative excess of $`W(C+x)`$ over nine for an ordinary centre and seven for an exceptional one. Including $`i`$ itself, which contributes zero excess, the total excess is $`48-3\cdot6-7\cdot4=2`$. Thus any partial selection has excess at most two for each such $`C`$. The program uses three bits per position. Adding two excesses of at most two, then one, fits in three bits, with the high bit set exactly when the combined excess exceeds two.

Enumerate all cliques of at least $`9-w`$ pivots in increasing index order, respecting the role counts and excess bounds. This includes the empty clique when $`w=9`$. For each choice of $`k`$ pivots set $`s=k-(9-w)+1`$. Require $`9-k-(s-1)`$ additional compatible stars at their next values, accepting a nonpositive requirement automatically.

**Spoke rule.** At a fixed position $`i`$ of $`B`$, each of the nine colours absent at $`i`$ within $`B`$ must occur on exactly one exterior spoke there. Among any $`s`$ still unfilled colours at $`i`$, at least one must occur on a star at its next value, since at most $`s-1`$ centres have larger values. Branch on all such stars, checking the role counts, excesses and compatibility with every previous selection. Recompute the unfilled colours after each addition. As long as more stars are required, at least $`s`$ colours remain unfilled. A true extension has a branch at every step.

The spoke rule also works with restricted choices. To require an exceptional star, add the remaining ordinary allowance to $`s`$, since at most that many available stars could be ordinary. The symmetric adjustment works for requiring an ordinary star. To require zero excess at a particular tight six-set in the weight-nine case, add its remaining excess allowance to $`s`$. The adjustments for a role and for one tight six-set can be combined. Skip any rule asking for more colours than remain unfilled. Each rule is valid by the same counting argument. The program minimizes the candidate count before the compatibility tests. At each position and for each rule, the eligible lists for different colours are disjoint, so one can take the required number of shortest lists.

**Matching capacity.** For $`j`$ selected centres, any perfect matching must have at least $`j-1`$ edges inside the $`7+j`$ vertices, since at most $`9-j`$ of them can match outside. Count its known edges on the base and spokes. For the remaining edges use the join lists from the pair tests. Bound their number above both by the number of lists containing that colour and by half the number of centres incident with such lists. If either bound makes the required total impossible, discard the selection. This is the [same necessary test](seven.md#one-exception-and-six-collisions) used with one exception.

The counts below sum over the seven-set representatives. Pivots count single stars in either role. The next columns count stars at the next values for each role, generated once per representative where they are needed.

| $`w`$ | Presentations | Representatives | Pivots | Next ordinary | Next exceptional | Survivors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 118,197 | 9,791 | 1,793,357 | 19,814,350 | 83,805,531 | 0 |
| 9 | 383,062 | 55,652 | 5,135,382 | 238,305,817 | 193,134,745 | 0 |

The actual pivots and enough stars at the next values would survive all these tests. Both possible minimum weights are excluded, so every nine vertices contain a winning deletion. At most eight vertices can fail, giving at least eight winning deletions.

## Replay and scope

Run from the directory containing the checkers with assertions enabled. The default build of `one6.cpp` still gives the earlier ten-vertex test.

```sh
set -e
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native -DORDINARY=9 one6.cpp -o "$work/one6"
c++ -std=c++20 -O3 -march=native highten.cpp -o "$work/high"
"$work/one6"
"$work/high"
for w in 8 9
do
    c++ -std=c++20 -O3 -march=native -DWEIGHT="$w" spokes.cpp -o "$work/spokes"
    "$work/spokes"
done
```

The last checker also accepts two indices `lo` and `hi` to run the half-open range `[lo,hi)` of the lexicographically sorted seven-set representatives, starting at zero. Each invocation generates all bases. Only the pivot, next-value and survivor totals are summed between disjoint intervals. For example, index 8,963 at weight nine admits a selection before the matching-capacity test. To check its exclusion use `"$work/spokes" 8963 8964` after the loop.

The two star searches compare the [packed costs](rootcount.md#checking-the-seven-set-calculations) against direct split enumeration on deterministic samples. The searches, including enumeration, symmetry reduction and split evaluation, are finite C++ computations.

### Conditional Lean reduction

[WildEight.lean](WildEight.lean) proves `winner_of_nine` and `eight_winning_deletions` for the [cut definition of a win](WildSix.lean). For each deletion it requires ten distinct edges on the remaining fifteen points such that, for every colour, every nontrivial cut is crossed by an edge of that colour or a wild edge.

The two prior inputs are [`RichThree`](WildSevenOne.lean), supplying three winners in any six-set using at least fourteen colours, and [`SevenTests`](WildSix.lean), supplying the previous seven-set results on [ordinary doubles](ordinary.md), [a tripled colour](triple.md) and [uniform deletion weights](uniform.md). This proof is independent of the three ten-vertex exclusions [`TenTests`](WildSevenTests.lean). Three new inputs isolate the finite computations here.

* [WildEightOne](WildEightOne.lean) proves the initial weight bounds, the star quota, the residual average and the two-stage reduction. `NineOneCheck` excludes bases with one exception and weight six, with the stronger ordinary lower bound available only in the second stage. See [one6.cpp](one6.cpp) with `ORDINARY=9`.
* [WildEightHeavy](WildEightHeavy.lean) proves the frequency bounds, existence of an exceptional centre avoiding all frequent colours and its required singleton colours. It also proves the one-, two- and three-vertex loss identities and the identity for omitting three spokes. A colour of frequency $`t_c`$ here has $`2t_c`$ endpoints in Lean. `NineHeavyTest` excludes the resulting assignments for ordinary six-set weights at least four. See [highten.cpp](highten.cpp).
* [WildEightLight](WildEightLight.lean) proves the choice of a minimum-weight base, the tie-break and the bound on the excess of each partial selection. [WildEightPivots](WildEightPivots.lean) proves the pivot count and spoke rule, including combined role and excess restrictions. [WildEightCapacity](WildEightCapacity.lean) proves both matching bounds whenever each list of joins contains the actual joining colour. [`NineSpokeTest`](WildEight.lean) excludes the resulting configurations at weights eight and nine. See [spokes.cpp](spokes.cpp).

The Lean conclusions are **conditional** on these five inputs. The written reductions to the searches, their implementation, enumeration up to symmetry, packed split calculations and output counts are outside Lean.

From the repository root run

```sh
cd lean
lake env bash ../research/wild-number-complete-graphs/verify_seven.sh --eight
```

The [verifier](verify_seven.sh) compiles and replays 29 modules with Lean 4.35.0. It checks six theorem statements and audits the axioms of 62 public theorems, including 22 in the six new modules. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Omitting `--eight` runs the earlier seven-deletion verification alone.
