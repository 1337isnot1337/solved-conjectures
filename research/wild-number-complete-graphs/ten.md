# Ten winning deletions in every one-factorization of order 16

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In every one-factorization of $`K_{16}`$, **at least ten distinct vertices** are winning deletions. Deleting any one of these vertices leaves a colouring of $`K_{15}`$ in which ten wild edges suffice to connect every colour class. The ten edges may depend on the vertex.

Equivalently, every seven proposed vertices contain a winning deletion. If there were at most nine winners we could choose seven vertices avoiding them. This strengthens the [nine-deletion theorem](nine-deletions.md) without assuming any symmetry or team split. The [order-15 case](README.md) of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) concerns **every prescribed deletion**. That question remains open.

The proof uses [one](ten7.md) and [two](two7.md) exceptional vertices to bound the weights of five-sets and their extensions. The [exterior-star search](ten-stars.md) then forces every colour appearing on the seven proposed vertices to occur three times. We rule out this last case by proving that four rows of the colouring give a seven-set of weight six.

## The weight bounds

Assume all seven vertices of $`O`$ lose. Call them ordinary and the other nine vertices $`E`$ exceptional. The weight $`W(S)`$ counts unordered pairs of edges of one colour inside $`S`$, called collisions. Such a pair uses four distinct vertices. Put $`D=W(O)`$.

* Any six-set with at most two exceptions has weight at least two. Otherwise it uses fourteen or fifteen colours. The [fourteen-colour result](rootcount.md) gives three winners and [Boruszewski's rainbow-six theorem](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) gives four.
* Any seven-set has weight at least six, since it has 21 edges and at most fifteen colours. With at most two exceptions, [three winners at weight six](two6.md) raise the bound to seven. Also $`D\ge8`$ by the [seven-set result](six.md#locating-a-winner-within-the-seven-set).
* The [one-exception search](ten7.md) raises the weight bound to eight on every seven-set with exactly one exception.

For $`|S|=k`$ the [extension sum](seven.md) counts old collisions and new ones using a spoke into $`S`$,
```math
\sum_{x\notin S} W(S+x)=(12-k)W(S)+\frac{k(k-1)(k-2)}2.
```
In particular, for an ordinary six-set $`Y`$ the ten extensions have total weight $`60+6W(Y)\ge D+9\cdot8`$. Thus $`W(Y)\ge4`$.

## Two extensions of a five-set

Fix an ordinary five-set $`X`$. Write $`a=W(X)`$ and $`q_x=W(X+x)`$ for $`x\notin X`$. The eleven such weights sum to $`30+7a`$. The two ordinary weights are at least four and the nine exceptional ones are at least two.

Suppose $`a\le1`$ and an exceptional $`e`$ has $`q_e=2`$. Then the ten extensions of $`X+e`$ have total weight $`60+6\cdot2=72`$. This is exactly the sum of the lower bounds, eight on each of two ordinary extensions and seven on each of eight exceptional extensions. Thus $`W(X+e+f)=7`$ for every other exception $`f`$.

Choose $`f`$ minimizing $`q_f`$ over those eight exceptional choices. Then
```math
8q_f\le30+7a-2\cdot4-2=20+7a.
```
The only possibilities for $`(a,q_e,q_f)`$ are $`(0,2,2),(1,2,2),(1,2,3)`$. The [two-exception search](two7.md) rules out these three cases.

Hence $`q_e\ge3`$ whenever $`a\le1`$. In particular $`a=0`$ is impossible since $`2\cdot4+9\cdot3>30`$. Every ordinary five-set has weight at least one, and when its weight is one every exceptional extension has weight at least three.

## Seven tripled colours

Summing the six-set bounds gives $`3D\ge28`$. If all ordinary five-sets have weight at least two then $`3D\ge42`$ by summing over their 21 choices. Both sums count each collision three times.

The [exterior-star search](ten-stars.md) rules out $`D<21`$ in two ranges. When some ordinary five-set has weight one, search from $`D=10`$ using the exceptional extension bound just proved. Otherwise start at $`D=14`$. Both ranges use two consecutive thresholds on the increments $`W(O+e)-D`$.

Since a colour on $`t\le3`$ ordinary edges contributes $`\binom t2\le t`$ collisions, equality $`D=21`$ is forced. Hence every colour on $`O`$ is tripled. The rest of the argument uses no external search.

Call the seven colours on $`O`$ internal and the other eight missing. Every internal colour omits one ordinary vertex. These omissions are distinct because six internal colours occur at each ordinary vertex. Deleting one ordinary vertex leaves one triple and six doubles, giving weight nine. Each ordinary five-set has weight three, since all seven internal colours remain and the ten edges use each once or twice.

For each $`e\in E`$ its row lists the seven spoke colours from $`e`$ to $`O`$. Mark an entry if its colour is internal. Each internal colour crosses from $`O`$ to $`E`$ exactly once, so there are seven marks altogether. Choose an empty row $`e`$ having no marks. The one missing colour absent from this row joins $`e`$ to some $`f\in E`$. Write $`m`$ for the number of marks at $`f`$.

**Claim.** We have $`m\ge3`$. All $`7-m`$ unmarked entries of $`f`$ use colours also present on row $`e`$. Summing over the ordinary five-sets gives
```math
\sum_X W(X+e+f)
=3\cdot21+6\cdot3m+10(7-m)=133+8m.
```
The three terms count internal collisions, collisions of a marked spoke with an internal edge, and collisions between the rows. The joining colour is missing. The sum is at least $`21\cdot7=147`$, so $`m\ge2`$.

If $`m=2`$, set $`\delta_{ij}=W(O-\{i,j\}+e+f)-7`$ for each ordinary pair. These nonnegative integers sum to two. At either marked position $`i`$ of $`f`$ we have
```math
W(O-i+e)=9,\qquad W(O-i+f)=11.
```
The remaining mark gives two extra collisions because the deletion removes one of its three internal edges.
Summing the eight deletion weights of $`O-i+e+f`$ counts each collision four times, whence
```math
\sum_{j\in O-i}\delta_{ij}=4W(O-i+e+f)-9-11-6\cdot7
\equiv2\pmod4.
```
Thus both units of excess must meet each marked position. Removing the two marks together must leave weight nine. But then only the three internal collisions and at most five collisions between rows remain. This proves the claim.

There is an empty row because there are seven marks in nine rows. Its partner has at least three marks, leaving at most four marks on other rows. Thus **at least four rows are empty**. The argument applies to every empty row, so two empty rows cannot be joined by a missing colour.

## Four rows on eight columns

Adjoin a dummy column $`\ast`$ to $`O`$ to form $`A'`$. Complete each internal matching by joining its omitted vertex to the dummy. These seven perfect matchings are pairwise disjoint. Take four empty rows and extend each to a bijection $`p_e`$ from $`A'`$ to the missing colours by placing its unused colour at the dummy. The entries in each column are distinct. This follows at ordinary columns by properness. In each missing colour the seven ordinary vertices have distinct exceptional partners, leaving just two exceptional vertices paired to one another. If two dummy entries agreed, the corresponding rows would therefore be joined by a missing colour.

For a pair of such rows let $`P=p_e^{-1}p_f`$ and let $`M`$ be the completed matching of the colour of $`ef`$. Draw the edges $`xP(x)`$ and $`xM(x)`$ on $`A'`$. An independent triple containing the dummy suffices. Keep the other five columns $`X`$ and add $`e,f`$. Every missing colour appears on at least one row over $`X`$, because $`P`$ sends the three removed positions into $`X`$. The joining colour occurs just once within $`X`$, since $`M`$ also sends these three positions into $`X`$.
Thus all fifteen colours occur once or twice on $`X+e+f`$, giving weight six, contrary to the two-exception bound.

Suppose no pair of the four rows supplies such a triple. By the [graph argument for regular splits](regular.md#finding-the-seven-points), each relative permutation $`P`$ consists of two four-cycles and $`P^2=M`$. For any three rows the three squares are disjoint because the three joining colours are distinct. The following argument shows why four rows already suffice.

### Normal form for three rows

Write $`P=p_e^{-1}p_f`$, $`Q=p_e^{-1}p_g`$ and $`R=P^{-1}Q`$. The [block count](regular.md#counting-images-in-one-block) shows that within each four-cycle of $`P`$ at least two points have their $`Q`$-images in the same cycle. Each such point moves either to its opposite or to its predecessor, since $`Q`$ and $`R`$ have no fixed points.

There is at most one move of each kind per cycle. If two sources move to their opposites, opposite sources give a two-cycle of $`Q`$ and consecutive sources make $`R^2`$ agree with $`P^2`$ at one source. For two predecessor moves, opposite sources give a two-cycle of $`R`$ and consecutive sources make $`Q^2`$ agree with $`P^2`$.

Up to relabelling we obtain
```math
P=(a\,b\,c\,d)(e\,f\,g\,h),\qquad Q=(a\,c\,e\,b)(d\,f\,h\,g).
```
Here the letters are column labels. To see this, label the first cycle so that $`Qa=c`$. The predecessor move is $`Qb=a`$ or $`Qc=b`$ by injectivity. In the first case put $`e=Qc`$ in the other cycle and label that cycle in $`P`$ order.
Now $`Qe=b`$, and $`R`$ sends $`a\mapsto b\mapsto d`$ and $`e\mapsto a`$, so $`Rd=e`$ and $`Qd=f`$. The remaining $`Q`$-cycle must be $`(d\,f\,h\,g)`$, since $`Qf=g`$ would fix $`f`$ under $`R`$. In the second case use the first case on $`P^{-1},Q^{-1}`$ with $`c`$ as the first label. Their relative permutation $`P Q^{-1}`$ is conjugate to $`R^{-1}`$ and hence still has two four-cycles. Inverting the resulting normal form and reversing the eight labels gives the displayed form again.

### The fourth row

Write $`T`$ for its permutation relative to the first row. The same normal form holds for $`P,T`$ with a possibly different labelling. Choose the first column $`x`$ of one $`P`$-cycle and the first column $`y`$ of the other, giving $`8\cdot4=32`$ choices. The other labels follow in $`P`$ order.

Put $`U=Q^{-1}T`$. Every choice forces $`U^2`$ either to have a fixed point or to agree somewhere with $`Q^2`$ or $`T^2`$. The table gives a witness for each choice. A single letter $`z`$ means $`U^2z=z`$. An entry $`Qz`$ or $`Tz`$ means $`U^2z=Q^2z`$ or $`U^2z=T^2z`$ respectively. Each entry can be checked by using the displayed cycles twice.

| $`x\backslash y`$ | a | b | c | d | e | f | g | h |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| a | – | – | – | – | a | a | a | a |
| b | – | – | – | – | b | d | d | Qa |
| c | – | – | – | – | e | a | e | b |
| d | – | – | – | – | a | Td | c | c |
| e | a | Qa | b | a | – | – | – | – |
| f | c | f | b | a | – | – | – | – |
| g | h | d | b | a | – | – | – | – |
| h | Qf | a | b | a | – | – | – | – |

All possibilities violate the conditions on the three rows giving $`Q,T,U`$. Thus a suitable independent triple exists. The resulting contradiction proves that the seven prescribed vertices contain a winner. At most six vertices can therefore lose.

## Prior work

Krystian Boruszewski’s [order-16 theorem](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/exact.md) already gives one winning deletion by the [component argument](four.md). His [order-seven symmetry](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/seven-deletions) and [Klein four-group](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/order-four/README.md#klein-four-group-actions) results give every deletion under their respective hypotheses. The separate [two-team theorem](four-mixed.md) gives every deletion for a balanced split with at most four mixed colours.

We use the [closed-pair method](README.md#the-test) and [local split tests](rootcount.md#which-seven-sets-supply-a-winning-root). These draw on Boruszewski’s [endgame criteria](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md) and refinements at scores [40](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity40.md), [41](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity41.md) and [42](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity42.md), together with [regrouping at 43](regroup43.md) and the [criterion for four unbalanced doubles](regroup46.md). We use the earlier results as cited. Clear1nsight used OpenAI Codex to develop the new arguments, implement the searches and check the written and Lean reductions.

## Verification and scope

[WildTen.lean](WildTen.lean) proves `winner_of_seven_prescribed` and `ten_winning_deletions` in namespace `WildFour.Factorization` for the [cut definition of a winning deletion](WildSix.lean). For each deletion there are ten distinct pairs on the remaining points such that, for every colour, every nontrivial cut is crossed by a matching edge of that colour or by one of the ten pairs. The Lean theorems are **conditional on seven explicit inputs**.

| Input | Source |
| --- | --- |
| `RichThree` | [Three winners on a fourteen-colour six-set](rootcount.md), together with the rainbow case below |
| `RainbowFour` | [Boruszewski's four winners on a rainbow six](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) |
| `SevenTests` | [Seven-set exclusions](six.md#locating-a-winner-within-the-seven-set) for [ordinary doubles](ordinary.md), [a tripled colour](triple.md) and [uniform deletion weights](uniform.md) |
| `SixCandidateTest 5` | [Three winners at weight six](two6.md) using [two6.cpp](two6.cpp) |
| `TenOneSevenTest` | [One-exception exclusion](ten7.md) using [one7.cpp](one7.cpp) with `-DORDINARY_COUNT=7` |
| `TenTwoSevenTest` | [Two-exception stages 0, 3 and 4](two7.md) using [two7.cpp](two7.cpp) |
| `TenHighTest` | [Low and high cases below weight 21](ten-stars.md) using [ten-stars.cpp](ten-stars.cpp) |

The four earlier inputs and three new exclusions above are external to the Lean proof. The new finite computations exclude every candidate across 63,056 [one-exception representatives](ten7.md#replay), 39,085 [two-exception representatives](two7.md#replay-and-scope) and 91,288 [ordinary bases](ten-stars.md#replay). The winning criteria, enumeration up to symmetry, C++ implementations and output counts are outside Lean.

[WildTenOneSeven](WildTenOneSeven.lean) and the shared [WildNineOneSeven](WildNineOneSeven.lean) prove the single-exception reduction. [WildTenTwoSeven](WildTenTwoSeven.lean) proves the five-set and extension bounds. [WildTenHigh](WildTenHigh.lean) gives the deficit inequalities at both thresholds. The Lean predicate `TenFull` in [WildTenDefs](WildTenDefs.lean) expresses absence or three edges as zero or six endpoints. The arguments in [WildTenMarked](WildTenMarked.lean) and [WildTenEmpty](WildTenEmpty.lean) force four empty rows. [WildTenForm](WildTenForm.lean) and [WildTenFour](WildTenFour.lean) prove the permutation argument directly in Lean. [WildTenRows](WildTenRows.lean) and [WildTenDummy](WildTenDummy.lean) translate it to the seven-set of weight six.

From the repository root run

```sh
cd lean
lake env bash ../research/wild-number-complete-graphs/verify_seven.sh --ten
```

The [verifier](verify_seven.sh) compiles and replays 59 modules with Lean 4.35.0. It checks 16 statements and audits the axioms of 118 public theorems, including all 39 in the two revised and thirteen new modules. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The earlier modes remain available as `--nine`, `--eight` and the default for seven.
