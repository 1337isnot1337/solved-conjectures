# Two winning pairs of exchanges on eleven rows

This is a restricted case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), tracked as #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056). We consider a one-factorization on 34 vertices, with singleton $`\infty`$. At order 33 add this vertex in the colours that miss each ordinary vertex. Keep it fixed throughout. See the [triple criterion](order-39/README.md#reduction-to-triples) and its [Lean transfer at these orders](WildExchangeLift.lean).

**Theorem.** Suppose each matching of the factorization lies in the union of two matchings of the cyclic factorization, in one common labelling. The two old colours may depend on the new one. Then the wild number is **22**, both on the full graph and after deleting $`\infty`$. There are at least **132** winning partitions into eleven triples and the singleton. In addition, from one common **failing** centre there are two distinct winning partitions each obtained by two exchanges. The first exchange is the same for both paths. Each pair uses four different points and two different unordered pairs of triples.

We select the centre after seeing the colouring. It may have several failures. An exchange swaps two points in different triples. This uses the [same convention](two-exchange.md) as the [earlier two-exchange result](https://github.com/1337isnot1337/solved-conjectures/pull/3943). Switching the colours along alternating cycles is a separate operation that changes the input colouring. For background see [Kaski, de Souza Medeiros, Östergård and Wanless on factor-switching](https://doi.org/10.37236/3606).

## Two kinds of matching

Identify the ordinary points with residues $`x`$ modulo 33. Their coordinates are the row $`i=x\bmod11`$ and layer $`j=x\bmod3`$. All operations on a coordinate use the corresponding modulus.

* A **row matching** has a home $`h`$. Between each pair of distinct rows $`i,2h-i`$ use any bijection. Match the three points at home and the singleton among themselves.
* For distinct $`a,b`$ and layer $`z`$, a **split matching** $`S(a,b,z)`$ pairs $`\infty`$ with $`(a,z)`$. On the rest of layer $`z`$ reflect rows about $`a`$. On the other two layers send $`(i,j)`$ to $`(2b-i,2z-j)`$.

**The same conclusions hold for any mixture of these two kinds.** For convenience write $`S(a,a,z)`$ for the cyclic matching with centre $`(a,z)`$. It is a row matching. The hypothesis permits the two kinds to occur in the same factorization. Row matchings alone are covered by the [eleven-team result](triple-teams.md). Split matchings alone respect the three layers and are covered by [Boruszewski's three-team result](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams/). The [example below](#a-mixture-outside-the-earlier-team-criteria) satisfies neither of these two earlier team criteria.

To see the implication from the first hypothesis, fix two cyclic matchings. A perfect matching in their union must take one of the two choices throughout each alternating cycle. If the centres are in the same row, all choices give row matchings. Otherwise mark the ordinary points where the first choice was made. These marks are invariant under the two reflections, now fixing each centre instead of joining it to the singleton.

The composition translates both coordinates by twice the difference of the centres. Three such translations act within a layer by a nonzero shift in the row. Thus the marks are constant in each layer. Reflections about different layers force all three values equal. In the remaining case the two centres share a layer. Their common layer uses the same choice as the singleton and the other two layers agree with one another. This gives a cyclic or split matching.

## One circle

Use [Boruszewski's circle construction](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/five-teams.md) and the [two-bit test for reflections](triple-teams.md#reduction-and-circles). For the rows in order from zero to ten use the following list of **images** under the next-row permutation $`\pi`$.

```text
1 2 7 5 8 9 0 4 10 6 3
```

Two points stay in each row. Send the remaining point to the next row. If $`s_i`$ indicates membership of triple $`i`$ in a closed union, the occupancy at original row $`i`$ is $`2s_i+s_{\pi(i)}`$. For a row matching, occupancies agree on each reflected pair. This implies equality separately for both bits. For every home $`h`$, the reflection $`f`$ about $`h`$ and $`\pi f\pi^{-1}`$ together connect the eleven rows. This is a finite check on the displayed list. Hence all triples have the same membership and the singleton follows by its mate. Every marking therefore works for all row matchings.

For the reference marking choose the layers $`0,1,2,2,2,0,2,0,0,1,1`$. Testing the 363 matchings $`S(a,b,z)`$ gives precisely six failures.

```text
(0,6,0)  (9,0,0)  (1,7,0)  (6,1,2)  (7,5,2)  (10,0,2)
```

Act on points by $`(i,j)\mapsto (ui+v,j+w)`$ with $`u\ne0`$, fixing the singleton. There are 330 choices. They preserve the form of row matchings and act transitively with trivial stabilizers on the 330 genuine split parameters. Indeed two distinct rows determine the affine map, and one layer determines the translation. For each split colour at most six choices lose. At least $`330-33\cdot6=132`$ choices win. The partitions are distinct even without block labels. The resident pair in each triple recovers its row, so the marking and the circle can be read back. The check compares all 330 sets of triples directly.

Two edges of a tree in each triple now give the upper bound. The [component lower bound](order-39/README.md#reduction-to-triples) gives equality. Restricting back to order 33 works because the singleton is a leaf in every colour test.

## Two exchanges from a failing centre

Read the letters of $`H_0`$ in order of residues 0 through 32, followed by the singleton. Equal letters make a block. Ordinary blocks are numbered from zero in alphabetical order.

```text
bchdifghijdabcfefaeijkabcdejghkgkl
```

Apply each indicated exchange separately to $`H_0`$. The last column counts failures among the 330 genuine split matchings.

| Outcome | Exchange | Failures |
| --- | --- | ---: |
| $`H_0`$ | none | 8 |
| $`H_1`$ | 4 and 26 | 6 |
| $`H_2`$ | 8 and 30 | 7 |
| $`H_3`$ | 10 and 32 | 9 |
| $`H_4`$ | 13 and 19 | 3 |

The first four are circular, with $`H_1`$ the reference marking. Relabel all the instructions together as above. If some colour is a row matching, at most $`32\cdot30`$ of the $`4\cdot330`$ combinations of an outcome and a relabelling lose. This leaves at least 360 wins. If all colours are split, include $`H_4`$. It fails only for $`(9,6,0),(9,6,2),(3,9,1)`$ among the genuine split parameters. At least $`5\cdot330-33\cdot33=561`$ combinations win. In either case, some **one** relabelling gives two winning outcomes.

For any two distinct winners we can find a middle partition $`P`$ one exchange from each. If neither is $`H_0`$, use $`H_0`$. Otherwise suppose the other winner exchanges $`x,y`$ in $`H_0`$. Take another point $`y'`$ in the triple of $`y`$ and exchange $`x,y'`$ in $`H_0`$ to obtain $`P`$. The reverse exchange returns to $`H_0`$. Exchanging $`y',y`$ in $`P`$ gives the other winner.

The six triples with labels $`0,1,5,6,7,9`$ are untouched. Each contains two residents of a row and a third point. The six resident pairs have **distinct colours**. A row matching has an internal edge only in its home row. A split matching has an internal edge only in the row given by its second parameter. Relabelling preserves this property.

For each resident pair, take the mate of the singleton in its colour. It lies outside that triple, since otherwise the unchanged triple together with the singleton would be closed in a winning outcome. The six mates are different. At most four of them are involved in the two moves from $`P`$ to the winners. Choose any remaining mate. Exchange it with the third point of its corresponding triple in $`P`$. This produces a **failure** by isolating the new triple together with the singleton in that colour.

Start at this failing layout, undo the last exchange, and take either of the two moves to a winner. The chosen mate avoids both moves. Both also avoid the triple containing its resident pair, so each path uses four distinct points and two distinct unordered pairs of triples. We impose no condition on how many colours fail at $`P`$.

## A mixture outside the earlier team criteria

For each $`(a,z)`$ use $`S(a,b,z)`$. In layers zero and one, let $`b`$ be the image of $`a`$ under the cycle $`(1,2,\ldots,10)`$ fixing zero. In layer two use $`b=a+1`$. This gives a one-factorization because the $`b`$ values in each layer are a permutation. Swap colours $`(0,0)`$ and $`(0,1)`$ on the six vertices in rows 1 and 10. They are closed in both colours. This leaves 31 split colours and two row colours. Each resulting matching uses exactly two old cyclic colours.

The [graph check](circle_switches.py) verifies the following for **every choice of deletion**. Close each three-set by repeatedly applying all colours of edges inside it to all its vertices. Stop at stability or at more than twelve vertices. Of the 5,984 starts, the only closure of size at most twelve is layer two together with the singleton. A complete subgraph whose edges are filled by its own matchings is closed under these operations.

* In [three teams of eleven](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams/), every team together with the deleted vertex would be a closed twelve-set. Its eleven home colours fill all 66 edges. Three different twelve-sets would be needed.
* In [eleven teams of three](triple-teams.md), three respecting home colours in one team would fill a closed four-set with the deleted vertex. Thus at most 22 colours respect any such division. Both bounds in the earlier order-33 table require at least 25.
* For [projective partners](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k33/projective/), a nonidentity product cannot fix three points. After each deletion the checker finds a power of a product of two partners fixing at least three but fewer than 33 points. Each partner fixes its missing vertex.

On this example 201 relabellings win for the reference marking. For 230 relabellings at least two of $`H_0,H_1,H_2,H_3`$ win, including 70 for which all four win.

## How many recolourings of the cyclic example?

Keep the labelled vertices and ignore colour names. The two-old-colour hypothesis alone gives $`1{,}582{,}182{,}306{,}074{,}834{,}791{,}774{,}863{,}104`$ decompositions. This counts edge partitions, allowing isomorphisms. Here is the recurrence.

Name each new colour by its edge at the singleton. Join old colours to new colours when they share an edge. Degree one on either side means equality of matchings. Remove these isolated pairs. All remaining new degrees are two. So are all old degrees, since both sides have the same size and every remaining degree is at least two. On each cycle the assignment at a vertex must be one of the two perfect matchings of the cycle. The set of vertices choosing the alternative to the singleton's assignment is nonempty, omits the singleton and is closed for every old colour of that cycle. Conversely one can apply a cyclic permutation on such a set and leave all other edges alone. The supporting cycle and its set can be recovered from the new colouring.

For different rows and different layers there is no such nonempty set by the translation argument. Consequently a cycle uses one common row or one common layer. In a common layer, different row parameters force a single possible set, the union of the other two layers. In a common row, two distinct layer parameters act transitively between the points of each reflected row pair. Their two matchings on the home row and singleton form a four-cycle. Thus the possible sets are precisely the 31 nonempty unions of the five row pairs. They work for all three colours in that row.

Process the eleven rows. In each, leave all three colours available, choose a transposition and one of the 31 sets, or use one of the two three-cycles and one of the 31 sets. If the final numbers of available colours by layer are $`a,b,c`$, multiply by $`a!\,b!\,c!`$ for the remaining layer permutations, including fixed points.

## Checks

Run `python3 -IB circle_switches.py` from this directory. The checks of the example, the number of different reference partitions and the count of decompositions use Python and the arguments above. The [Lean script](verify_two_exchanges.sh) uses the pinned package. Run `lake env bash ../research/wild-number-complete-graphs/verify_two_exchanges.sh` from [lean/](../../lean/).

* [The occupancy proof](WildCircle.lean) and [affine action](WildCircleAffine.lean) handle arbitrary row matchings and the relabelling of splits.
* [The reference table](WildCircleData.lean), [the count](WildCircleWin.lean) and [the mixed-colour proof](WildCircleMix.lean) give `Cyclic.cyclic_two`. The [distinctness proof](WildCircleDistinct.lean) shows that the 132 successful parameter choices give different unlabelled partitions. [The transfer](WildExchangeSharp.lean) proves both sharp wild numbers from the same layout.
* [The five outcomes](WildCircleMoves.lean) and [the averaging lemma](WildCircleCount.lean) give two wins in one relabelling. [The paths](WildCirclePaths.lean) and [the construction of a failure](WildExchangeForce.lean) yield [`Cyclic.repairs`](WildCircleRepairs.lean) for every factorization satisfying the row or split condition.

Clear1nsight used OpenAI Codex for this argument and the verification. The unrestricted conjecture at both orders remains open.
