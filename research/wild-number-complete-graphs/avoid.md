# Seven-sets missed by the first four completion tests

The [four rows](exchanges.md#completion-tests-on-the-ordinary-edges) need not occur at any root of a one-factorization of $`K_{16}`$. This happens for both the binary and cyclic examples in [anchor.py](anchor.py). The sufficient conditions below cover every root in both examples. Their wild numbers already follow from [Boruszewski’s symmetry result](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/order-three/). Permuting three binary coordinates cyclically or shifting by five modulo fifteen gives the required colour-permuting symmetry of order three. The new tests leave the unrestricted order-15 question in [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155) open.

## Binary obstruction

Label the vertices by $`\mathbb F_2^4`$ and colour $`uv`$ by $`u+v`$. Each nonzero colour pairs every vertex with a unique mate. Call a seven-set valid when no colour occurs on three of its edges. On a valid seven-set the 21 edges give at least six doubles. A double has four endpoints of sum zero, hence an affine plane with **all three** opposite pairs doubled. Distinct such planes share at most one point. Indeed three common points determine the plane, and with exactly two common points their edge colour would triple.

Thus there are at least two planes. They meet in a single point and exhaust the seven-set. No third plane can meet each in at most one point. So the seven-set uses all fifteen colours, and the number $`h`$ of doubles incident with the root is either 3 or 6 according as the root lies on one plane or both. This excludes every original row.

Conversely two planes meeting in one point give a valid seven-set. Translate the common point to zero. The two direction spaces are complementary, so the nine edges between their nonzero parts have nine distinct colours outside both spaces. Each point is the common point of $`35\cdot16/2=280`$ such unions. There are $`15\cdot14/(3\cdot2)=35`$ choices of a two-space, and its 16 complements are the graphs of linear maps from one fixed complement to it. Each union has six other points, and translations act transitively. Each root therefore has **1,680** valid seven-sets with $`h=3`$ and **280** with $`h=6`$.

## Degree tests

Keep a valid seven-set. Let $`d`$ count its ordinary doubles. Remove both edges of each from the ordinary $`K_6`$ to obtain $`F`$. The [missed-pair multigraph](start-cuts.md) $`M`$ has one edge on the two ordinary vertices missed by each ordinary double. If $`j`$ counts crossing edges of $`M`$, then the legal score is $`36+h+3j`$. Two useful facts are

- $`\deg_M(v)=\deg_F(v)+d-5`$, since a double removes one edge at every vertex it covers.
- Any split with $`j=0`$ has exactly $`9-d`$ crossing edges of $`F`$. Each ordinary double then meets one side in three vertices and the other in one, contributing exactly one crossing edge outside $`F`$.

Assume all fifteen colours occur, so $`d=6-h`$. The following tests use only $`F`$ and the distinct forbidden splits.

**Two centres.** Suppose $`h=2`$ and $`F`$ has degrees $`3,3,2,2,2,2`$, with $`p,q`$ of degree 3. Require at most one forbidden split keeping $`p,q`$ together. If $`pq\in F`$, also require that no forbidden split separating them has five crossing edges of $`F`$. Then some legal split has $`j\le1`$.

Indeed $`M`$ has degrees $`2,2,1,1,1,1`$. If $`pq`$ occurs twice, all four cuts keeping them together have $`j=1`$. If it occurs once, put them with either of their two other neighbours. Both cuts have $`j=1`$. Otherwise $`M`$ consists of two three-vertex paths, giving a cut with $`j=0`$ separating $`p,q`$. Each ordinary double covers at least one of $`p,q`$, so their four incidences outside $`F`$ lie on four distinct edges. Hence $`pq\in F`$, and the second requirement makes the cut legal.

**One centre and an isolate.** Suppose $`h=3`$ and the degrees of $`F`$ are $`4,3,3,3,3,2`$. Let $`p,q`$ be the vertices of degrees 4 and 2. Require that no forbidden split separating them has six crossing edges of $`F`$. The multigraph $`M`$ consists of a path on three vertices centred at $`p`$, a separate edge and the isolate $`q`$. Separating the path from the remaining three points gives a legal $`j=0`$ split.

**At most three vertices of degree above two.** Suppose $`h=3`$ and $`F`$ has at least three vertices of degree 2. The vertices of larger degree support every edge of $`M`$. If there are three, require that they form a legal side. If there are two, at least one of the four cuts keeping them together is legal, since at most three cuts are forbidden. In either case $`j=0`$. This covers all 1,680 binary starts with $`h=3`$.

## An ordinary four-set using three colours

This test also allows missing colours. Suppose four ordinary vertices span just three colours and $`h\le4`$. Let $`b`$ count distinct forbidden splits among the four putting the remaining pair $`u,v`$ together. Always $`b\le3`$. A root double forbidding such a split must use one of the edges $`zu,zv,uv`$, where $`z`$ is the root. Each edge belongs to at most one double.

The three doubles on the four-set all miss $`u,v`$. Every other ordinary double uses two disjoint edges incident with the pair, so it misses two vertices of the four-set. It contributes to $`j`$ on exactly two of our four splits. Consequently some legal split has

```math
j\le \left\lfloor\frac{2(d-3)}{4-b}\right\rfloor .
```

It suffices for the right side to be at most $`2,1,1,0,0`$ for $`h=0,1,2,3,4`$ respectively. In particular every such four-set suffices when all fifteen colours appear, by $`d=6-h`$ and $`b\le h`$. With $`h=4`$ at least one colour is missing since $`d\ge3`$.

All the tests use Boruszewski's [completion results through 40](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md#which-starts-of-score-40-finish), including score 40 with a missing colour, and the results for [41 with one crossing](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity41.md) and [42 with two crossings](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity42.md). At the latter two thresholds the six ordinary vertices may need regrouping. These cited results use written arguments and Lean certificates checked with the native evaluator. We do not replay them here.

## Checks

[avoid.py](avoid.py) checks all 5,005 six-sets per listed root. It validates the one-factorizations, applies the old and new tests and independently rescores the qualifying starts from the actual doubles. For the cyclic example take midpoints on $`\mathbb Z/15`$ and assign each edge from infinity the colour of its other endpoint. Translations fix infinity and act transitively on the other points.

| Root | Valid | Valid using all fifteen | First four rows | Any new test |
| --- | ---: | ---: | ---: | ---: |
| Binary, any | 1,960 | 1,960 | 0 | 1,680 |
| Cyclic, infinity | 2,010 | 270 | 0 | 150 |
| Cyclic, any other | 2,050 | 262 | 0 | 32 |
| [Score-40 example](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/score40-trap.json), root 0 | 2,118 | 580 | 1 | 50 |

The last example has 50 to 85 starts passing a new test over the sixteen root choices. At root 0 five qualifying starts omit a colour. These are counts of seven-sets, with each counted once regardless of how many new tests apply.

[WildAvoid.lean](WildAvoid.lean) checks the low cuts for the three specified degree lists of $`M`$ by pairing incidences without loops, checking 51, 12 and 1 outputs respectively before removing any duplicate multigraphs. The first incidence must pair with a different vertex, and equal remaining occurrences are interchangeable. It also proves the budget implication for a list of legal cut costs. The interpretations, binary argument, example counts and appeals to completion results are outside these Lean checks. Run `python3 research/wild-number-complete-graphs/avoid.py` and the [Lean replay](exchanges.md#replay-and-scope).
