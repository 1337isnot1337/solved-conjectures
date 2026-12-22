# Three double anchors leave room for at most 14 interior points

[Issue 394](https://github.com/1337isnot1337/solved-conjectures/issues/394) · [Erdős 107](https://www.erdosproblems.com/107) · 22 December 2026

**Computer-assisted partial theorem.** Suppose a planar set in general position has triangular hull. Give each hull vertex weight two and each interior point weight one. If every subset in convex position has weight at most six, then there are at most 14 interior points.

This excludes the equality case in the [two-anchor bound](weighted-hull-pairs.md). A [smallest weighted obstruction](weighted-obstructions.md) to the heptagon formula would therefore have at least **19 interior points**. Cases with two, one or no double anchors remain open in this argument.

## A sign determined by two edges

It suffices to exclude 15 interior points, since deleting extra interior points preserves the hypotheses. Denote the anchors by $`p,q,r`$. Put $`p=(0,0)`$ and all other points in $`y>0`$. Use the projective chart

```math
 (X,Y)=(x/y,-1/y).
```

The homogeneous transformation has determinant one and the denominators are positive, so orientations away from $`p`$ are unchanged. For points $`u,v`$ in order of increasing $`X`$, the original turn $`puv`$ is negative. The abscissae are distinct. Label the two remaining anchors so that $`q`$ is first and $`r`$ last in this order. The interior points lie strictly below $`qr`$, since their original positions are on the same side of that line as $`p`$.

In this chart an increasing chain is a cup if consecutive slopes increase and a cap if they decrease. A slope on a longer interval is a weighted average of the consecutive slopes. Thus all triples on a cup are positive and all triples on a cap are negative. Either chain is in convex position. For a cap we can also prepend $`p`$ in the original plane, since the triples through $`p`$ have the same negative sign.

Number the **interior points only** from 0 through 14. For $`i<j`$ color the edge $`ij`$ by these rules.

* $`A`$ means the turn $`qij`$ is negative.
* $`B`$ means the turn $`ijr`$ is negative.
* $`C`$ means neither is negative.

The first two cannot both hold, since $`qijr`$ would be a cap whereas $`qir`$ is positive. Both $`A`$ and its complement are transitive on increasing triples, by comparing slopes from $`q`$. The same holds for $`B`$ and its complement by comparing slopes to $`r`$.

The key is that for $`i<j<k`$,

```math
 ijk\text{ is positive}\quad\Longleftrightarrow\quad A_{ij}\ \text{or}\ B_{jk}.
```

Indeed, a negative turn with $`A_{ij}`$ makes $`qijk`$ a cap, and with $`B_{jk}`$ it makes $`ijkr`$ a cap. In either case adjoining $`p`$ gives weight seven. Conversely, a positive turn with neither condition makes $`qijkr`$ a cup of weight seven.

## Encoding the necessary conditions

The [generator](weighted-hull-triangle.py) uses one variable per possible color on each edge. It enforces exactly one color and the four transitivity conditions. To see why all remaining clauses hold in a putative configuration, assign each path variable its literal meaning of existence. Lengths below count **edges**. We only require implications from real paths to the variables.

**Interior paths.** A cup consists of zero or more $`A`$ edges, then one arbitrary edge, then zero or more $`B`$ edges. Indeed, after the first non-$`A`$ edge every later edge must be $`B`$ by the turn rule. A cap of at least two edges starts with a non-$`A`$ edge, ends with a non-$`B`$ edge and has only $`C`$ edges in between. Hence the four path types in the code.

* `a` records all-$`A`$ paths through length three.
* `cup` extends an all-$`A`$ path by any edge, or a cup by a $`B`$ edge, through length five. Any single edge is already a cup.
* `left` records a non-$`A`$ edge followed by zero or more $`C`$ edges, through length three.
* `cap` appends a non-$`B`$ edge to a `left` path. Length four is forbidden since the five points and $`p`$ have weight seven.

Each path of length at least three can be shortened by one with the same endpoints. For a cup or cap take a subsequence. For the two other types delete the first internal vertex and use transitivity of $`A`$ or its complement. The limits in the loops simply omit lengths too large for the index interval.

A cup and cap with common endpoints lie on opposite sides of the chord except at their ends. Their union is a convex polygon with as many vertices as the sum of the two lengths. We forbid length pairs $`(4,3)`$ and $`(5,2)`$. A five-edge cup cannot continue along a $`B`$ edge, since this yields seven points. Four successive $`A`$ edges give a five-point cup whose last edge is non-$`B`$, so appending $`r`$ gives weight seven.

**Paths from an anchor.** A cup starting at $`q`$ with two further points starts with a non-$`A`$ interior edge. Each further edge must be $`B`$, inductively by the turn rule and exclusivity. Five further points have weight seven with $`q`$. If a four-edge cup runs from $`q`$ to $`j`$, no $`i<j`$ can have $`A_{ij}`$. Such an $`i`$ lies above the chord $`qj`$ while the three internal vertices of the cup are below it, so adding $`i`$ gives a convex set of weight seven. Reflection reverses the order, interchanges $`q,r`$ and swaps $`A,B`$. This gives the remaining clauses.

The optional symmetry clause forbids $`A`$ on the edge from 0 to 14. If that edge has color $`A`$, reflection makes it $`B`$. The main check below omits this clause.

## Reproduction and scope

Run from the directory containing the generator with Python 3, CaDiCaL 2.1.2 and [lrat-trim at revision 4231949](https://github.com/arminbiere/lrat-trim/tree/423194927df747528d5b7364806b5b77b2660c12). The checker was built from `lrat-trim.c` with `cc -O2 -DNDEBUG`.

```sh
python3 weighted-hull-triangle.py --no-symmetry > free15.cnf
sha256sum free15.cnf
cadical --lrat --binary free15.cnf free15.lrat
lrat-trim -S --rup free15.cnf free15.lrat
```

Both the solver and checker return 20 on success here. Check for `s UNSATISFIABLE` and `s VERIFIED` respectively. The second program checks every addition by reverse unit propagation. The solver need not generate identical proof bytes to certify the same formula.

| Run | Variables | Clauses | Result | Checked additions |
| --- | ---: | ---: | --- | ---: |
| 15, no symmetry clause | 1,190 | 9,302 | UNSAT | 213,959 |
| 15, with symmetry clause | 1,190 | 9,303 | UNSAT | 198,985 |
| 14, with symmetry clause | 1,021 | 7,456 | SAT | — |

The SHA-256 of `free15.cnf` is `a0ec3baaf34c724b08ccdad39fbe0efa26081651180d8c78d7406505ec9ce874`. The default command with symmetry produces `40bcf7b2e2943f62e86dc292f55ca81ef18b4255bbac57628533f8eb14baed23`. Use `-n 14` for the positive control. A satisfying assignment need not come from points. The theorem makes no assertion that 14 can be attained.

Codex derived the turn rule and path reduction, implemented the generator and ran the checks. Claude Opus 5.6 independently audited the geometric implications and the original path clauses by hand. The revised generator produced the identical 15-point formula with symmetry, and the run without the symmetry clause was checked separately. This is a computer-assisted exclusion on the research branch. The translation of geometry into clauses is not formalized in Lean. There is no external referee report or priority claim.
