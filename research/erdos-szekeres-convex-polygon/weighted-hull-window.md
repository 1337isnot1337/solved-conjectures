# Swap counts in the two-anchor sweep

[Issue 394](https://github.com/1337isnot1337/solved-conjectures/issues/394) · [Erdős 107](https://www.erdosproblems.com/107) · 22 December 2026

**Computer-assisted partial result.** In the [sweep between adjacent double anchors](weighted-hull-sweep.md), with $`n\ge 21`$ ordinary points, at least $`3n-59`$ consecutive projection intervals have both a 5-cup and a 5-cap. This gives four intervals for 21 points and seven for 22. We also locate a point that must take part in at least three swaps. The improvement uses only the two endpoint orders and the existing chain alternatives. It leaves the existence of such an obstruction and the heptagon conjecture open.

## Endpoint reduction

Use the notation and general-position assumptions of the sweep. The two adjacent hull vertices have weight two each. The remaining points have weight one and no convex subset has weight seven or more. A 5-cup has five vertices and positive turns, a 5-cap five vertices and negative turns. Assume at least 21 ordinary points. We count intervals after making the pair crossings distinct, as in the sweep.

Let $`I`$ be the last interval with no 5-cap. Take $`J`$ to be the first interval after $`I`$ with no 5-cup. Every interval strictly between them has both. Choose representatives $`t_I<t_J`$ and set
```math
 X=x+t_I y,\qquad Y=x+t_J y.
```
This change of coordinates has positive determinant. In each order use the **original** determinant signs of triples listed in that order. Restrict to any 21 ordinary points. Their $`X`$ order has no 5-cap and their $`Y`$ order no 5-cup. By [the two chain alternatives](weighted-hull-sweep.md#why-the-two-chains-must-overlap) these orders have a 6-cup and a 6-cap respectively. This is where we use [Schroeder, Theorem 5.2](https://zenodo.org/records/22842891), a computer-assisted result whose certificates we have not independently checked.

In increasing $`X`$ order call an edge falling when $`Y`$ decreases. Each falling edge corresponds to one swap between $`I`$ and $`J`$. Two observations give most of the constraints.

1. A triple starting with a falling edge has positive turn. If the next edge rises, the slopes prove this. If it falls, both edges have increasing original $`x`$ and decreasing original $`y`$. A negative triple would be convex with the two anchors, as shown in the sweep.
2. Every 5-cup starts with a falling edge. Otherwise all its slopes would be positive, giving a 5-cup in the same order in $`Y`$. Applying this also to the last five vertices shows that any 6-cup begins with **two** falling edges.

Exchanging $`X,Y`$ reverses the sign used for each ordered triple. A triple that descends in the other coordinate also reverses its vertex order, so observation 1 still holds. The absence of a 5-cup in the old $`Y`$ order becomes the absence of a 5-cap in the new first order, and conversely. Thus observation 2 gives the corresponding statement for a 6-cap in the old $`Y`$ order.

### A short list of possibilities

Assume at most four pairs reverse. The first three vertices of the 6-cup reverse and use three pairs. Any other reversed triple needs at least two more pairs. Therefore the 6-cap starts with exactly these three vertices in reverse order.

We may take the triple to be consecutive in $`X`$ order. To see this, name the vertices $`a,b,c`$ in that order. Each point between $`a`$ and $`c`$ in the first order accounts for at least one extra inversion with them. If there is such a point, it uses the entire spare budget. In the gap $`a,b`$ it has to lie below $`c`$ in $`Y`$, since otherwise it reverses with at least two of $`a,b,c`$. In the gap $`b,c`$ it must lie above $`a`$. No other point can separate the triple in $`Y`$ without another inversion. Now exchange coordinates if necessary and rename the points.

Number positions from zero. Suppose the triple starts at $`r`$. Any fourth inverted pair is adjacent or is $`(r-1,r+2)`$ or $`(r,r+3)`$, when defined. Indeed, each point strictly between the two ends must form an inversion with one of them. Those inversions must all belong to the triple, so a nonadjacent extra pair has one end in the triple and the other immediately outside. To see why the two shorter jumps $`(r-1,r+1)`$ and $`(r+1,r+3)`$ are impossible, transitivity would also force the corresponding longer jump.

The next edge after the reversed triple rises in both orders. A further descent would give a second reversed triple. All later edges rise by increasing slopes, in the respective coordinates. Thus in each long chain its last four points occur in the same order in both projections. Its final three points come after the whole triple in $`X`$, using consecutiveness for the chain in the second order. This gives $`0\le r\le15`$.

## The finite test

The [Python generator](weighted-hull-window.py) prints a Boolean formula for each $`r`$. We prove only that a configuration would satisfy the formula.

- The pair variable $`D_{ij}`$ records a fall, and $`T_{ijk}`$ is a positive turn, with indices increasing. Force the three inversions, allow only the extra pairs just listed, and permit at most one extra. A fall followed by either kind of edge gives a positive turn. A rise followed by a fall gives a negative turn.
- For four points in increasing horizontal order, list the four triple signs in lexicographic order. No three of these signs alternate. In fact if the first and last signs agree, the two middle signs agree with them by the slope test. Otherwise the only possible failure would have the two middle signs in the opposite order from the ends. For example, with consecutive slopes $`u<v>w`$, a negative second sign forces $`u>w`$, while a positive third sign forces $`w>u`$. Negating every slope covers the other case. Apply this rule also to a triple preceded by a point far to the left at height zero. Its signs against the three pairs are the negations of their fall variables.
- Exclude five-vertex caps and require each five-vertex cup to start with a fall. It suffices to test consecutive turns along a chain.
- For fixed endpoints, set the cap and cup indicators true when the specified paths exist. The subscripts here count **edges**. Two- and three-edge caps are recorded directly. Prepending a falling edge to a cup gives a cup by observation 1. Record four-edge cups formed this way and their extensions to five edges. A five-edge cup gives a four-edge cup with the same ends by deletion. A further falling edge cannot precede a five-edge cup. Finally a cap and cup on the same ends, with edge counts $`2+5`$ or $`3+4`$, would give a convex heptagon. The two chains are on opposite sides of their chord, and each edge supports their union. These rules only require implications from actual paths.
- For each of the two chains require a witness for its last four vertices, as above. The first chain needs a cup from $`r+2`$, the second a cap from $`r`$. The two witnesses may differ.

All 16 formulas are unsatisfiable. Hence every restriction to 21 ordinary vertices sees at least **five** swaps between the same two intervals. In particular there are at least four consecutive intervals with both chains.

## A point involved in at least three swaps

There is a second restriction on the **same** interval of swaps. For every choice of 21 ordinary points, at least one exchanges order with three or more of the other twenty. This condition allows us to count swaps on larger sets.

Suppose instead that the graph of falls on these 21 points has maximum degree two. A reversed triple is then an isolated triangle. Its vertices are consecutive in the first order, since a point between the two outer vertices would reverse with at least one of them. The same argument applies to the second order. Moreover, no falling pair can straddle that block. For $`i<j<k`$, a fall from $`i`$ to $`k`$ requires a fall from $`i`$ to $`j`$ or from $`j`$ to $`k`$. Thus for any fall from $`i`$ to $`k`$ there are at most two intervening vertices, one for each spare incidence at its ends.

As before, take the first three vertices of a 6-cup in the first order. This gives the block $`r,r+1,r+2`$. The 6-cap in the second order can now start with a **different** block. For either chain, all its later vertices follow that whole block in both orders. Indeed, there are no falls joining the block to the outside, so the first edge leaving it rises. Increasing slopes in the appropriate chart give the rest.

One more test uses both orders. Suppose $`i<j<k<l`$ form a cup in the first order and $`ij`$ rises. All three edges then rise. If $`h<l`$ and $`hl`$ falls, the order of these five points in the second projection is $`i,j,k,l,h`$. The last turn is positive, since the vector from $`k`$ to $`l`$ has two positive coordinates and the vector from $`l`$ to $`h`$ goes left and up. This would give a forbidden 5-cup in the second order.

The option `--degree-two` keeps the turn, path and five-point tests above. It replaces the limit on the total number of falls by the degree bound and the restrictions just proved. At each vertex every three incident pairs have a clause prohibiting three falls. An incoming fall sets an indicator at its right endpoint for the four-point test. For the two long chains we choose the 6-cup block at $`r`$ and allow every possible starting block for the other chain. A chosen block forces two consecutive falls and at least one of the corresponding three-vertex tails. A configuration would satisfy these clauses by taking its actual chains.

All 16 formulas are unsatisfiable. For $`n=21`$ the first test already gives at least five swaps. For larger sets choose any 21 vertices and delete one vertex of degree at least three. Its deletion removes at least three swaps. The original two endpoint orders restricted to any remaining 21 vertices still meet the hypotheses, so we can repeat down to 21. The resulting bounds are

```math
 \#\text{swaps}\ge 5+3(n-21)=3n-58,\qquad
 \#\text{consecutive intervals with both chains}\ge 3n-59 .
```

For instance, 22 points require at least eight swaps and seven consecutive intervals with both chains.

## Reproduction

We used Python 3, CaDiCaL 2.1.2 and [lrat-trim revision 4231949](https://github.com/arminbiere/lrat-trim/tree/423194927df747528d5b7364806b5b77b2660c12) compiled with `cc -O2 -DNDEBUG`. Run with both executables on the path. Both programs use exit code 20 for success in the loop. Check the solver and checker output as well.

```bash
set -eu
for r in $(seq 0 15)
do
    b=$(printf 'r%02d' "$r")
    python3 weighted-hull-window.py "$r" >"$b.cnf"
    cadical --lrat --binary "$b.cnf" "$b.lrat" >"$b.solve" || test "$?" = 20
    grep '^s UNSATISFIABLE' "$b.solve"
    lrat-trim -S --rup "$b.cnf" "$b.lrat" >"$b.check" || test "$?" = 20
    grep '^s VERIFIED' "$b.check"
done
sha256sum r[01][0-9].cnf | sha256sum
```

In a clean directory the last command gives `467a98dfa75b14b5c3c6d1ac8c59deadadbd90d19543316d01dd30433ee55a45`. The 16 files have 2,149,814 clauses in total. The checker verified 1,149,234 added clauses by reverse unit propagation. The control `python3 weighted-hull-window.py -n 8 0` is satisfiable. The control still requires the two long chains explicitly.

In a separate check, an independent Codex reviewer examined the reduction and the clause families and regenerated the 16 input formulas. Among all 10,373 permutations of 21 positions with at most four inversions, 397 had a reversed triple. Each triple was unique, and in 36 cases we needed the coordinate exchange. The reviewer recovered the aggregate input hash above. That review did not replay the certificates.

For the second test repeat the loop in another clean directory. Replace the generator line with `python3 weighted-hull-window.py --degree-two "$r" >"$b.cnf"`. The aggregate input hash is `7a50c43482188ffa4dcc522ab51baae088a862a4508add7781d5f40f4ec41aff`. These 16 files have 2,471,518 clauses. The checker verified 4,661,947 added clauses by reverse unit propagation. The eight-point control remains satisfiable with `--degree-two`. We checked 1,374 assignments from small coordinate examples against the clauses and verified that the original inputs were unchanged.

A second review by the same Codex reviewer checked the extra geometric implications, the case split, the generator and the deletion argument. That review did not cover the certificate replay or the external theorem.

The certificates concern these formulas. The geometric reduction is a pen-and-paper argument and has no formal verification. No priority claim is made.

OpenAI Codex and Cinna Davis.
