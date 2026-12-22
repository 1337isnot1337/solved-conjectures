# Four deletions suffice to hit all six-cups

[Issue 394](https://github.com/1337isnot1337/solved-conjectures/issues/394) · [Erdős 107](https://www.erdosproblems.com/107) · [Finite check](weighted-hull-grid.py)

**Partial result.** In the [weighted problem](weighted-obstructions.md) with adjacent double anchors and weight limit six, one can destroy every six-cup in the first order by deleting at most **four** ordinary points. This improves the [bound of six deletions](weighted-four-caps.md#deleting-second-points). The proof includes a finite case check.

Consequently the number of ordinary points is at most **24**, using [Michael Schroeder, Theorem 5.2](https://zenodo.org/records/22842891) as an input. See the [certificate check](#check-of-the-input-to-the-bound-of-24) below. The target is 20. Even ruling out 21 points in this subproblem would leave other cases of the convex heptagon problem.

## From cups to paths

Let $R$ be the ordinary points. Use the [two orders](weighted-hull-sweep.md#the-two-orders) in which the double anchors are $p=(0,-1,0)$ and $q=(-1,0,0)$ and every point of $R$ has homogeneous coordinates $(x,y,1)$. The points are in general position. All $x$ coordinates are distinct and so are all $y$ coordinates. A convex subset has weight at most six.

In increasing $x$ order call an edge a **fall** when $y$ decreases. A cup has increasing slopes and a cap has decreasing slopes. Count their lengths in vertices. We use the following consequences of the weight bound.

* There is no five-cap, since it would be convex together with $p$. There is no seven-cup.
* A falling edge followed by any edge gives a positive turn. For a rise after a fall this follows from the slopes. Two successive falls cannot give a cap since it would be convex with both anchors.
* A six-cup begins with two falls. Otherwise its last five points increase in $y$ and give a convex set with $q$.

The same statements hold after exchanging the coordinates and the anchors, with turns measured in the new coordinates.

Define the depth of a point to be the maximum number of falls on a path of consecutive falls ending there. Here a path may skip points in $x$ order. Write $A,B,C$ for the sets of points occurring first, second and third, respectively, on some six-cup.

**The depths on $A,B,C$ are exactly $0,1,2$.** In position $i$ of a six-cup, for $1\le i\le3$, the depth is at least $i-1$. If it were at least $i$, take a path with $i$ falls ending at that point and continue along the cup. Every new turn is positive by the falling-edge rule. This would give a seven-cup. Thus the three sets are disjoint. In each set the $x$ and $y$ orders agree, since the depth increases along every fall.

Form a directed graph with all falls from $A$ to $B$ and all falls from $B$ to $C$. Every six-cup starts with a path through these layers. Conversely, each such path extends to a six-cup by keeping a four-cup starting at its third vertex. Both new turns are positive.

By the vertex form of Menger's theorem, either four vertices meet all these paths or there are five vertex-disjoint paths. Endpoints count as vertices here. Equivalently, split each vertex into an entrance and an exit joined by an edge of capacity one. Give the remaining edges capacity five, including those from a new source to $A$ and from $C$ to a new sink. A cut of capacity less than five selects only split vertices, while an integral flow of value five gives the paths.

## The pattern forced by five paths

Sort the five points in each layer by increasing $x$, hence by increasing $y$. Name the rows $a_1,\ldots,a_5$, $b_1,\ldots,b_5$ and $c_1,\ldots,c_5$.

A matching by falls between two such rows can be put in order. If $u$ precedes $v$ in the upper row, $w$ precedes $z$ in the lower row and the falls are $uz,vw$, then

```math
 x_u < x_v < x_w < x_z,\qquad y_v > y_u > y_z > y_w .
```

Thus $uw,vz$ are falls as well. Swap adjacent inversions until the matching is in order. Do this separately for the two matchings. We now have five columns with

```math
 x_{a_i} < x_{b_i} < x_{c_i},\qquad
 y_{a_i} > y_{b_i} > y_{c_i}.
```

In particular $c_5$ is rightmost among these fifteen points. Since it belongs to $C$, there are three further points $d,e,f$ to its right such that $c_5,d,e,f$ form a cup in that order. We will exclude just this pattern on eighteen points. We do not prescribe the other four continuations.

## The finite contradiction

Here are all the conditions in the [Python check](weighted-hull-grid.py). Each is necessary. We only need the implication from a configuration to a satisfying assignment.

1. Within each row the two orders increase. Within a column the $x$ order goes down the rows and the $y$ order goes up. Use all comparisons implied by these two rules and the known $x$ order of the final three points. For each unspecified pair in each order use a Boolean variable, with the negative literal for the reverse comparison.
2. Give each unordered triple a sign for one ordering, using alternation for permutations. The last four points of the specified cup have positive signs in their $x$ order. When exchanging the axes use the opposite sign on every ordered triple.
3. Apply the rest of the test in both coordinates. Use each ordered tuple compatible with the fixed comparisons, conditional on consecutive comparisons in the chosen order. A rise followed by a fall forces a negative turn.
4. For each possible pair, `last3` and `last4` record that a cap of the indicated length ends with that pair. A negative turn forces `last3`. With `last3` on the preceding pair it forces `last4`. With `last4` it would give a five-cap, so that case is forbidden.
5. The other flags record the **endpoints** of a chain. A negative turn forces `cap3`. Two consecutive negative turns force `cap4` and two positive turns force `cup4`. Prepending a fall to a four-cup forces `cup5`. The same operation on a five-cup gives a six-cup.
6. A five-cup and a four-cap cannot share both endpoints. Neither can a six-cup and a three-cap. In each case the two chains lie strictly on opposite sides of the chord between their endpoints and together give seven points in convex position.

The flags can be set to the actual chain statements. The test only uses the indicated implications. Even transitivity of the unspecified comparisons can be left out.

The check generates 3,409 variables including the true constant and 74,568 clauses. It splits on six particular flags, turns or comparisons. Within each case, if all but one literal of a clause are false the remaining one is forced. If every literal is false the case is impossible. For a split that is already determined, only its forced value is used. Both values are tried at every other split. This gives **ten terminal contradictions**, so the eighteen points do not exist.

Run `python3 -I -B weighted-hull-grid.py` in this directory. The proof uses the standard library. An optional output path writes the same clauses in DIMACS format for separate checking.

## Conclusion

At most four vertices therefore meet all the initial triples. Delete them. The remainder has no six-cup, no five-cap and no convex seven-gon. If 21 points remained, the [five-point extension at the left anchor](weighted-hull-sweep.md#why-the-two-chains-must-overlap) would give 26 points with the same three exclusions, contradicting Schroeder's Theorem 5.2. This proves the bound $20+4=24$ subject to that theorem.

## Two further consequences

**Other projection intervals.** Take a [sweep interval](weighted-hull-sweep.md#the-two-orders) with $X=x+t y$ and no five-cap. Four deletions suffice to hit every six-cup there. Use $X,y$ throughout the proof. A fall in $X$ order is also a fall in $x$ order, since $t\ge0$. Hence a pair of successive falls still makes a positive turn. Interchanging the axes reverses both the order of a falling triple and the determinant sign, so this rule holds in the other direction too. The $y$ order and the signs of triples in it have not changed. Thus the prohibition on five-caps in the exchanged coordinates still follows from the weight of $q$. These are all the hypotheses used in the proof besides general position and the exclusion of seven points in convex position. By symmetry, in an interval without a five-cup one can hit all six-caps with four deletions.

**Without Schroeder's theorem.** The finite check alone, together with the classical cups-caps theorem, gives $`|R|\le34`$. After the four deletions, collect the second points of the remaining five-cups. They increase in both coordinates. Indeed the first edge of every five-cup falls, and a fall between two second points would let us prepend two edges to the last four points of the second cup, making a six-cup. A four-cup of second points could be extended in $y$ order by the predecessor of its last point. The final step goes left and up after a step right and up, giving a positive turn and hence a forbidden five-cap in the exchanged coordinates. There are no five-caps in $x$ order either. Thus there are at most $\binom52=10$ second points. Removing them leaves at most $\binom63=20$ points, since both five-cups and five-caps are now excluded.

## Checks and review

OpenAI Codex developed the path argument and the finite check. Claude Opus 5.6 reviewed the reduction, the code and the use of Theorem 5.2 on 22 December 2026. It found no mathematical gap and suggested the two consequences above. I corrected a link to the five-point extension. The proof uses the falling-edge rule when extending a cup. No extra clause forcing the signs of all falling triples is needed.

On the homelab, Python checked all ten branches. Separately, CaDiCaL 2.1.2 with `--lrat --no-binary` gave an unsatisfiability certificate for the same clauses. `lrat-trim` 0.2.1-rc3 with `-S --rup` verified 4,897 additions. The DIMACS file has SHA-256 `e3fe50f040a1602e01578ac46e70705cc4f41897321a1d861cc5916a5917b44b`. These runs check the finite inference. The geometric interpretation of the clauses is the argument above. There is no independent human review or Lean formalization.

### Why the residual theorem is different

[Schroeder, Theorem 4.3](https://zenodo.org/records/22842891) gives a five-point transversal under a separate hypothesis. The residual set there excludes any point ending a five-cup and starting a four-cap. The double-anchor hypotheses allow this junction. For example, give the eight ordinary points abscissae $1,\ldots,8$ and respective ordinates

```math
1000,\ 100,\ 10,\ 1,\ 0,\ 11,\ 20,\ 28.
```

The slopes between consecutive points are $-900,-90,-9,-1,11,9,8$. Thus point five ends a five-cup and starts a four-cap. The [exact hull check](weighted-four-caps.py) verifies general position and all $8+2\binom85+\binom83=176$ weight-seven selections with the two double anchors. Conversely the path argument above uses the two coordinate orders supplied by the anchors. The case of an arbitrary residual set in Theorem 4.3 remains separate.

### Check of the input to the bound of 24

I used Theorem 5.2 as a published input. On 22 December 2026 I checked the following parts of its upper-bound certificate in [Schroeder's archive](https://zenodo.org/records/22842891), SHA-256 `706786a26ec7537396c069fcedf89ab298618e0064a4be5944e96982e85a5fc2`.

1. Taking the encoded primitive clauses as given, a separate Python program checked the 402 local seed proofs and the two stages of propositional deductions. The seed proofs took 407 additions and the two stages took 40,694 and 110,553. They used 10,904,450 hints altogether. Every inferred clause was checked by propagating units to a contradiction.
2. Selecting the 91,720 clauses in `ES7CoverageData`, renumbering the 35 hole variables, reconstructing the 1,448 clauses counting nine holes and adding the padding tautology gave exactly the 93,169 rows of `ES7CoverageLiteral`.
3. `lrat-trim` 0.2.1-rc3 with `-S --rup` checked all 381,647 additions against those rows, both on the original LRAT text and with the single redundant hint identified in the paper removed. The original LRAT text has SHA-256 `8bef8a29ea7ef165d73bf826bf5c318e47fe341ae60a127a34f276e940d8a53f`.

These checks cover the Boolean deductions. For the geometric interpretation and validity of the primitive clauses I rely on the paper and its Lean development, which uses `native_decide`. I have not rebuilt that development.
