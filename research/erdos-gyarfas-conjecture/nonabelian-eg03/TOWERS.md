# Dyadic cycles through towers of nonregular dipole covers

12 December 2026, [Erdős 64](https://www.erdosproblems.com/64), [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Written candidate with exact finite checks, self-audit only. No independent review or Lean verification.

**Theorem.** Start from two vertices with three edges between them. Take $h$ successive cyclic voltage covers of prime degrees $`p_i\ge13`$, allowing different primes and arbitrary voltages at every stage. If the final graph is simple it contains a simple cycle of length a power of two at least four, of length at most $`4\cdot16^h`$.

The total covering need not be regular. In particular this applies to a simple cubic bipartite Schreier dipole whose monodromy is any finite $p$-group for $p\ge13$, and to nilpotent monodromy with no odd prime divisors below 13, with the qualification on 2-parts and bounds below. This differs from the [regular solvable dipole](SOLVABLE.md) and [solvable Cayley](PAIRS.md) results. Arbitrary stabilizers are allowed here within the stated action class.

The proof uses two shapes in a quotient. Three disjoint equal paths return to the dipole. Two disjoint cycles joined by a path of the same length return to a different graph, with two rails and a matching. Allowing different lengths on its matching and rail edges makes a simultaneous induction possible.

## Coordinates and the two assertions

Let $`\Omega=\prod_{i=1}^h\mathbb F_{p_i}`$. Use permutations of the form

```math
 (x_1,\ldots,x_h)\longmapsto
 (x_1+c_1,\ x_2+c_2(x_1),\ \ldots,\ x_h+c_h(x_1,\ldots,x_{h-1})).
```

Call these triangular translations. They are closed under composition and inversion. On restriction to a fiber of the first coordinate, every such map gives a triangular translation between the remaining coordinate sets. In a tower, the voltage on an edge of the current cover depends only on the earlier coordinates and the base edge. Hence the edge transports have exactly this form.

All weights below are positive integer edge lengths. A weighted cycle has length the sum of those lengths. Equivalently one can subdivide each edge into that many edges, keeping different interiors disjoint. We prove the following assertions simultaneously.

* **D.** Between two copies of $`\Omega`$ put three matchings given by triangular translations. If they have no parallel edges, there is a simple dyadic cycle with length at most $`4\cdot16^h`$.
* **W.** On two copies of $`\Omega`$ take two rail permutations $A,B$, one per copy, both triangular translations, with all orbits of length at least three. Join successive points of each orbit by undirected edges of length one. Join corresponding points of the two copies by rungs of length $b$, where $`D=b+3`$ is a power of two at least four. There is a simple dyadic cycle with weight at most $`D\cdot16^h`$.

We use **D** for the name of the assertion and plain $D$ for the scale in **W**. A matching given by any triangular translation can replace the identity rungs, by changing coordinates on one rail. When $h=0$ neither input is possible. At positive height, if all the normalized permutations preserve the first coordinate, take a single fiber and use induction. No transitivity assumption is needed.

## Two transfer rules

Project to the first coordinate, keeping the sides or rails. Each edge of the projection carries a bijection between its fibers. All the configurations used for transfer have simple projected edges with a fixed choice of label on each. A path induces a triangular translation between its endpoint fibers. A lifted path cannot repeat an interior vertex because its projection is simple. Distinct copies with distinct starting points have disjoint interiors by bijectivity of every prefix.

**Theta.** Take three simple paths of equal dyadic weight $L\ge2$ between the same two distinct ends, otherwise disjoint. They induce three matchings on the endpoint fibers. If any two agree at any point we have a simple cycle of length $2L$. Otherwise apply **D** on the smaller fibers. Expanding the resulting cycle multiplies its length by $L$ and preserves simplicity.

**Barbell.** Take two vertex-disjoint simple cycles and a simple path joining them, meeting each cycle only at its respective endpoint. Suppose the three weights are the same power of two $L\ge4$. Orient the cycles. On their endpoint fibers they give two triangular permutations. An orbit of size one or two gives a simple cycle of weight $L$ or $2L$, respectively. Otherwise use the connector as a matching between the endpoint fibers. This gives **W** with $b=1$, on the remaining coordinates. Expand by the factor $L$. Each undirected rail edge is traversed using a lift of the oriented cycle or its reverse. Since the rail permutation has no orbit of size one or two, each undirected edge comes from just one positive arc. Distinct used edges therefore have distinct positive starting sheets. Bijectivity of prefixes proves interior disjointness also for this expansion.

Consequently either rule on $h$ coordinates costs at most $`4L\cdot16^{h-1}`$. The barbell rule is useful even when the two endpoint permutations need not commute.

## The two-rail calculation

We also use a temporary graph **U**, with the same input conditions on $A,B$ as **W**, rail length two and rung length one. Let $p$ be the first coordinate prime, and $u,v$ the first coordinate shifts of the two permutations. The following statements suffice.

1. In **W**, if at least one shift is nonzero, there is a simple dyadic cycle within its asserted bound.
2. In **U** on $h$ coordinates, suppose at least one shift is nonzero. If both are nonzero exclude $`v/u=\pm1`$, and also $`v/u=\pm5`$ for $p=13$. There is a simple dyadic cycle of weight at most $`4\cdot16^h`$. We only invoke **U** at these inputs.

### One zero shift

Interchange rails so that the upper shift is zero. Scale the lower shift to one in the common first-coordinate system. Keep the upper rail permutations over columns zero and $d$. Join them by the lifted paths down one rung, forward $d$ lower rail steps and up one rung. As $`0\lt d\lt p`$, the interior columns on the lower rail are distinct, and the paths define a matching with disjoint interiors. The two restricted upper permutations still have all orbits of length at least three.

* In **W** take $d=3$. The smaller graph is **W** with $`b'=2b+3`$ and $`b'+3=2D`$. The cost is at most $`2D\cdot16^{h-1}`$.
* In **U** take $d=4$. The connector has weight ten and the new rail edges have weight two. Divide by two and apply **W** with $b'=5$. The original weight is at most $`2\cdot8\cdot16^{h-1}`$.

In both cases the old and new rail edges are actual lifts or restrictions of the specified permutations.

### Two nonzero shifts

The projected graph has two copies of $`\mathbb F_p`$, steps $`\pm u`$ on top and $`\pm v`$ below, and vertical rungs. One can change either sign, interchange the rails and rescale both shifts together. The [exact checks](towers.py) with the [word list](towers.json) give either transfer configuration as follows.

| Type | Rail steps per path or cycle | Rungs | Common length |
| --- | --- | --- | --- |
| **W** | $3r$ | $r=2,4$ | $rD$ |
| **U** | $3r/2$ | $r=2,4$ | $4r$ |

The first row works simultaneously for every admissible $b$. The two transfer bounds are respectively at most $`D\cdot16^h`$ and $`4\cdot16^h`$.

Here is how the finite verification covers all the primes. In a word `a,A` go forward and backward on the current rail, and `b` crosses. First check a theta with independent formal increments on the two rails. The endpoint identities hold over the integers. Each possible forbidden coincidence on the same rail has difference $iu+jv$, where $`0\lt\max(|i|,|j|)\lt13`$. Thus both coefficients would have to be nonzero. Normalize their absolute ratio to a reduced fraction $c/a\ge1$. Up to the three symmetries, it is enough to take $(u,v)=(a,c)$.

For each such fraction the next chart is checked in two copies of the integers. A collision after reduction could occur only at a prime divisor of a difference of two required distinct positions on the same rail. At those primes at least 13, normalize to $u=1$ and the least positive representative among both signs of the ratio and its reciprocal. The remaining charts are checked directly modulo that prime. There are 19 rational and 70 finite charts for **W**, and four rational and one finite chart for **U** after the stated exclusions. The checker recomputes the required index sets. This proves both statements, and in particular completes **W** at the current height.

## The dipole

Normalize one matching to the identity. We can rebase at any mark by composing with its inverse on the right shore, and permute the marks. In the first coordinate we may translate, permute and rescale the three shifts. Assume they are not all equal, by the earlier fiber reduction.

### Three distinct projected marks

Write them as $0,1,s$. For $p=13,17$, `dipoles` in the replay checks the three classes for each prime. Here `a,A,b` indicate the three marks in the listed order, applied positively from the left and negatively from the right. The two barbell charts for $s=2,3$ in the integers also work modulo every prime at least 19, since the same-side coordinate spans are below 19.

For completeness, the [phase lattice argument](SOLVABLE.md#cyclic-phases-of-the-affine-quotient) suffices for all the other classes at $p\ge19$. Project the marked plane onto $`\mathbb F_p`$ by sending the two unit vectors to $1,s$. In the plane theta of arm length 16 every same-side difference $(i,j)$ satisfies $`\max(|i|,|j|,|i+j|)\le6`$. If a coincidence occurs, take a shortest nonzero relation in that norm. Normalize to $`i\ge j\ge0`$ by permuting the three zero-sum coefficients and changing sign. At norms four, five and six the earlier strip thetas are simple modulo the relation, and every possible new coincidence has determinant of absolute value at most 18 with that relation. A parallel relation is already a multiple by shortestness. A nonparallel one would give a nonzero determinant divisible by $p$, impossible. This is why the prime cutoff here is 19 for that argument. At norms at most three the only remaining possibilities are $(1,1)$ and $(2,1)$ since the marks are distinct and $p>3$. These give $s=2,3$ after rebasing and scaling.

All arm lengths or common barbell lengths here are at most 16. This proves the desired bound by either transfer rule.

### Two marks coincide in the first coordinate

Normalize the shifts to $0,0,1$. Take six consecutive columns numbered zero through five. Retain both within-column matchings and the bridges from the left of each column to the right of the next. One within-column matching is already the identity. By successive coordinate changes on the remaining coordinates, the same on both sides of each column, make every bridge the identity too. This uses the open chain of columns and triangular translations only.

Write $Y_i$ for the other within-column permutation at column $i$. There is no fixed point by simplicity. A two-cycle would give a four-cycle, so assume every $Y_i$ has all orbits of length at least three. If all six permutations preserve the next coordinate, keep one fiber of it throughout the chain and repeat until at least one of the six shifts is nonzero. Such a coordinate must occur, since on a singleton the orbit condition is impossible. Write $q\ge13$ for this prime, $v_i$ for these shifts, and $k\le h-1$ for the number of coordinates remaining, including the current one.

Any two consecutive columns contain an expanded **U**. Use left vertices in the earlier column, right vertices in the later column and their bridge. The two within-column matchings at each give the rail permutation or its inverse with each edge subdivided once. The subdivision vertices are distinct because each positive arc uses one distinct vertex in the opposite shore of its own column. Thus if some $v_i$ vanishes, take adjacent zero and nonzero shifts and apply **U**. If no shift vanishes and an adjacent pair is allowed by **U**, use it. The weight bound is at most $`4\cdot16^k`$.

For the remaining cases, project to the $q$-coordinate inside the chain. The two shifts at column $i$ are $0,v_i$. We can reverse their order and translate coordinates to change the sign of $v_i$ separately in each column. Indeed after ordering the edges, choose offsets at the two shores so that the first edge and the bridge to the next column both have shift zero. The edges to be given zero shift form a tree. We can also rescale all columns by a common nonzero scalar.

If the six shifts agree up to signs, make them all one. This contains the length-16 plane theta already used above. The replay puts its root in column three and checks that it uses only the six available columns, with all needed translation differences of magnitude below 13.

The final possibility is $q=13$ with both ratios one and five allowed up to sign. Since $`5^2=-1`$ modulo 13, we can take all six shifts in $`\{1,5\}`$. Multiplication by five interchanges the two values up to signs. A nonconstant sequence either has a repeated adjacent value next to a change, or alternates. Thus, up to that interchange, it contains one of

```text
1 1 5       1 5 5       1 5 1 5
```

Each gives a theta of arm length eight by `chains` in the replay. The word letters `a,A` specify the within-column zero and nonzero shifts and `b` the bridge, in the direction appropriate to the current shore.

The chain thetas transfer on the remaining $k-1$ coordinates and again cost at most $`4\cdot16^k`$. This completes the simultaneous induction.

## Group actions and the prime restriction

For a connected three-matching dipole graph, normalize one matching to the identity and take the permutation group generated on one shore by the other two. Call it the monodromy. The group action may have nontrivial point stabilizers.

For a transitive finite $p$-group action, a point stabilizer $H$ has a chain to the whole group with each step normal of index $p$ in the next. This follows by successively taking maximal subgroups containing $H$ in a finite $p$-group. In the set of right cosets, use coordinates for the coarsest quotient first and successively refine by these indices. In any one such refinement, choose representatives $r_i$ for the coarse sites. If an edge label $g$ carries site $i$ to $j$, then $`r_i g r_j^{-1}`$ is in the coarser subgroup. Its image in the cyclic quotient by the finer subgroup acts by addition in the new coordinate. The increment depends only on the edge and the earlier coordinates. Thus the permutations have the required triangular form.

The same proof applies to a nilpotent group by taking the product of the Sylow subgroup chains, since a subgroup of a finite nilpotent group is the product of its intersections with the Sylow subgroups. For a nilpotent group with no odd prime divisor below 13, order the refinements with all index-two steps last. More generally we may append $e$ binary levels to the original tower. If the graph before these levels is simple, lift the dyadic cycle given above. If it has a pair of parallel edges, start with that two-edge circuit. Each binary level preserves the length or doubles it, with a simple lift up to first return. The final graph is simple, so in the latter case a doubling must occur. The bound becomes $`2^e\cdot4\cdot16^h`$ for $h$ large-prime levels. See also [Blair's normal 2-subgroup reduction](https://github.com/derekblair/math-proofs/blob/2c2f0ce368175b123d194751e292f30f6cb5014b/research/erdos-gyarfas/dipole-linear-c3/metabelian-witness/normal-two-transfer/PROOF.md).

The restriction on levels is real for the auxiliary assertion in this proof. For example, with $b=5$ and both rails equal to the same three-cycle, **W** has no dyadic cycle. A rail alone has length three. A simple cycle using rungs must use exactly two, since there are only three. Its weight is ten plus two rail paths each of length one or two, hence lies between twelve and fourteen. This rules out applying the auxiliary assertion unchanged to arbitrary odd primes. It gives no counterexample to the original unweighted conjecture.

## Replay and overlap

Run `python3 -B solvable.py` for the reused lattice charts and `python3 -B towers.py` for the additional tests, with Python 3.12, SymPy 1.12 and assertions enabled. For a theta the three words must have the same endpoint and every vertex other than the identified endpoints must be distinct. A barbell lists the first cycle, the connector starting at its root, and the second cycle starting at the far end. The replay requires the stated vertex disjointness, adjacency and weights. The induction is a written argument.

[Derek Blair and collaborators, PR 155](https://github.com/derekblair/math-proofs/pull/155) give metabelian Schreier dipoles with no large-prime restriction. We use their [smaller-dipole theta transfer](https://github.com/derekblair/math-proofs/blob/2c2f0ce368175b123d194751e292f30f6cb5014b/research/erdos-gyarfas/dipole-linear-c3/metabelian-witness/long-marked-reduction/weak-theta/README.md). Their [wide solvable strip](https://github.com/derekblair/math-proofs/blob/2c2f0ce368175b123d194751e292f30f6cb5014b/research/erdos-gyarfas/dipole-linear-c3/metabelian-witness/wide-solvable-strip/PROOF.md) allows longer derived length with a marked width condition. Their [common-gain digon chain](https://github.com/derekblair/math-proofs/blob/07cd3e281292b9e13387a5982d4298a4bdfb8d5c/research/dossiers/doubled-square-odd-deck/eg-common-gain-long-digon-chain.md) uses equal barbell configurations with three-edge separators, and their [handcuff argument](https://github.com/derekblair/math-proofs/blob/2c2f0ce368175b123d194751e292f30f6cb5014b/research/erdos-gyarfas/dipole-linear-c3/metabelian-witness/long-marked-reduction/weak-theta/HANDCUFF-TRANSFER.md) uses commuting hexagon gains. The step here is to keep the two-rail problem as a second induction assertion with the weights above. The marks may change on every fiber and there is no lower bound on the marked abelianization width.

[InfinitySpeed v3.2](https://doi.org/10.5281/zenodo.25129985) concerns ordered actions in a different Cayley tower setting. The [12 December focused search](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-gyarfas-conjecture/nonabelian-eg03/tower-queries.tsv) extends the [source audit](SOURCES.md). Queries included nilpotent, Schreier, tower, wreath, slit, digon and barbell terms across Zenodo, DataCite, OpenAIRE, Hexagon and GitHub. Some GitHub code queries were rate limited. This is a bounded comparison. No priority, general Schreier theorem or resolution of Erdős 64 is asserted.
