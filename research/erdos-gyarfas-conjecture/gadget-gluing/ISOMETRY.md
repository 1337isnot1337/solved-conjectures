# Why the exterior in a terminal-path substitution matters

**Research obstruction, 12 December 2026.** This addresses [a gap test in the Erdős #64 work](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7661499401). It supplies no minimum-degree-three counterexample to the conjecture. See [sources](SOURCES.md) and [checks](isometry.py). No independent review or formal verification.

## The two questions

For distinct terminals $`s,t`$ let the spectrum be the set of lengths of simple $`s,t`$ paths in a connected finite simple graph. A gap is the difference of consecutive distinct entries. A cycle is isometric if the graph distance of each pair of its vertices equals their shorter cyclic distance. Let $`I`$ be the maximum length of a cycle isometric in the whole graph.

[EvanDashRust’s ReturnGapLens](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/ReturnGapLens.md) gives a path-substitution argument for missing lengths. When one arc of a cycle is substituted for the other in a simple terminal path, the common prefix and suffix have to stay disjoint from the replacement. The cycle in that argument is isometric **after deleting the common exterior off it**. That qualification is essential.

The [small atlas test](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/return_gap_atlas.py) also tests two stronger possibilities, without asserting either as a theorem.

1. Can all simple terminal paths be connected by substitutions using only globally isometric cycles?
2. Is every gap at most $`I-2`$?

An affirmative first answer would imply the second since each substituted arc has positive length. Both answers are negative. In fact the gap divided by $`I`$ is unbounded even in 2-connected bipartite graphs avoiding all dyadic cycles, if degree-two sites are allowed. The first obstruction persists in cubic bipartite graphs of arbitrarily large girth. The second also occurs in cubic graphs, with a different example containing squares.

## A supply of cores

For any integer $`g\ge4`$ and all sufficiently large even $`n`$, there exist two Hamilton cycles on a common set of $`n`$ vertices whose union is simple bipartite of girth at least $`g`$.

Fix the bipartition into equal parts and one red Hamilton cycle. Start with any blue Hamilton cycle on those parts, temporarily allowing parallel edges and counting two parallel edges as a cycle of length two. If the current girth $`j`$ is less than $`g`$, choose an oriented blue edge $`ab`$ on a shortest cycle. Orient the blue cycle accordingly. There is a blue edge $`cd`$ in this orientation with $`c`$ opposite in color class to $`a`$, with both its ends at distance at least $`g`$ from both $`a,b`$. Indeed half the blue edges have the required starting class, and the radius $`g`$ neighborhoods have bounded size depending only on $`g`$ by maximum degree four.

Replace these two edges by $`ac,bd`$, reversing the intervening blue segment. This keeps a bipartite Hamilton cycle. A cycle using just one new edge has length greater than $`j`$ by distance. One using both either has two old cross paths between the distant pairs, or has old paths joining $`a,b`$ and $`c,d`$, each of length at least $`j-1`$ by the old girth. In either case it is longer than $`j`$. Thus the number of shortest cycles drops without creating shorter ones. Repetition gives the claim. The switch is included to keep the construction self-contained.

## Unbounded numerical gap with no dyadic cycle

Take such a core on $`n=2^p+2`$ vertices. Delete one blue edge, leaving a spanning blue path. Replace each red edge by a path of length $`D+1`$ with private interior, where $`D>n+3`$ is a power of two. Retain the unit blue edges. The resulting graph $`X`$ is bipartite since the replacement lengths are odd. It is 2-connected since the expanded red cycle is spanning. It has degree two at the subdivision sites, three at the ends of the blue path and four at the other original vertices.

Every simple cycle projects to a simple cycle using $`a\ge1`$ red edges and $`b\le n`$ total edges of the core. Its physical length is $`aD+b`$, larger than $`D`$ and not divisible by $`D`$. Thus $`X`$ has no power-of-two cycle.

A cycle using at least two expanded red edges is not isometric. The ends of any one such red path are at cyclic distance $`D+1`$, but the blue path joins them at cost at most $`n-1`$. The cycle of one red path and the blue path between its ends is isometric. Indeed, when computing distances between its vertices, any other red passage can be shortened by the blue path. The resulting graph of blue edges and the one red path is unicyclic. Consequently

```math
I\le D+n.
```

Take $`s,t`$ to be the ends of one original red edge. The rest of the red cycle gives a simple path $`P`$ of length $`(n-1)(D+1)`$. Any other simple terminal path $`Q`$ projects to a different simple path on the core, since terminal paths must traverse any used subdivision in full. If $`Q`$ omits $`r`$ of the original edges of $`P`$, it uses at most $`r`$ new core edges. The nonempty symmetric difference of the two projected paths is even and contains a cycle, so $`2r\ge g`$. The physical length lost is at least $`rD`$. This proves that $`P`$ is the unique longest path and that the final gap is at least

```math
gD/2>(g/4)I.
```

In particular $`P`$ has no first move using a globally isometric cycle.

**A missed dyadic on gluing.** Add a private return of length $`c=1`$ or $`3`$ between $`s,t`$. Choose $`c`$ so the one cycle made of the return and blue edges is not dyadic. The blue distance is at least $`g-1`$, and two even numbers at least four differing by two cannot both be powers of two. Every cycle using a red passage still has length $`aD+b`$ with $`a\ge1`$ and $`1\le b\le n+3\lt D`$. The joined graph is therefore still dyadic-free. Moreover

```math
|Q|+c\le (n-1)(D+1)-2D+3\lt(n-2)D\lt |P|+c
```

for every other terminal path, where path lengths count edges. The missing value $`(n-2)D`$ is a power of two. The internal vertices of the long red passages still have degree two.

**A tradeoff with minimum degree.** If only the gap question is at issue, keep $`X`$ and raise every bivalent site to degree three by adding one edge to its own fresh cubic bipartite graph of girth at least $`g`$ and order $`w`$ a power of two. For the latter take a red Hamilton cycle and every second blue edge in the core construction. Choose $`D>w`$. The new edges are bridges. They do not change the terminal spectrum and every extra cycle has length at most $`w`$. Thus the unbounded ratio also holds in connected bipartite graphs of minimum degree three and maximum degree four, with arbitrarily large girth. These examples have cut vertices and contain the added Hamilton cycles of dyadic length.

## A cubic graph violating the numerical bound

Use a six-vertex core with vertices in order $`s,u,v,w,z,t`$. The edges $`su,uv,wz,zt`$ are to be replaced. The remaining unit edges form the path $`z,s,w,v,t,u`$. For each replacement use $`r\ge4`$ disjoint copies of a diamond, the complete graph on four vertices minus an edge. Join the two bivalent vertices of each copy to the preceding and following pieces by one edge each, starting and ending at the core vertices. Each chain has possible lengths $`3r+1`$ through $`4r+1`$. The result is cubic and 2-connected. The core cycle $`s,u,v,t,z,w,s`$ uses every replaced edge and expands to a Hamilton cycle by taking three internal edges in each diamond.

A simple $`s,t`$ path either follows the displayed six-vertex order with all four chains, or uses at most two chains and at most three unit edges. To check this, a start through $`u`$ can end immediately through $`t`$, continue through $`v,t`$, or complete the full order. The remaining routes end through $`z,t`$ or use $`w,v`$ followed by $`t`$ or $`u,t`$. Thus the gap between the two groups is exactly

```math
(4(3r+1)+1)-(2(4r+1)+3)=4r .
```

Both extremes occur, the latter from $`s,z,w,v,u,t`$. A globally isometric cycle cannot use two chains by the short core path. One using just one chain must traverse it by a shortest passage and return by at most four unit edges. Cycles within one diamond have length at most four. Hence $`I\le 3r+5`$ and $`4r>I-2`$. These graphs contain four-cycles.

## Arbitrary girth in the cubic path-substitution obstruction

Take a cubic bipartite Hamiltonian graph of girth at least $`g`$, for instance a red Hamilton cycle and every second edge of the blue cycle from the core construction. Call its order $`n`$. Delete one edge of the red cycle, leaving a path in each of $`m=2k^2+1`$ copies, indexed modulo $`m`$, for $`k\ge10`$. Join the end of each path to the start of the next, forming a spanning cycle. For each remaining matching edge orient it once on the base. Join every copy of its tail to the copy of its head $`k^2-k`$ positions ahead.

This is a graph cover, so the new cubic bipartite graph has girth at least $`g`$. A projected simple cycle is a closed nonbacktracking walk and contains a cycle. The spanning cycle ensures 2-connectivity.

The diameter is at most $`4kn`$. Use one fixed oriented matching edge. Starting at its head, traversing backwards and walking to the head position costs at most $`n`$. Twice gives a net forward change of $`2k+1`$ copies modulo $`m`$. Moving forward by one copy at the same position costs $`n`$ along the spanning cycle. Every shift from zero through $`2k^2`$ is a sum of at most $`k-1`$ large steps and at most $`2k`$ unit steps. Including the initial and final walks of at most $`n-1`$ each gives the bound.

Remove the last joining edge from the spanning cycle **only when choosing the terminal path**, leaving the graph unchanged. This Hamilton path can initially be rerouted only by an unused edge, since a new interior vertex is unavailable. The omitted joining edge yields the whole spanning cycle. Every matching edge spans at least $`(k^2-k-1)n+1`$ path edges. Each resulting cycle has length greater than twice the diameter plus one, so none is isometric. The terminal path is isolated even though the terminals themselves are adjacent. This last construction only concerns substitution connectivity.

## Reproducible checks

Run `python3 isometry.py` with Python 3.12 or later and NetworkX 3.7. For a finite example use two copies of the integers modulo five as parts. Put a red edge from each index to offsets zero and one in the other part, and blue edges to offsets two and three. In the script the two colors are traced as Hamilton cycles. Take the subdivision parameter 16.

- Before gluing there are 155 simple terminal paths. The final two lengths are 121 and 153. Direct all-pairs distance tests on every simple cycle give maximum isometric length 24.
- The three-edge return straddles 128. The joined graph is 2-connected and bipartite on 172 vertices, with 162 bivalent vertices. All 510 simple cycles give 32 distinct lengths and none is dyadic.
- A second core uses offsets zero and one, three and seven, modulo seventeen. The script verifies girth six and the inequalities for a unit return and missing target 2048, without enumerating the larger graph.
- For six diamonds per chain, composing the four chains from the complete simple path menus of individual diamonds and the six-vertex core yields a largest gap of 24. The actual graph on 102 vertices passes the cubic and 2-connectivity checks.
- The cyclic construction on 2,814 vertices starts with a girth-six base of order fourteen and uses parameter ten. The neighbor maps verify the covering property. The measured eccentricity at vertex zero is 30, so the diameter is at most 60. The shortest available first substitution cycle has length 1,256.
