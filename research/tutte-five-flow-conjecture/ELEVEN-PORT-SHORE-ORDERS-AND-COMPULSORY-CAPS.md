# Eleven-port shore orders and compulsory caps

Let a smallest cubic five-flow counterexample have no cyclic cut of size at most nine, and take any cyclic eleven-edge cut. A shore with no leaf has at least **109 ordinary vertices**. A shore with a leaf has at least **111**. Consequently each shore's boundary support meets that of every feasible eleven-port cubic cap of order at most **107**, rising to **109** if the removed shore has a leaf. When the retained shore has a leaf, exclude caps containing a component whose terminals are exactly that leaf's two ports. All labels are physical and the two shore orders are lower bounds. [Structure of the eleven-cut shores](UNCROSSING-THE-TWELVE-EDGE-HALL-CUTS.md#closing-both-shores-gives-incompatible-supports-of-at-least-45-types-each).

## Two rational bounds from girth twelve

The minimum graph has girth at least twelve. In a leafless shore all eleven ports have distinct owners, each of ordinary degree two. All other vertices have degree three. If the shore has a leaf, it is the only one and owns two ports. Delete it. Its neighbor had ordinary degree three: otherwise the next edge separates a two-vertex pendant tree, contradicting the classification that every bridge isolates a single leaf. The trimmed core is connected, has minimum degree two, and has ten degree-two vertices, the nine single-port owners and the former neighbor. Both cores inherit girth at least twelve. [Korcsok, Theorem 2.10](https://dspace.cuni.cz/bitstream/handle/20.500.11956/62557/DPTX_2013_2_11320_0_392261_0_148932.pdf?isAllowed=y&sequence=1#page=20).

Write $`n`$ for core order and $`b`$ for the number of degree-two vertices. Choose an oriented edge uniformly, then continue for $`i`$ more steps, uniformly among nonbacktracking choices at each step. The uniform distribution on directed edges is stationary: a directed edge leaving a vertex of degree $`j`$ has $`j-1`$ possible predecessors, each choosing that edge with probability $`1/(j-1)`$. Hence the probability that a branching decision is at a degree-three vertex equals $`p=3(n-b)/(3n-b)`$. Let $`K`$ count those decisions among the $`i`$ steps. Conditional on the initial edge, a particular continuation has probability $`2^{-K}`$. Thus the expected number of continuations of a uniform oriented edge equals $`\mathbb E 2^K`$, and $`\mathbb E K=ip`$. [Alon, Hoory and Linial, stationary nonbacktracking proof of the irregular Moore bound](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf).

For the two orientations of a fixed edge, all endpoints of continuations of lengths zero through five are distinct. Two paths on one side colliding would give a cycle of length at most ten, and a collision across the central edge would give one of length at most eleven. The sum of their counts is at most $`n`$. Taking expectations uses both orientations and the six possible lengths.

For integer $`0\le K\le i`$, use both $`2^K\ge1+K`$ and $`2^K\ge2^i(1-(i-K)/2)`$. The latter is equality for $`i-K=0,1`$ and has nonpositive right side thereafter. Summing the two bounds separately gives

```math
    n\ge 12+\frac{90(n-b)}{3n-b},
    \qquad n\ge 126-\frac{516b}{3n-b}.
```

For an exact integer check, set $`F_b(n)=(n-12)(3n-b)-90(n-b)`$ and $`G_b(n)=(n-126)(3n-b)+516b`$. Both must be nonnegative, and both are convex. The endpoint values in the table exclude the entire integer intervals $`[b,24]`$ and $`[25,e]`$. The number $`n-b`$ of degree-three vertices is even by the degree sum.

| $`b`$ | $`e`$ | $`F_b(b)`$ | $`F_b(24)`$ | $`G_b(25)`$ | $`G_b(e)`$ | Minimum core order from the bounds |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 107 | −22 | −438 | −788 | −214 | 109 |
| 10 | 108 | −40 | −516 | −1,405 | −492 | 110 |

In the second row restore the deleted leaf to get at least 111 vertices in the original shore.

## Which cap tests smaller order forces

Let $`H`$ be the retained shore and $`Q`$ any feasible eleven-port cubic cap. Feasibility means that $`Q`$ admits a nowhere-zero flow for some terminal data. Discard components without terminals, which preserve its support. Every remaining component has at least two terminals by conservation. Direct wires, loops, parallel edges and several components are permitted. Glue $`Q`$ to the connected shore along the eleven labels.

Each nonbridge within either fragment remains on a cycle. A bridge within a cap component must have terminals on both sides, because summing conservation on a terminal-free side would force its value to zero. The connected shore provides an alternative path between the two sides. Each attachment edge also has an alternative route through another terminal of its component and the shore. For a direct wire the two owners are connected in the shore; coincident owners make a loop. Thus the sole possible bridge in the closure is a pendant edge of $`H`$. If it exists, it stays a bridge exactly when no cap component joins one of its leaf's two ports to a port elsewhere. Because every component meets at least two terminals, this exceptional case is exactly a component having just the two leaf ports as terminals. This proves the stated guard for the retained shore.

Under the guard the closure is a connected bridgeless cubic graph. Whenever the number of ordinary cap vertices is smaller than the order of the removed shore, minimality supplies a nowhere-zero five-flow on the closure. Its boundary restriction gives a common projective type of $`H`$ and $`Q`$. An eleven-port cubic cap has odd order by the degree sum, including when it has direct wires. The largest odd orders strictly below 109 and 111 are 107 and 109. These are compulsory overlap tests for actual shores. Whether they suffice to force overlap between the two original shore supports remains open.
