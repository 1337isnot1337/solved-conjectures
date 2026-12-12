# Two thirds of a minimum cyclic cut can be needed to refute a boundary word

For every $`p=6m`$ with $`m\ge2`$ there is a simple cubic graph of girth and cyclic edge connectivity exactly $`p`$, with a marked minimum cyclic cut of size $`p`$ and a balanced word $`b`$ of nonzero currents on it, such that

- every restriction of $`b`$ to at most $`4m-1`$ arbitrarily selected wires extends to a nowhere-zero five-flow of the **whole graph**;
- $`b`$ has a restriction to $`4m`$ consecutive cut positions that cannot extend.

In particular, the complete cut word fails although all its restrictions to fewer than $`2p/3`$ coordinates have actual one-sheet extensions. The witnesses for different restrictions may differ. The graph itself admits a five-flow. Within the family of cycle shores the threshold is exact: any missed balanced word on a $`6m`$-cycle already fails on some $`4m`$ consecutive cut positions. This concerns reconstruction of a prescribed word on a cut. It leaves open the existence of an unrestricted five-flow on every bridgeless graph.

## Restrictions of a cycle boundary

Give each vertex of a $`p`$-cycle one socket and orient the cycle consistently. A balanced word on the sockets can be written $`b_i=s_i-s_{i+1}`$ using cyclically indexed prefix values $`s_i\in\mathbb F_5`$. It has nonzero sockets precisely when adjacent prefix values are different. The word extends over the entire rim exactly when some translate of the prefix values avoids zero.

For a partial prescription, take the runs of consecutive pinned increments. On each run the cycle currents are the indicated prefix values translated by a constant. Its allowable translations are the five field elements excluding the negatives of the prefix values occurring on that run, including both endpoints. Between runs, an unpinned gap of length one forbids equality of the two adjacent endpoint currents. For each translation at one end it forbids just one translation at the other. A gap of length at least two can join any prescribed pair of nonzero endpoints, as the complete graph on the four nonzero currents admits a walk of every length at least two between every pair.

Choose the circular list $`s_i=i\bmod2`$ with its three entries at positions $`0,2m,4m`$ replaced by $`2,3,4`$, respectively. Adjacent entries differ and all five field elements occur. Any run with only one available translation contains four distinct values, including at least two of those three marked sites, and so has at least $`2m`$ pinned increments. An impossible run contains all three marked sites and has length at least $`4m`$. Thus at most $`4m-1`$ pins leave every run possible and at most one run with only one choice.

If a gap of length at least two occurs, the constraints between runs form paths. Choose the singleton translation first in its path if one exists, and assign outward. Each other run has at least two choices and must avoid at most one translation already assigned. If all gaps have length one, the number of runs is the number of unpinned positions, at least $`2m+1`$. Their vertex sets are disjoint. At most three runs touch a marked site, so one run uses just the two ordinary values and has at least three choices. Leave it to the end, assign the resulting path as above and then avoid at most two endpoint conflicts at the last run. With no pins take any proper coloring of the cycle by nonzero currents. Conversely the $`4m`$ increments from site zero to site $`4m`$ visit all five prefix values. They cannot extend.

## The universal upper bound for cycle shores

For a missed balanced word, the prefix walk visits all five field values. Suppose no arc of $`4m`$ consecutive increments visits all five. Its vertices occupy $`4m+1`$ consecutive sites, so each complementary window of $`w=2m-1`$ sites contains *all* occurrences of at least one field value. This must hold for all $`p`$ windows.

Call a value local if some $`w`$-site window contains all its occurrences. For such a value the smallest circular interval containing them has size $`h\le w`$. It is unique because the omitted gap has length greater than half the circle, and at most $`w-h+1`$ windows contain all its occurrences. If at most three values are local, these cover at most $`3w<p`$ windows. If four are local, the union of their four intervals covers at least $`p-4`$ sites: outside them only one value is present, and two adjacent sites cannot have the same value. There are at most four complementary intervals. Hence the total number of covered windows is at most $`4(w+1)-(p-4)<p`$. With five local values their intervals cover all $`p`$ sites and the total is at most $`5(w+1)-p<p`$. This contradiction proves the upper bound for every missed balanced word on such a cycle.

## A physical minimum cut with these responses

Use a connected bipartite cubic fragment $`H`$ on the other shore with $`p`$ sockets, full support on all balanced words, ordinary edge expansion at least a fixed $`h>0`$, ordinary girth greater than $`p/h+2`$ and every two socket owners at ordinary distance greater than $`p/h+2`$. Such fragments are supplied by cutting $`p/2`$ pairwise distant edges from arbitrarily large cubic bipartite expanders and reserving distant correction paths. For fixed $`p`$ the starting girth and all separation bounds can be raised before choosing the graph order. In particular, the former endpoints of the same cut edge have distance at least the starting girth minus one after removal. The expansion estimate and the full-support theorem apply with these increased distances. [Construction, expansion and simultaneous boundary extension](FULL-FIVE-FLOW-BOUNDARY-SUPPORT-OF-NEAR-BIPARTITE-CUBIC-FRAGMENTS.md#a-positive-density-of-freely-prescribed-seam-currents)

Join the $`p`$ sockets of $`H`$ bijectively to the rim. This is simple and cubic, has its rim cycle of length $`p`$, and every cycle using joining edges uses an ordinary path in $`H`$ between distinct socket owners. Hence its girth is $`p`$. The rim cut is cyclic because $`H`$ contains cycles.

For a cut of width less than $`p`$, take the shore whose $`H`$ part $`Y`$ has at most half the vertices of $`H`$. Expansion implies $`|Y|<p/h`$. The ordinary graph induced by $`Y`$ is a forest and each of its components has at most one socket. A cycle on the selected shore could only be the whole rim, because a cycle meeting both banks would require a path in $`Y`$ between two owners. If the whole rim is present and $`Y`$ has $`c`$ components and $`r`$ sockets, the physical cut width is
```math
                   p-r+|\delta_H(Y)|=p+|Y|+2c-2r\ \ge\ p.
```
This includes empty $`Y`$. No cut of width less than $`p`$ is cyclic. Finally every witness on the rim produces a balanced word on all its sockets. Full support of $`H`$ completes it to a physical flow of the whole graph. The unpinned graph therefore admits five-flows, and all claimed projections refer to its actual flows.

The [exact finite check](verify_cycle_projection_threshold.py) enumerates the nonzero rim currents at $`p=12`$, records all projections that extend and finds minimum failed support size eight. The proof above gives the result for unbounded $`p`$.
