# A quadratic routing core for the marked five-flow comparison

Suppose both ends of a failed mark can host a vacancy. Take a closest pair of such assignments, with $`k`$ positive and $`k`$ negative changes of five in their comparison. All choices of which signs to change and how many copies to send across the mark can be tested on a network with at most

```math
\min\{(5k+4)(5k+3),\;2(5k)(5k-1)\}
```

switchable junctions. Every successful routing on this network lifts to the original comparison. The bound is independent of the size and girth of the cubic graph. The junctions come from the original graph, and each discarded junction pairs up its incoming and outgoing unit copies in one fixed way. The parameter $`k`$ counts changing signs of **one** type. A uniform bound on this parameter for a suitable comparison in a smallest counterexample remains open.

## Keeping all input and output choices on a bounded number of junctions

Consider a finite acyclic directed network of unit wires with $`T`$ inlet ports and $`T`$ outlet ports. Each internal junction has as many incoming as outgoing wires. A routing of a subset of the inlet ports onto a subset of the outlet ports uses every selected port once and each wire at most once. Paths may meet at a junction. The pairing of selected inlet and outlet ports is free.

**Routing lemma.** One can fix the forwarding at all but $`T(T-1)`$ original junctions and preserve routability for every pair of subsets simultaneously.

Fix an arbitrary bijection between the incoming and outgoing wires at every junction. Following these bijections decomposes all wires into $`T`$ directed paths. Label the paths by their inlet ports and read the junctions in topological order. At a junction visited by the labels $`S`$, changing the local bijection permutes those labels. A pair of subsets $`I,O`$ is routable exactly when choices of these permutations send $`I`$ to $`O`$. Indeed any partial routing extends separately at each junction to a bijection between its wires. A fixed forwarding uses the identity on the labels at that junction.

Let $`H_S`$ be the subgroup of $`\mathrm{GL}_T(\mathbb C)`$ acting as an arbitrary invertible matrix on the coordinates $`S`$ and as the identity elsewhere. For equal-sized $`I,O`$, routability is equivalent to the minor with columns $`I`$ and rows $`O`$ being nonzero for some product of the successive local matrices. A routing supplies permutation matrices whose minor is $`\pm1`$. Conversely, iterated Cauchy–Binet applied to a nonzero minor gives a chain of intermediate subsets with nonzero local minors. At each junction their intersection with the complement of $`S`$ must stay fixed, and their two intersections with $`S`$ have equal size. Some permutation at that junction therefore realizes the step. This argument proves existence with a physical choice of permutations even though the algebraic groups allow complex coefficients.

The dimension bound uses the diagonal torus as the initial variety $`X`$. An invertible diagonal factor at the inlet merely multiplies each minor by a nonzero scalar. For each retained junction replace $`X`$ by the Zariski closure of $`H_S X`$ inside $`\mathrm{GL}_T`$. This is the closure of all products through that prefix, since multiplication by any fixed group element is a homeomorphism. The sequence of varieties is nested because $`H_S`$ contains the identity. Each is irreducible, by irreducibility of the torus and of each $`H_S`$ and continuity of multiplication. A strict inclusion raises dimension by at least one. The initial dimension is $`T`$ and the ambient dimension is $`T^2`$.

There is a combinatorial rule for retaining the junctions. Maintain the table of reachable output subsets for each input subset, initially just the identity. At $`S`$, extend each reachable row by all replacements of its intersection with $`S`$ by a subset of $`S`$ of the same size. If the table stays the same, fix the forwarding there. Every later update depends only on the table, so this preserves the final result. If the table grows, some minor changes from identically zero on the current product closure to nonzero on the next one. Retain this junction. Along the retained sequence each step thus raises dimension, proving the bound. Bypassing a discarded junction by the fixed bijection explicitly specifies how to lift each wire of the reduced network.

## Reading the marked load

Use the [two-vacancy comparison](INTERPOLATING-TWO-VACANCIES-TO-COVER-BOTH-ENDS-OF-A-FIVE-FLOW-MARK.md). Its capacities give unit wires, including four parallel wires on the mark from $`v`$ to $`u`$. A closest failed comparison has only its zero and full modular subflows. Its oriented support is acyclic. Indeed, selecting one wire on each edge of a directed circuit would give a nonzero modular subflow using at most one of the four marked wires, hence a proper one. The following constructions also apply to any acyclic comparison with the same physical divergence bounds.

Add five inlet ports at each of the $`k`$ sources and five outlet ports at each of the $`k`$ sinks. Each junction is now balanced. For the first bound, cut the four marked wires. Their tail acquires four additional outlets and their head four additional inlets, giving $`T=5k+4`$. For a signed choice of terminals, select all five ports at each chosen terminal and none of the others. To test load $`q`$ also select the first $`q`$ marked outlets and their $`q`$ matching inlets. Reattaching them gives an integer subflow with that mark load. Conversely every comparison subflow with this load yields the required routing by relabelling the parallel marked copies and decomposing into paths. The native divergence bounds proved in the comparison ensure every modular subflow corresponds to such a choice of terminals. The routing lemma gives the first bound. Unit routes with $`1\le q\le3`$ supply a single signing covering both original endpoints.

For the second bound, leave the four marked wires intact, so there are $`T=5k`$ through paths. In the topological order make a cut immediately after $`v`$ and before $`u`$. All four marked wires cross it with distinct labels, forming a set $`J`$. Labels whose native through path has already ended or has yet to start may be carried by idle wires to the cut. A route from $`I`$ to $`O`$ with load $`q`$ exists exactly when some intermediate subset $`U`$ satisfies

```math
I\longrightarrow U\quad\text{before the cut},\qquad
U\longrightarrow O\quad\text{after the cut},\qquad
|U\cap J|=q.
```

Apply the lemma separately on each side and concatenate at the same labelled subset. This gives the second bound, including the cases $`q=0,4`$. Both constructions preserve all the boundary tests with the same choice of fixed forwardings. For fixed $`k`$ there are consequently only finitely many labelled routing cores, since each is a bounded word in subsets of a fixed label set with finitely many terminal and mark labels. This controls the auxiliary comparison. To apply it to every failed mark one still needs access to both endpoint assignments and control of the changes between them.

The [exact replay](verify_quadratic_routing_core.py) compares the compressed transfers to explicit labelled permutations and compares marked loads on native cubic assignments to modular cycle-space enumeration. Quadratic terminal-size compression in directed acyclic graphs also occurs in the general theory of vertex cut sparsifiers. The proof here specifies fixed physical forwardings and retains the marked load. [He, Li and Wahlström, ESA 2021](https://doi.org/10.4230/LIPIcs.ESA.2021.52).
