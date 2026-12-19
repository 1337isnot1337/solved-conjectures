# Two boundary types at four ports are equivalent to the three-flow conjecture

In a four-port fragment, direct each port outwards and record its nonzero current in the field of three elements. Kirchhoff's law forces two plus signs and two minus signs. Identifying a trace with its simultaneous negative leaves three types, the three partitions of the labels into two pairs of equal signs. The support consists of the types extending to a nowhere-zero flow on all ordinary edges. The cap joins all four ports to a single new vertex. The interior retains only the ordinary vertices and edges.

**Four-port criterion.** The following statements are equivalent.

1. Every four-edge-connected loopless multigraph admits a nowhere-zero three-flow.
2. Every four-port fragment with a four-edge-connected cap supports at least two types.
3. Every four-port fragment with a simple four-edge-connected interior, four distinct port owners and degree five at every vertex counting ports supports at least two types.

If these statements fail, the minimum interior order of a witness to failure of statement 3 equals the minimum order of a counterexample to statement 1.

Kochol’s flow-extension equivalence already implies that, if the conjecture holds, every balanced preorientation at a vertex extends in every four-edge-connected graph whose degrees are four or five. Applied at the cap vertex in statement 3, this gives all three types. The converse below needs just two types at a single four-port interface, and restricts the test to graphs whose interior itself retains four-edge connectivity. It also identifies a linear matching of same-order witnesses in each minimum counterexample. [Kochol, *An Equivalent Version of the 3-Flow Conjecture*](https://doi.org/10.1006/jctb.2001.2054). [Degree-four/five formulation, Theorem 1.3(iv)](https://lijiaao-dm-nk.com/pdf/pub/Jiaao06_4trees3flow_JGT2018.pdf).

## From a missing pair of types to a closed graph

Suppose a fragment in statement 2 supports at most one type. Splice two copies along the ports. For singleton support choose a permutation moving its type to either of the other two. For empty support use any permutation. The two supports then have no type in common. A flow on the splice would give mutually opposite port signs on the two copies and hence a common type. [Earlier fragment-splicing argument](TENSOR-SECTIONS.md).

For a proper nonempty subset of one interior, let $`a`$ count the ordinary edges crossing it and let $`k`$ count the ports it owns. Putting the cap vertex on each possible shore gives $`a+k\ge4`$ and $`a+4-k\ge4`$, so $`a\ge2`$. A cut splitting both interiors therefore has at least four ordinary edges. When it splits precisely one, its size equals that of the cut of the corresponding cap with the cap vertex on the intact copy's side. A cut separating the two intact copies has size four. This proves that statement 1 implies statement 2. Every fragment in statement 3 has a four-edge-connected cap, which gives the next implication.

A fragment in statement 3 with at most one type also has a same-order closure without a flow. Join the two pairs of equal signs of its unique type, or use any pairing when its support is empty. The signs on the ends of an ordinary edge must be opposite. The closure contains the full four-edge-connected interior, and distinct owners exclude loops.

## Opening a matching in a minimum counterexample

Suppose statement 1 fails. Choose a counterexample $`G`$ of minimum order $`n`$, breaking ties by the number of edges. This choice makes $`G`$ simple and five-regular. Choose an inclusion-minimal four-edge-connected spanning subgraph $`J`$. Its degrees are four and five. Hence $`M=E(G)\setminus E(J)`$ is a matching whose endpoints are precisely the degree-four vertices of $`J`$. Cai's bound for minimally four-edge-connected finite simple graphs gives
$`2|M|\ge(n+13)/4`$. In particular $`|M|\ge\lceil(n+13)/8\rceil\ge3`$, since $`n\ge6`$. All edges of this matching can be deleted simultaneously while preserving four-edge connectivity. [Simple quintic minimum](REMOTE-WALLS-IN-A-MINIMUM-OBSTRUCTION.md#choosing-the-minimum-graph). [Cai, *The Number of Vertices of Degree k in a Minimally k-Edge-Connected Graph*](https://www.sciencedirect.com/science/article/pii/S0095895683710397).

Open any two matching edges, leaving one port at each of their four endpoints. The interior still contains $`J`$. Two of the three types have opposite signs across both opened edges. Either would close to a nowhere-zero flow of $`G`$. Only the type grouping the two ends of each old edge together can remain. This disproves statement 3 and supplies the reverse order inequality. In particular, any fixed pair from this matching suffices, without searching among cuts.

The tie-break gives additional information simultaneously for every subset of the matching. For each nonempty $`S\subseteq M`$, the graph $`G-S`$ contains $`J`$, has the same order, and has fewer edges. Consequently it has a nowhere-zero three-flow. Extending by zero gives a circulation on $`G`$ with exact zero set $`S`$. All $`2^{|M|}-1`$ nonempty subsets occur, whereas the empty set cannot occur. For each selected pair the ordinary interior and each of its two one-edge partial reclosures therefore already have nowhere-zero three-flows.

[Three-vertex-connected simple quintic interiors realize all supports](THREE-VERTEX-CONNECTED-QUINTIC-REALIZATION-OF-EVERY-BOUNDARY-SUPPORT.md), including empty support at four ports. The unresolved assertion is the existence of two types under the four-edge-connectivity hypothesis of statement 3.
