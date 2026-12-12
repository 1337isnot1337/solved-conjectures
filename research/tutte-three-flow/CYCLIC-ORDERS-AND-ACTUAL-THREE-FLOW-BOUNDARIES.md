# Ternary boundary orientations from cyclic orders of the odd and prescribed vertices

Let $`H`$ be a connected finite multigraph. Let $`T`$ contain every vertex of odd degree and every vertex prescribed a nonzero ternary divergence. Give $`T`$ a cyclic order. A **cross** consists of two vertex-disjoint paths joining $`a`$ to $`c`$ and $`b`$ to $`d`$, for four different terminals in cyclic order $`a,b,c,d`$. The formulation in terms of connected shores below allows additional terminals on the paths.

* **Every balanced ternary prescription on $`T`$ is attained** if there is no cross and every bond separating terminals has width at least four. The orientation conserves as an integer at every vertex outside $`T`$. The bound four is sharp already for a simple planar graph with the terminals on one face.
* **A bridgeless graph has a nowhere-zero three-flow** if its odd vertices have a cross-free cyclic order. All even-degree vertices can be kept integer-balanced. Both assertions apply at arbitrary treewidth. In a plane graph the indicated sites may all lie on one face, with arbitrarily many vertices elsewhere.

These are statements about the divergence at a physical vertex. To use specified directions on individual external incidences, first subtract their actual currents at their owners and apply the conditions to the remaining graph and its degrees. For disconnected graphs work in each component with a prescription summing to zero there.

## Rounding the cumulative divergence

Write $`z_v\in\mathbb F_3`$ for the target and $`v_1,\ldots,v_t`$ for the terminal order starting anywhere. Choose $`a_i\in\mathbb Z/6`$ with

```math
            a_i\equiv z_{v_i}\pmod3,\qquad
            a_i\equiv \deg_H(v_i)\pmod2.                            \tag{CO1}
```

These residues sum to zero modulo six by balance and the handshaking identity. In any fixed window of six consecutive integers let $`P_i`$ be the representative of the prefix sum through $`i`$, with $`P_t=P_0`$. Set $`d(v_i)=P_i-P_{i-1}`$ and set $`d=0`$ off $`T`$. The resulting integer divergences have the required parity, sum and residues. Every cyclic interval has total divergence equal to the difference of its endpoint prefix values, including an interval that wraps around the start. Its absolute value is at most $`w=\max_i P_i-\min_i P_i\le5`$. One may choose the best of the six windows modulo translation by six. For zero demand choose just the odd vertices in order. Their prefix residues alternate between zero and three; the divergences are alternately $`+3,-3`$, and $`w=3`$. An empty set of odd vertices has an Euler orientation.

For any $`S\subseteq V(H)`$ let $`r(S)`$ count the runs of $`S\cap T`$ around the terminal circle when both shores meet $`T`$, and set it to zero otherwise. The other shore has the same number of runs. Thus $`|d(S)|\le w r(S)`$.

An orientation with the integer divergences $`d`$ exists exactly when $`|d(S)|\le|\partial S|`$ for all shores. Indeed the desired outdegrees $`(\deg(v)+d(v))/2`$ are integral, sum to $`|E(H)|`$, and the cut inequalities say every vertex subset has enough total outdegree to supply a tail for each internal edge. A matching assigning the edge tails realizes these outdegrees. Loops may be set independently. It suffices to test **bonds**, meaning that both induced shores are connected. If $`d(S)>|\partial S|`$ some connected component of $`S`$ still violates that inequality. On its complement some component violates the reverse inequality. This latter component has connected complement since all the other components attach to the first connected shore. [Hakimi's prescribed-degree orientation theorem](https://doi.org/10.1016/0016-0032(65)90340-6).

Consequently these particular integer lifts supply an actual orientation unless a physical bond of width $`c`$ satisfies

```math
              c+2\le |d(S)|\le w r(S).                              \tag{CO2}
```

The two-unit gap uses $`d(S)\equiv|\partial S|\pmod2`$. In particular $`c\ge5r(S)-1`$ on every terminal-separating bond suffices for every target. For the zero target it suffices that $`c\ge3r(S)-1`$ in the order of the odd vertices. These are sufficient conditions for an actual flow, independent of any assumed initial witness.

## Two disjoint physical trees and contraction in a minimum graph

From a bond with $`r`$ runs, choose one terminal in each of the $`2r`$ successive runs on the two sides. Trees in the two disjoint shores join the alternating sets of $`r`$ terminals. Conversely two disjoint connected subgraphs spanning alternating sets can be grown to the two shores of a bond: contract each connected subgraph, take a spanning tree, and cut one edge on the path between their images. Thus an order has no cross precisely when every terminal-separating bond has one run. Formula (CO2) gives the two assertions in the introduction.

A missing target forces this physical tree obstruction for **every** ordering and every choice of prefix window. For a fixed ordering at most six failed integer orientations have to be tested by matching, each yielding a bond. When testing for a zero in a quintic graph the two alternating choices are reversals. Success for some order is then also necessary: order the positive and negative vertices alternately in any modulo-three orientation. Failure for a single order only rejects that bisection.

Apply the full-support theorem to a connected subgraph with all exterior incidences attached at marked vertices, including as additional marks its internal odd-degree vertices. In a graph obtained by contracting this subgraph to one vertex, the exterior of any flow prescribes a balanced tuple at the original attachment sites. Set the additional demands to zero. The theorem supplies the required orientation inside the original subgraph and hence lifts the exterior assignment. Contraction preserves four-edge connectivity of a host when at least two vertices remain. If the whole host contracts, its loop assignments induce balanced exterior demands by the same argument. A globally vertex-minimum four-edge-connected counterexample can therefore contain no such reducible subgraph on two or more vertices.

For a further restriction choose a cyclic order of all vertices in which every global minimum edge cut is an interval, and restrict it to the odd vertices. Such an order follows from the cactus representation of minimum cuts; the circular-order formulation is stated by Benczúr and Goemans. In a hypothetical four-edge-connected counterexample every minimum bond is safe for the alternating assignment. A failed bond in this order has width at least five and has at least three odd sites on **each** of two disjoint trees, alternating around the order: two runs only allow an even imbalance up to six, or an odd imbalance up to three. This cut is strictly wider than the global minimum even when that minimum exceeds four. [Benczúr and Goemans on the circular ordering of minimum cuts](https://math.mit.edu/~goemans/PAPERS/BenczurGoemans-2008-PolygonRepresentation.pdf#page=1).

## Several disk faces on a surface

Suppose the marked sites are assigned to faces of an embedding on a closed surface of Euler genus $`g`$. Use distinct disk faces, choosing one boundary occurrence per marked vertex of its assigned face. On each face use the cyclic order of those occurrences. Assume the target and degree parities sum to zero modulo three and two, respectively, on **each** group. We can then use (CO1) independently on each face, with a window span at most $`w=5`$. For zero demand an even number of odd sites on each face gives $`w=3`$.

Fix a bond and omit faces having all their marked sites on one shore; they contribute zero to $`d(S)`$. Let $`k`$ faces remain and let $`R`$ be the sum of their run counts. If $`k>0`$, then

```math
                             R\le k+g.                              \tag{CO3}
```

Choose alternating sites from the runs in each split face. In each gap between consecutive chosen occurrences put an auxiliary vertex near the boundary and join it to the two end sites within that face. Join all the gap vertices of this face to a new center in its interior. This drawing uses separate arcs on the two sides of every chosen boundary occurrence; it also works if the boundary walk repeats an unchosen vertex. Contract a tree in each of the two connected physical shores joining its chosen sites. Keeping only the drawn edges gives a simple connected bipartite graph with $`2+k+2R`$ vertices and $`6R`$ edges: every gap vertex meets the two shore images and one face center. Its embedding satisfies the bipartite Euler bound $`|E|\le 2|V|-4+2g`$, giving (CO3). With one face the displayed minor is $`K_{3,2R}`$. The auxiliary edges are used to bound the interlacing in the given embedding.

Hence it suffices that every physical bond splitting $`k>0`$ of the assigned faces has width at least $`w(k+g)-1`$. This is a condition just on the separating bonds. For example in the plane an arbitrary number of boundary terminals on one face have full support at terminal connectivity four; the graph may have smaller cuts away from the terminals. With zero demand on a single face in the projective plane every bond has at most two runs, so the alternating lift succeeds precisely when it passes the even bonds of width two or four and any bridges. A successful lift keeps all other vertices integer-balanced. The earlier [prescriptions at a vertex in the projective plane](FOUR-PORT-EXTENSION-IN-THE-PROJECTIVE-PLANE.md) concern a different, edge-labeled boundary.

## Sharpness for other odd moduli

The same proof constructs orientations for any odd modulus $`q\ge3`$, assigning unit current to each directed edge. Replace six in (CO1) by $`2q`$ and three by $`q`$. Every balanced target extends in a cross-free order at terminal-separating width $`2q-2`$, since the prefix span is at most $`2q-1`$. For zero target use the order of the odd vertices and width $`q-1`$. The cut test with the actual number of runs and the surface bound (CO3) apply verbatim.

Both bounds are sharp for unit-current orientations. At modulus three the following plane example is simple, with a six-cycle surrounding a triangle. For arbitrary targets take an outer cycle of length $`2q`$ and an inner cycle of length $`q`$, with $`q-2`$ parallel copies of each cycle edge. Give every inner site one spoke to each vertex of its consecutive rim pair. Splitting one cycle costs at least $`2(q-2)`$ cycle edges and a spoke. Splitting both costs at least $`4(q-2)`$, and separating the entire layers costs $`2q`$. A rim singleton attains width $`2q-3`$. An all-$`+1`$ demand on the rim forces integer divergence one at these odd-degree sites and zero at all even-degree inner sites of degree $`2q-2`$. For zero demand, two vertices joined by $`q-2`$ parallel edges admit no orientation with divergence divisible by $`q`$.

The [finite verifier](verify_cyclic_terminal_rounding.py) compares the integer lifts, bond certificates and modular support against physical orientations. The arguments leave open a zero on unrestricted four-edge-connected graphs whose odd sites have no order meeting the bond test.
