# Rooted minors preserving the three-flow boundary tensor at bounded treewidth

Let $`T`$ be $`t`$ distinct labeled vertices of a finite undirected multigraph $`H`$. On each physical edge choose a nonzero ternary current, conserve at vertices outside $`T`$, and record the divergence at $`T`$. Fix integer thresholds $`L,\kappa\ge1`$. A rooted minor here keeps every terminal as a singleton branch set. Edges incident with terminals may be deleted.

**If $`\mathop{\mathrm{tw}}(H-T)\le w`$, then $`H`$ has a rooted minor of explicitly bounded order, depending only on $`t,w,L,\kappa`$, which preserves every boundary multiplicity truncated at $`L`$ and every cut minimum truncated at $`\kappa`$.** This includes cuts with all terminals on one side. In every exterior glued at $`T`$, the original and reduced graphs have the same truncated flow counts and the same answer to $`\kappa`$-edge connectivity. With $`L=1`$ this preserves the full support. If the **whole** graph has treewidth at most $`w`$, the order bound is linear in $`t+1`$, with constant depending only on $`w,L,\kappa`$.

The [whole-piece reduction](FEW-TERMINAL-PIECES-PRESERVE-ALL-THREE-FLOW-RESPONSES.md) bounds the number of components to keep at a separator. Here deletions and contractions take place *inside* the components. Finite-state replacement and linked decompositions have a history in the construction of bounded representatives and minor obstructions. We give the boundary data, the physical paths realizing the replacement and an explicit bound for this tensor. [Jansen and Wulms on protrusion replacement](https://doi.org/10.1016/j.dam.2019.02.024). [Lagergren on obstructions and intertwines](https://www.sciencedirect.com/science/article/pii/S0095895697917883).

## What must agree at an interface

For an ordered interface $`A`$ of size $`a`$ store the following two tables.

* At each $`b\in\mathbb F_3^A`$ store $`\min(L,N_H(b))`$, where $`N_H(b)`$ counts physical assignments, with one reference orientation per edge.
* For $`D\subseteq A`$ and two bits $`i,j`$, minimize the width of $`\partial X`$ over $`X\cap A=D`$ subject to $`i`$ indicating that $`X`$ is nonempty and $`j`$ indicating that $`V(H)\setminus X`$ is nonempty. Set an infeasible entry to $`\infty`$ and truncate feasible costs at $`\kappa`$.

There are at most

```math
 S_a=(L+1)^{3^a}(\kappa+2)^{4\cdot2^a}                         \tag{LM1}
```

labeled pairs of tables. Gluing edge-disjoint graphs on $`A`$ convolves the counts over compatible divergences. The map $`x\mapsto\min(L,x)`$ commutes with nonnegative addition and multiplication followed by truncation. For cuts choose the same $`D`$, add costs and take the Boolean OR of each pair of nonempty-side flags. Forgetting a flow terminal imposes zero divergence there. Forgetting a cut terminal minimizes over its side. Consequently equality of tables persists after every gluing and forgetting operation. In particular one can fix the *actual* exterior edge assignment and recover an assignment on the original interior whenever its replacement admits one. Recovery uses a compatible entry in the original table.

## Contracting paths through a region with the same boundary data at both ends

Use a lean decomposition of the underlying simple graph of $`H-T`$ of width at most $`w`$. It exists by Theorem 3 of Bellenbaum and Diestel. For equal-size sets in two bags, leanness gives disjoint linking paths unless some edge along their tree path has a smaller adhesion (intersection of the two bags). Root the decomposition and make it binary by replacing each branching node with a tree of copies of its bag. Leanness persists: the old path between the corresponding bags still supplies the same linkage or an old smaller adhesion. [Bellenbaum and Diestel, property (T4′) and Theorem 3](https://www.math.uni-hamburg.de/home/diestel/papers/LeanTDs.pdf#page=3).

Include $`T`$ in each bag for the boundary table, while computing all linkages in $`H-T`$. Assign each physical edge to one bag containing its ends. For a tree edge, its descendant piece contains all vertices appearing below that edge, all of $`T`$, and exactly the physical edges assigned below it. Its interface is $`T`$ plus the ordinary adhesion. It meets the remaining graph just in this interface, with isolated boundary vertices included where necessary.

Consider a stretch of one root-to-leaf path whose ordinary adhesions all have size at least $`k`$. Consider the positions of size exactly $`k`$. Between consecutive such positions there are $`k`$ vertex-disjoint ordinary paths joining their adhesions, by applying leanness to the two bags facing the intervening region. Each shared boundary vertex consumes a trivial path. Since every endpoint is used, no other path has a boundary vertex in its interior. The adhesion separates the descendants from the exterior, so each nontrivial path stays between the two adhesions and uses edges assigned to that region. These linkages concatenate through the successive regions. They give a coherent numbering on every size-$`k`$ adhesion of this stretch, fixing the independent labels of $`T`$.

Suppose two of these positions have identical tables under this numbering. Keep the exterior of the upper position and the descendant piece of the lower one. In the intervening region keep only the linking paths, contract them, and delete unused vertices and edges. This realizes the prescribed bijection as a minor without touching any terminal of $`T`$. The surviving graph is precisely the exterior glued to the lower piece, so its full pair of tables at $`T`$ is unchanged. If the two descendant pieces have different numbers of vertices strictly inside their interfaces, the minor has strictly fewer vertices. This also covers $`k=0`$, where the linkage is empty.

## An explicit order bound

Apply this reasoning to a rooted minor of least order among those with the original tables. Its interior still has treewidth at most $`w`$. Give each ordinary vertex to its topmost bag. The weight of a subtree is the number of vertices given to it. On each descendant side this equals the number strictly inside its interface. Weights decrease weakly down a branch.

On any stretch with all adhesion sizes at least $`k`$, the size-$`k`$ positions have at most $`S_{t+k}`$ distinct weights. Otherwise two positions with different weights have the same numbered tables, contrary to minimality. Define

```math
 h_{w+2}=0,\qquad
 h_k=(S_{t+k}+1)(h_{k+1}+2)\quad(k=w+1,\ldots,0).              \tag{LM2}
```

There are at most $`h_k`$ strict decreases between consecutive weights on the stretch. Indeed the prefix and suffix around the size-$`k`$ positions each have at most $`h_{k+1}+1`$ decreases, counting their connection to a size-$`k`$ position. Between two consecutive such positions of equal weight there is no decrease. At most $`S_{t+k}-1`$ intervening intervals have different endpoint weights, and each of those has at most $`h_{k+1}+2`$ decreases. If there are no size-$`k`$ positions, use the bound at the next level.

Delete zero-weight subtrees and suppress nodes that own no vertex and have only one positive child. On a surviving root-to-leaf branch every parent owns a vertex or has two positive children, so its subtree weight strictly exceeds its child's. Including the original root adds at most one extra decrease to those counted by $`h_0`$. Each node owns at most $`w+1`$ vertices. A convenient bound on the order, also allowing an empty ordinary interior, is therefore

```math
                  B(t,w,L,\kappa)=t+(w+1)2^{h_0+3}.               \tag{LM3}
```

There is also an edge bound. At most $`\lceil\log_2 L\rceil`$ loops need remain in total, since each independently doubles every flow count. On $`p`$ parallel edges between two different vertices the multiplicities of the three residues are $`(2^p+2(-1)^p)/3`$ at zero and $`(2^p-(-1)^p)/3`$ at each other residue, by convolution with the two signs. Keep at most $`K=\max(\kappa,\lceil\log_2(3L+2)\rceil)`$ parallel copies of each pair. A shortened bundle still has at least $`L`$ assignments for every residue, and any cut splitting its endpoints still costs at least $`\kappa`$. Together these give at most $`K\binom{B}{2}+\lceil\log_2 L\rceil`$ edges. The bound is computable. A finite construction may search all rooted minors of the given graph and check their two tables; alternatively, an overweight decomposition supplies the explicit path contractions above.

## Linear order with arbitrarily many labels on a bounded-width graph

Suppose $`\mathop{\mathrm{tw}}(H)\le w`$ and $`t\ge1`$. In a width-$`w`$ decomposition choose a home bag for each terminal. Mark these nodes and every branch node of the smallest subtree containing them. There are $`s\le2t`$ marked nodes. Keep all vertices and assigned edges of the marked bags. Each component of the remaining decomposition tree touches one or two marked nodes. A component with three would contain an unmarked branch of the spanning subtree. Combine all components that touch just the same single marked node into one region. The regions touching two marked nodes are disjoint corridors in a tree, at most $`s-1`$ in number. There are fewer than $`2s`$ regions in total.

Give each region the adjacent marked bags as its interface, including their vertices as isolated whenever necessary. The running-intersection axiom puts every shared physical vertex and every terminal occurring in the region on this interface. The edges assigned to it form its own graph, whose interior has treewidth at most $`w`$. Its interface has at most $`2(w+1)`$ vertices. Apply (LM3) independently inside each region. The minor operations keep the whole interface pointwise, so the resulting graphs sew into a single actual rooted minor. Table equality is valid for this simultaneous replacement. One resulting order bound is

```math
        2t(w+1)+4t\, B(2(w+1),w,L,\kappa).                         \tag{LM4}
```

The $`t=0`$ bound is (LM3). Even for bounded width, allowing contractions matters. A chain of four-edge parallel bundles between two designated end vertices is four-edge-connected, but every connected subgraph containing both end vertices must contain the entire chain.

## Unrestricted width and the minimum graph

There is also a width-free **existence** bound. After shortening bundles and removing surplus loops as above, pass to a subsequence with the same edges and loop counts on $`T`$. On the ordinary simple graph label each vertex by its loop count and its vector of edge multiplicities to the ordered terminals, and each ordinary edge by its multiplicity. These labels belong to finite alphabets. The vertex- and edge-labeled graph minor theorem gives a comparable pair in every infinite sequence. Its ordinary branch sets avoid $`T`$, and the matching vertex labels supply the requisite terminal edges and loops in those branch sets. Matching edge labels supply every required ordinary parallel copy. Reattach $`T`$ pointwise. Hence, in each family of graphs with one fixed pair of tables, the minor-minimal graphs form a finite set up to labeled isomorphism. There are finitely many pairs of tables. This gives a bounded rooted minor for every graph with fixed $`t,L,\kappa`$, without an explicit width-free bound or a stopping test for listing the complete family. [Robertson and Seymour, *Graph minors XXIII*, labeled minor corollary](https://collaborate.princeton.edu/en/publications/graph-minors-xxiii-nash-williams-immersion-conjecture/).

In a counterexample of minimum order among all four-edge-connected multigraphs, any fragment meeting its exterior only on $`t`$ labeled vertices has order at most $`B(t,w,1,4)`$ if its interior has treewidth at most $`w`$. Otherwise its replacement preserves four-edge connectivity and the absence of a zero trace, while lowering the order of the actual closed graph. If the fragment itself has width at most $`w`$, (LM4) bounds its order linearly in the attachment size. The earlier [remote-wall theorem](REMOTE-WALLS-IN-A-MINIMUM-OBSTRUCTION.md) already bounded the order of a quintic minimum of bounded treewidth. The present replacement applies inside individual pieces, irrespective of the degree bound or treewidth of the exterior, and gives a finite test at each stipulated width. A zero trace in the unrestricted four-edge-connected class remains open.

The regression compares direct physical flow and cut enumeration on 3,072 joins and boundary restrictions, checks 896 linkage contractions with test exteriors (including a shared adhesion vertex), and checks 2,922 cases of parallel-bundle saturation. [Executable checks](verify_linked_terminal_minors.py).
