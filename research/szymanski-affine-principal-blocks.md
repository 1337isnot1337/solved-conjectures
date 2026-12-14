# Szymanski's conjecture: principal-block routing for affine permutations

**Scope:** arc-disjoint shortest routes for the unbounded family of invertible symmetric affine maps and a reduction of the general affine case to two cyclic word maps in each dimension. This does not settle general permutations or the remaining affine cases. Direct written self-audit only; no independent review, formal verification, or priority claim.

Work in the bidirected cube with vertex set the vectors over F2. A linear-complement permutation is an affine map x to Ax+b for A invertible. Arc-disjoint means no directed physical arc is used by two routes, regardless of step or time. In the shortest version each route has length equal to its source-target Hamming distance.

## A principal-block composition theorem

Select the same nonempty coordinate set in the row and column indices and put the affine equations in block form:

```math
y_P = P x_P+B x_R+b_P,\qquad
y_R=C x_P+D x_R+b_R,
```

where P is the selected principal block and is invertible. In this display the subscript P refers to the selected coordinates; the same letter on the right is their matrix block. The Schur complement S=D−CP^{-1}B is invertible, by block elimination of the full invertible matrix.

Suppose each affine map with linear part P, and each affine map with linear part S, can be routed in its cube. Then the original map can be routed without sharing arcs. The assertion holds with shortest routes if the smaller routings are shortest. For each fixed source x_R route within its P-coordinate fibre to give every packet its final y_P coordinate. The map in that fibre is the affine permutation with linear part P and translation Bx_R+b_P. Fibres have disjoint physical arcs. With y_P now fixed, solve the first equation for x_P and substitute into the second. The map in that y_P fibre is
```math
x_R\longmapsto S x_R+b_R+CP^{-1}(y_P-b_P).
```
Use its routing in the R-coordinate directions. These fibres are disjoint, and their arcs have different coordinate directions from all first-stage arcs. Thus paths remain jointly arc-disjoint after concatenation. Shortest lengths add, since every coordinate belongs to exactly one stage and stage endpoints agree with the final destination in that stage's coordinates. Even for nonshortest stage routings, concatenation is a directed walk and closed portions can be erased if needed.

## Consequences

**Symmetric affine maps.** A nonsingular symmetric matrix over F2 has a nonsingular principal block of order one or two. If any diagonal entry is one, use it. Otherwise some off-diagonal entry is one, and symmetry supplies the swap block on its two indices. Since the Schur complement is again symmetric and nonsingular, induction applies. The order-one and order-two base maps have arc-disjoint shortest routings by the classical small-cube result. Hence every invertible symmetric affine map, with arbitrary translation, has pairwise arc-disjoint shortest routes. More generally this holds whenever the matrix admits successive principal pivots of orders at most three: invoke the established shortest-path case in each small block, rather than bounding the ambient dimension.

**Affine reduction to cycles.** In the directed support of any nonsingular matrix, with arcs from row index to column index where the entry is one, there is a directed cycle, since a nonzero determinant term supplies a cycle cover. Take a shortest directed cycle, with loops allowed. Its induced principal block is a cyclic permutation matrix: any extra support arc between its vertices and not the successor arc would close a shorter directed cycle by following the given cycle back to the tail. Therefore recursive principal-block composition reduces the affine routing question to affine shifts of a single coordinate cycle.

For a single cyclic permutation matrix R in dimension l, conjugating x↦Rx+t by translation by a replaces t by t+(I+R)a. The image of I+R consists of the even-parity translation vectors: it is contained there, and its kernel consists exactly of the constant words, so both subspaces have dimension l−1. Thus only ordinary rotation and rotation followed by complementation of one bit need be considered. Cube translations and coordinate relabelings preserve arc-disjointness and shortest lengths. Conversely these cyclic maps are themselves affine. This establishes an equivalence, separately for unrestricted and shortest-path routing within the affine class. No feasibility assumption for an unsolved cyclic block is used in the symmetric-matrix theorem.

## Prior art and audit

[Baudon, Fertin and Havel](https://doi.org/10.1016/S0166-218X(00)00386-3) give the circuit-switched formulation, its history, and the small-cube results including known obstructions to arbitrary shortest-permutation routing. Existing affine and bit-permute/complement results include [Boppana and Raghavendra](https://www.cs.utsa.edu/faculty/boppana/papers/Dmcc90.pdf) on self-routing and [Ramras](https://doi.org/10.1137/S0895480196301461) on linear-complement routing by special row operations. Their timed routing and queue conditions are not taken to certify global one-use-per-physical-arc routing; compare the author's [description of the same timed model](https://www.researchgate.net/publication/286792659_Congestion-free_routing_of_linear_permutations_on_Fibonacci_and_Lucas_cubes). The two-step principal-block transfer here specifically proves global arc-disjointness by disjoint coordinate supports. A targeted search did not establish priority for that transfer or the symmetric case.

The direct audit checked the common row-and-column pivot, nonsingularity and symmetry of the Schur complement, the two fibre indexings, the static directed-arc budget, and both translation-parity classes. In particular an odd translation is not silently identified with the uncomplemented cycle.
