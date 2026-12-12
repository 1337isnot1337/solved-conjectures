# Gyárfás’s nearly bipartite graph conjecture

**Full written proof with a finite computation, 12 December 2026.** Every nearly bipartite graph becomes bipartite after deleting at most five vertices. The [proof](PROOF.md) handles arbitrary parity changes inside the trees of the projective reduction. [Source audit, checks and review status](AUDIT.md). Author checks only, without independent review or Lean verification.

A finite graph is nearly bipartite if every set of $2t$ vertices contains $t$ independent vertices. Gyárfás conjectured that deleting at most five vertices always makes such a graph bipartite. The [modified grid construction](PROOF.md#sharpness) needs five. The same section explains a problem with the horizontal-only subdivision in the later account. His Theorem 1 characterizes the class by two forbidden subgraphs, a pair of vertex-disjoint odd cycles and a subdivision of $K_4$ whose six branch paths all have odd length. Write $\tau(G)$ for the minimum number of vertices meeting all odd cycles. [Original paper, Conjecture 1 and Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v4i1r8) · [Author’s account, §3.5](https://users.renyi.hu/~gyarfas/Cikkek/ar2erdos.pdf) · [Research issue #808](https://github.com/1337isnot1337/solved-conjectures/issues/808).

The Erdős–Hajnal question with a general additive independent-set deficit was answered by Reed with a bound depending on the deficit. Gyárfás reports that Molloy and Reed believed they could obtain five but had not worked out the details. The [source audit](AUDIT.md) records the bounded search for a prior resolution. [Reed, *Mangoes and Blueberries*](https://doi.org/10.1007/s004930050056) · [Gyárfás, p. 7](https://users.renyi.hu/~gyarfas/Cikkek/ar2erdos.pdf).

## Proof components

The [projective reduction](core.md) retains the parities of paths in an actual subgraph of a hypothetical counterexample. The strong condition on each individual branch path prevents replacing it without proof by a statement about signs of cycles alone.

The [finite obstruction theorem](finite.md) bounds a counterexample to the five-vertex conjecture, if one exists, by 330 vertices. More generally it gives a quadratic bound for every transversal threshold at least six. The argument lifts a minor-minimal projective embedding into an actual subgraph before shortening paths.

The [eleven-edge circuits theorem](eleven.md) proves that a signed minor-minimal projective embedding of face-width six always contains a totally odd subdivision under the required homology rule. This covers subdivisions and expansions with constant parity at the branch vertices of each tree.

The [disk calculation](splits.md) allows changes of parity at the boundary. An [exchange of two edges](PROOF.md#exchanging-a-split-with-a-crossing) rules out the only surviving pattern. The finite checks are [the eleven-node enumeration](check_eleven.py) and [the split enumeration](check_splits.py).

## Earlier work

The [Möbius grid theorem](grids.md) proves the conjecture for arbitrary subdivisions of a rectangular Möbius grid, the family underlying the example. A short certificate covers every parity switching on its six-by-six subgrid.

The [six-chord calculation](six-chords.md) restricts possible bit patterns when a single interior component reaches every gap. The [structural draft](middle-band.md) studies the existence of the chords. The required interior attachments remain unproved. Neither of these last two approaches is needed for the full proof.
