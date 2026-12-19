# Heinig’s Andrásfai bipartification conjecture

**Written proof with independent internal AI mathematical review.** Every graph on n vertices that is homomorphic to any Andrásfai graph can be made bipartite by deleting at most n²/25 edges. The proof covers all template sizes and all preimages, with arbitrary nonnegative vertex product weights as well.

- [Complete proof](PROOF.md)
- [Source and prepublication review record](REVIEW.md)
- [Why the fixed-rank rotations alone do not suffice](FIXED-ROTATIONS.md)
- [Tracking issue #1099](https://github.com/1337isnot1337/solved-conjectures/issues/1099)

**Lean status:** partial. [`HeinigAndrasfaiBipartification.lean`](../../lean/Conjectures/HeinigAndrasfaiBipartification.lean) proves the unweighted and weighted theorems for every template rank, using only the standard axioms. The published dense-tail theorem of Balogh, Clemen and Lidický, which the written proof also imports, enters as an explicit hypothesis and is not formalized. See the [formalization scope](FORMALIZATION.md).

This is the mathematical assertion of Heinig’s 2009 Conjecture 6, not his Conjecture 5 about the optimum in each unweighted template, and not the unrestricted Erdős #23.
