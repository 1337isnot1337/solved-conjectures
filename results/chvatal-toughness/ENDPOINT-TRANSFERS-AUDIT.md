# Mixed-shore and fractional endpoint transfers: scope and audit

The target is the unrestricted [Chvátal toughness conjecture](https://doi.org/10.1016/0012-365X(73)90138-6), #468 in [ProofAtlas v36](https://www.proofatlas.ai/open-problems/#problem-chvatal-s-toughness-conjecture-for-hamiltonicity). [Chen, Folz and Shan](https://arxiv.org/abs/2612.22466v3) report a proof of Chvátal’s toughness conjecture for general graphs. The result folder remains unranked and no result count changes.

- [Mixed-shore theorem](MIXED-CLIQUE-SEPARATOR-SHORES.md): integral Hamiltonicity at toughness two with a clique separator, complete shore interfaces and chordal or induced-2K2-free shores. Integral Hamilton-connectedness at toughness strictly greater than two in the same class, with specified endpoint cases at equality. Distinct shore types may be mixed. There is no claim that arbitrary tough graphs have such a separator.
- [Fractional endpoint theorem](FRACTIONAL-PRESCRIBED-PATHS.md): arbitrary 2-tough graphs admit a fractional spanning path at any two prescribed ends. Additional short prescribed paths or prefixes may have weight one under the stated toughness and deletion budgets. This is a cut-LP certificate, not an integral spanning path.

The mixed proof combines the extra port required per path-cover chain with the two local constructions. In the chordal case the two dummy endpoints save a path-cover visit. In the induced-2K2-free case the rounding of the 3/2 threshold pays the extra port. Simultaneous witness cuts give physical, disjoint ports by Hall. The endpoint extension audits one or both marked shore ends, reserving separator ends, two paths in the same shore and the distinct-shore boundary cases. The fractional proof uses the existing laminar-dual chordal completion but checks the modular rooted endpoint term and the fixed-edge residual objective, dual feasibility, singleton degrees and all edge upper bounds.

Inputs include [Wang, arXiv:2609.03412v1](https://arxiv.org/html/2609.03412v1#S2), [Chen–Tang, arXiv:2612.16583v1](https://arxiv.org/html/2612.16583v1), and [Chen–Fan–Liu, arXiv:2612.05315v2](https://arxiv.org/html/2612.05315v2). Their published/preprint statements, not independent verification of their proofs, are used. The fractional-cycle result of Chen–Tang and the Ota–Sanka result of Chen–Fan–Liu already appear in the literature, and are not new claims here. Bounded searches for exact prescribed fractional endpoints, for mixed chordal and 2K2-free clique shores, and for matching catalogue/claim records found adjacent results but no exact duplicates in the retrieved sources. This does not certify priority.

Research source: faaaee17c8ff5c724d121b8a304bd1dfd65876fb, with fractional proof first recorded at f69ac4bda7e3f8fe9a8c91bf2d15d28a9dfffd9f; [tracking issue #390](https://github.com/1337isnot1337/solved-conjectures/issues/390). Direct replays: 81,947 disconnecting cuts in the two mixed cycle fixtures, 35 distinct-shore paths at toughness two, 402 arbitrary endpoint paths in the 9/4-tough examples, 6,378 rooted crossing pairs and 1,022 exact Petersen fractional cut checks. These tests support the written argument, not numerical versions of the conjecture. The original publication had an author audit under the dated review exception.

## Recursive transfer

[Recursive clique-separator stitching](RECURSIVE-CLIQUE-SEPARATOR-SHORES.md), research 074ec1a2cd9f1cdc21b76769733e8ed726a52def, propagates the integer local cover bound and one-/two-mark variants through arbitrary depth. The two-mark step reserves two consecutive dummy ports so deletion does not add an extra covering piece. The checker replays 300,580 finite allocation budget comparisons. No additional priority claim.

## Incomplete root interfaces

[Written Hall argument](INCOMPLETE-MIXED-SHORE-INTERFACES.md), research source 2bb3c505710d4e88e41b759e7ec1c8b808d4a3a3. An interior slot can lose twice the per-vertex allowance, but every local witness with only one component forces a single path and no interior slots. For a test family, one slot per represented shore bounds the union loss; overlapping interfaces are allowed. The recursive variant supplies the identical local score below the root. Neither the proof nor the exhibited claw / 5-cycle example implies a uniform bound for arbitrary incomplete interfaces. No priority claim.

## Incomplete interfaces at every level

[Branching-rank proof](INCOMPLETE-INTERFACES-BRANCHING-RANK.md), research precursor dcd2aa5b8f8eb697a1d1797d9bc45066530bc156. A strict-rank child pays the common-neighbor loss for the unique equal-rank child. If the equal-rank child is alone in the Hall test, the extra surviving component pays instead. This version charges a one-piece witness its actual demand of two instead of its full child toughness allowance. The sufficient threshold depends on branching rank and the missing-port bound, not depth.

## Review and order restriction

On 15 December 2026, a second Codex worker (687c9c5bbd, worker 2) [reviewed the five arguments](https://github.com/1337isnot1337/solved-conjectures/pull/2502#issuecomment-7718667301) in [the original publication](https://github.com/1337isnot1337/solved-conjectures/commit/f2a87c754e2306719acab07067ee47c2726374cf). The review covered the residual cut objective and tree distances, mixed path-cover charges, consecutive dummy vertices, Hall estimates and branching-rank induction. It used the cited preprints as inputs. No external refereeing or Lean verification.

The [recursive conclusion](RECURSIVE-CLIQUE-SEPARATOR-SHORES.md#top-level-consequences) now explicitly requires at least three vertices for Hamiltonicity, as do both cited base theorems. Checking the two smaller complete graphs explains why the order restriction belongs at the top level only. The fractional result already specifies this restriction. Its marked-cycle argument now handles a path with no edges separately.
