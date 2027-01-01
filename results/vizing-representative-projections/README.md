# Vizing’s domination conjecture: representative-cross projections

**Status:** Partial result on an open problem.

**Lean status:** partial. [Lean checks the representative-cross lemma and the averaging bound](FORMALIZATION.md). The other statements are not formalized on `main`.

The exact Cartesian domination bound holds for domination-preserving quotients with representative fibers of sizes at least two and three, and under separate averaging and binary-placement conditions. The unrestricted conjecture remains open. The [one-sided saturation theorem](ONE-SIDED-SATURATION.md) gives a separate weighted bound and attains factor one when just one factor has fibers at least as large as the other factor’s domination number. The [neighborhood-block theorem](NEIGHBORHOOD-BLOCK-PACKING.md) gives exact factor-one cases via envelope packing, including twofold expansions against unbounded families of toroidal partners. The [multifactor transfer and rook-graph boundary](MULTIFACTOR-AND-ROOK-BOUNDARY.md) extend representative projections and delimit the fixed-width block certificate.

**Other hypotheses.** [Chengyi Fang, 9 December](https://zenodo.org/records/24990623/files/vizing-packing-profiles.pdf#page=1) realizes extremal parameter profiles for the Aliabadi–Krop bounds using connected split graphs. [Félix Doublet, 18 December, Theorem 1.1](https://aixiv.online/pdf/2612.06628v1#page=1) reports a product domination number of at least 16 if each factor has domination number at least four. This gives Vizing’s inequality when both numbers equal four. Doublet describes Lean proofs of the reduction and certificate theorem and separate computational checks for the enumeration. The representative-fiber criteria here impose different hypotheses.

[Proof, sources and written audit](PROOF.md) · [Coordination issue #594](https://github.com/1337isnot1337/solved-conjectures/issues/594)
