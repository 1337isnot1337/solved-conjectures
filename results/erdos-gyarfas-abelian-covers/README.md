# Erdős–Gyárfás — a sharp bound for abelian covers of a subdivided tetrahedron

**The general problem is unresolved here.** Erdős and Gyárfás asked whether every finite simple graph of minimum degree three contains a cycle of power-of-two length. We prove that every abelian voltage cover of the graph obtained by subdividing one edge of $K_4$ contains a simple cycle of length 4, 8, 16 or 32. A 95-vertex cyclic cover has 32 as its shortest power-of-two cycle. [Proof and definitions](PROOF.md)

[Bounded-defect uniquely matched shores](BOUNDED-DEFECT-UNIQUE-SHORES.md) is a separate written Erdős–Gyárfás partial, not part of the formalized abelian-cover theorem.

The subdivided edge creates a degree-two vertex in the base. A graph obtained by adding edges to one of these covers to bring its minimum degree up to three already contains the cycle from the cover. The result places no restriction on general graphs outside this construction. For the broader problem see [Ducoffe and Dumitru](https://arxiv.org/abs/2609.28594). A [working paper claiming a general solution](https://zenodo.org/records/22019344) also exists. We have not verified that claim.

Two [Erdős 64](https://www.erdosproblems.com/64) drafts by Adam Henriksson on 3 November consider other restrictions. The [diameter argument](https://zenodo.org/records/23922245/files/diameter-three-v1.pdf#page=1) claims a 4- or 8-cycle for minimum degree at least three and diameter at most three. The [finite computation](https://zenodo.org/records/23924146/files/64-order104.pdf#page=1) reports a 4-, 8- or 16-cycle in every simple cubic bipartite graph through 104 vertices. Both drafts request review. The 95-vertex example here has vertices of degree two, so it is outside both statements.

[Nicolás Iglesias García, 22 December](https://hexagonmath.org/pdf/2612.06513v1#page=1) reports a computer-assisted exclusion at order 69 for one type of graph of minimum degree at least three. Deleting an apex must leave a 34-vertex component in which its only two neighbours each have degree two. Deleting those two vertices from the component must leave a bridge cutting off a triangle. [Proposition 1](https://hexagonmath.org/pdf/2612.06513v1#page=2) reduces this case to a 29-vertex graph with three designated points, using Devine’s finite result $`D(33)`$. [Theorem 3](https://hexagonmath.org/pdf/2612.06513v1#page=7) relies on computations whose inputs were only partly available for replay in this version. The paper leaves other graphs of order 69 open.

Run `python3 verify.py` and `python3 sharpness.py` with assertions enabled. The first checks every branch of the lattice certificate. The second builds the sharp example and checks its cycle lengths directly. The authors make no priority claim.

The [stretched-rail corridor result](STRETCHED-RAIL-STRIP-CYCLES.md) is a separate written partial with exact-length witnesses, outside the formalized abelian-cover theorem.

The unranked [four-port residue theorem](FOUR-PORT-RESIDUES.md) and [matched-shore peeling](MATCHED-FOUR-EDGE-SHORE-PEELING.md) are written partials for small shores, not a general result. [Scope and verification](FOUR-PORT-RESIDUES-AUDIT.md).

[Port-free Pfaffian barrier](PORT-FREE-PFAFFIAN-BARRIER.md) and [theta crossing gate](UNMARKED-THETA-CROSS-EARS.md) are separate written reductions. [Scope, attribution and replay](PORT-FREE-PFAFFIAN-BARRIER-AUDIT.md). They do not resolve the conjecture.

The [isolated-center tight-cut path](ISOLATED-CENTER-DECOMPOSITION-BOUND.md) is a separate unranked theorem: in the stated four-isolated-center case a nontrivial decomposition is a path with a bounded clean interior and order at most 214. See [two-cap classification](CLEAN-TWO-CAP-BRACES.md) and [thin-run replay](CLEAN-TIGHT-CUT-CHAIN-BOUND.md). No independent review, priority claim, or general resolution.

The [four-defect allowed-component restriction](NO-ADJACENT-UNMARKED-CENTERS.md) excludes adjacent degree-two vertices. The [brace refinement](SHARPER-ISOLATED-BRACE-BOUND.md) gives the stated component bound. In the nontrivial path case the [overlap-end obstruction](MIXED-OVERLAP-END-OBSTRUCTION.md) excludes overlapping terminal stars when the physical graph has no 4-, 8- or 16-cycle. These unranked partial results have no independent mathematical review. The general question remains open.

The separate [mixed-seam ring certificate](RING-WINDOW.md) is an unranked, conditional partial theorem about terminal path intervals. It has a written proof and finite arithmetic replay, but no independent review or Lean formalization. It is not part of the checked abelian-cover theorem.

The [saturated-arm interval theorem](SATURATED-ARM-CYCLE-INTERVALS.md) is a separate unranked result for minimum conformal odd subdivisions in cubic bipartite graphs. [Audit and replay](SATURATED-ARM-CYCLE-INTERVALS-AUDIT.md). No independent review, Lean verification, or resolution of the conjecture.

The [defect-charged extension](NEAR-SATURATED-ARM-DEFECT-INTERVALS.md) allows nonsaturated arms. In a uniform odd core of length w≥17, at least two arms must each miss more than the integer part of (w−17)/8 short ears from saturation if the graph has no dyadic cycle. This is conditional, unranked, and not independently reviewed.

The [exterior-return interval](EXTERIOR-RETURN-CYCLE-INTERVALS.md) accounts for matching-block overlaps with a fixed return path and bounds two-edge return gaps. This is an unranked result without independent review.

The [first-layer block bounds](SHORT-EAR-BLOCK-SEPARATION.md), [small-pack second-layer lemma](SECOND-LAYER-SHORT-EAR-SEPARATION.md), and [arbitrary-depth ladder theorem](SATURATED-STRIP-RETURN-EXCLUSION.md) restrict directed returns to a run of short ears. The hypotheses and lack of independent review are stated in the proofs.

The separate [exterior matching normalization and cut certificates](EXTERIOR-NORMALIZATION-AUDIT.md) give a one-run rule for shortest exterior cycles, matching descent, and cut-size constraints for uniquely matchable induced shores. These written partials have no independent review and are outside the Lean-verified abelian-cover theorem.

[Residual matched cores](RESIDUAL-FOUR-DIVISIBLE-CYCLES.md) is a separate unranked port-free cycle theorem. [Scope and audit](RESIDUAL-FOUR-DIVISIBLE-CYCLES-AUDIT.md). It does not prove a power-of-two cycle.

[Two-mark determinant condensation](TWO-MARK-PORT-FREE-CONDENSATION.md) gives a port-free conformal cycle of length divisible by four at both separate contacts. This is a written unranked partial, not an exact power-of-two theorem and not independently reviewed. The [two-chain extension](TWO-CHAIN-PORT-FREE-CONDENSATION.md) includes a length-three and length-five pair; the [conditional three-mark theorem](THREE-MARK-AFFINE-COMPLETION.md) forces a nonzero third sign interaction under its additional hypotheses.

The [two-mark allowed-component chain](UNMARKED-MATCHING-COMPONENT-CHAIN.md), [three-mark planar classification](THREE-MARK-PLANAR-COMPONENTS.md), [minimal tight shores](MINIMAL-UNMARKED-TIGHT-SHORES.md), and [odd runs](ODD-RUNS-IN-UNMARKED-COMPONENTS.md) are written, unranked structural partials. In particular the planar classification forces a 4-, 8-, or 16-cycle except for the two stated allowed components, and nontrivial nonplanar survivors need odd degree-two runs. No independent review, Lean formalization, priority claim, or general resolution.

[Conformal cycles at residual contacts](SIGNED-SUPPRESSION-RESIDUAL-CONTACTS.md) and [one-chain port-free conformality](ONE-CHAIN-PORT-FREE-CONFORMAL.md) are written structural partials. [Scope and audit](SIGNED-SUPPRESSION-AUDIT.md). No dyadic length is claimed.

## Cuts, conformal cycles and rails

These partial results have written proofs and finite checks by the authors. They have no independent review or Lean formalization. The general conjecture remains open.

**Cuts and replacements.** The [exterior matching criterion](EXTERIOR-MATCHING.md) characterizes when a replacement preserves power-of-two-cycle avoidance for every bipartite exterior with fixed attachment colors. The [four-edge crossing criterion](FOUR-EDGE-CONFORMAL.md) and [cap transfer](CONFORMAL-CAP-TRANSFER.md) treat conformal crossings of a cut. The [Pfaffian edge-avoidance theorem](PFAFFIAN-EDGE-AVOIDANCE.md) finds a 4- or 8-cycle avoiding both endpoints of a chosen edge.

**Conformal cores.** The proofs give constraints on [exterior routes](ODD-SUBDIVISION-ROUTES.md), [four-destination exchanges](FOUR-DESTINATION-EXCHANGES.md) and [two-ear replacements](TWO-EAR-CORE-SURGERY.md) for odd subdivisions. The [least conformal cycle theorem](LEAST-CONFORMAL-CYCLE-EARS.md) and [supplementary audit](LEAST-CONFORMAL-EAR-SUPPLEMENTS-AUDIT.md) treat short ears and exit routes.

**Rails and strips.** For fixed width, sufficiently tall [two-permutation strips](TWO-PERMUTATION-STRIP-CYCLES.md) and [full rail strips](FULL-RAIL-STRIP-CYCLES.md) contain a power-of-two cycle. The [asynchronous rail criteria](ASYNCHRONOUS-RAIL-CYCLES.md) handle routes without common levels. At arbitrarily large girth, switching perfect matchings can [reduce a long matching period to one](MATCHING-PERIOD-COLLAPSE.md).

The [verification guide](../../docs/verification.md#checking-cuts-conformal-cycles-and-rails) links the audits and replay commands.

## Marked edges and six-defect blocks

These written results restrict possible counterexamples under the hypotheses of each proof. They have no independent review or Lean verification. The general conjecture remains open.

- [Isolated centers](ISOLATED-CENTER-BRACE-RETRACT.md). The [brace argument](DISJOINT-STAR-BRACE-RETRACT.md) restricts nonplanar retracts. The [planar bound](PLANAR-FOUR-STAR-BRACE-BOUND.md) uses a 16-cycle patch.
- [Three marked edges](THREE-MARK-HALL-CUTS.md). Hall cuts classify missing matching patterns. The doubleton bridge case is excluded under the stated connectivity hypothesis.
- [Planar blocks](NO-PLANAR-BLOCK-ODD-RESIDUAL.md). The proof for the fully supported residual uses [a confined witness](TWO-BLOCK-CONFINED-PFAFFIAN-WITNESS.md), [planar paths](TWO-BLOCK-PLANAR-PATH-FILTERS.md) and [the exceptional signature](PLANAR-BLOCK-FULL-EXCEPTION.md).
- The six-defect arguments exclude the [2+2+1+1](SIX-DEFECT-TWO-PLUS-TWO-PLUS-ONE-PLUS-ONE.md), [3+2+1](SIX-DEFECT-THREE-PLUS-TWO-PLUS-ONE.md) and [3+1+1+1](SIX-DEFECT-THREE-PLUS-ONE-PLUS-ONE-PLUS-ONE.md) layouts. In a simple connected matching-covered bipartite block, assume all vertices except the six degree-two vertices are cubic and every conformal cycle has length two modulo four. The first two exclusions require the absence of 4- and 8-cycles. The third also assumes there are no 16-cycles.
- For the disjoint 2+1+1+1+1 branch, the proofs treat [simple planar braces](TWO-ONE-ONE-ONE-ONE-FOUR-DECAGONS.md), [parallel seams](TWO-ONE-ONE-ONE-ONE-ONE-DOUBLE-COMPLETE.md), [base braces](TWO-ONE-ONE-ONE-ONE-SMALL-BRACES.md), [ordinary](TWO-ONE-ONE-ONE-ONE-ORDINARY-SEAM-TRISUM.md) and [split](TWO-ONE-ONE-ONE-ONE-SPLIT-SEAM-TRISUM.md) trisums, [clean tight leaves](TWO-ONE-ONE-ONE-ONE-CLEAN-TIGHT-LEAVES.md), [collisions](TWO-ONE-ONE-ONE-ONE-PARALLEL-COLLISIONS.md) and [thick triples](TWO-ONE-ONE-ONE-ONE-THICK-TRIPLE-SUPPRESSION.md). Under the 4-, 8- and 16-cycle prohibitions the remaining disjoint exception is a single mixed root–ordinary double. The overlapping case is separate.

The [verification guide](../../docs/verification.md#checking-marked-edges-and-six-defect-blocks) lists the finite checks.

## Checked Lean components

**Lean status:** full for the stated abelian voltage-cover theorem and its
sharpness example. The general minimum-degree-three conjecture remains
outside this result.

`ErdosGyarfasSharpMain.lean` proves that the literal graph is a regular
cyclic nineteen-sheeted cover of the stated base, is connected, has 95
vertices, and has 32 as its attained least power-of-two simple-cycle length.
An actual 32-cycle is constructed. Complete searches from five roots, split
into seventy smaller kernel computations, exclude every simple cycle of
lengths 4, 8, and 16. Search soundness, symmetry reduction, and frontier
completeness are proved in Lean. The seven-module closure passed strict
source checks, a 288-theorem standard-axiom audit, and unchanged pinned-kernel
replay.
[Sharpness receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/erdos-gyarfas-sharp-main-c6735b93.json).

`ErdosGyarfasVoltageNormalization.lean` constructs the actual graph
isomorphism removing the four tree voltages for every abelian group and
every seven-label assignment. Actual simple cycles of every specified
length are preserved in both directions. Normalized adjacency is expressed
through a homomorphism from integer chord-count vectors. The assignment
`[0,0,0,0,1,8,0]` over `ZMod 19` is proved to give exactly the sharp graph.
Its four-module closure passed the same three gates, auditing 131 project
theorems.
[Normalization receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/erdos-gyarfas-voltage-normalization-0cf8667d.json) ·
[Full scope](../../docs/lean-checkpoints-1.md#complete-sharp-95-vertex-example-and-arbitrary-voltage-normalization).


`ErdosGyarfasUniversalMain.lean` proves the universal theorem for every
abelian group and all seven voltages. Its endpoint constructs an actual
simple graph cycle of length 4, 8, 16, or 32, with no certificate or lattice
hypothesis. The 64-node literal certificate and every collision branch are
checked in Lean. The 17-module closure passed deterministic input/source
reproduction, strict sources, a 304-theorem standard-axiom audit, and
independent pinned-kernel replay.
[Universal receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/erdos-gyarfas-universal-daa7d2c5.json) ·
[Exact statement and registration](../../docs/lean-status.md#complete-universal-abelian-cover-cycle-theorem).


### One-block reduction

[Two-nonplanar-block exclusion](NO-TWO-NONPLANAR-BLOCKS-FULL-SUPPORT.md) · [Occupied-slot switching](EVEN-INTERACTION-WITH-OCCUPIED-PORT-SLOTS.md). Directly audited written partials. The companion planar-block theorem is needed for the joint reduction to a single odd-interaction block. Unsupported signatures and exact dyadic lengths are open.

### Cut condensation

[Four-cut proof](MATCHABLE-FOUR-CUT-CONFORMAL.md) removes the missing-singleton bridge case. [Five-/six-cut proof](FIVE-SIX-CUT-CONFORMAL.md) removes the other indicated missing patterns when endpoints are distinct, using a [signed-cofactor cap](FIVE-CUT-NESTED-SUPPORTS.md). Written partials, no independent review or exact dyadic conclusion.

### Fully supported three-mark residual

[Localized four-cut and chain](THREE-TRACK-FULL-SUPPORT-CHAIN.md) · [At most two matching blocks](AT-MOST-TWO-MATCHING-COMPONENTS.md) · [Routing parity](THREE-TRACK-ROUTING-PARITY.md) · [Conformal K3,3 witness](ODD-THREE-MARK-PFAFFIAN-WITNESSES.md). Written partials, directly audited; no independent review or exact dyadic guarantee.

### Marked simple planar brace with four short stars

[Written exclusion](TWO-ONE-ONE-ONE-ONE-FOUR-DECAGONS.md) for the disjoint 2+1+1+1+1 branch when the retract is a simple planar brace before parallel deletion. This is a self-audited partial, not a conjecture resolution.

### Clean tight leaves and a thick triple

[Written exclusion](TWO-ONE-ONE-ONE-ONE-CLEAN-TIGHT-LEAVES.md) of the clean tight decompositions and root-triple configurations in the marked disjoint layout. No independent review or full conjecture claim.

The [one-deletion closure](SIX-SINGLETONS-SIX-SHORT-PLANAR-ONE-DELETION-FINAL.md) settles the final simple planar profile of the marked-free six-genuine-short conformal layout, not the full conjecture.

## Prove2Me submissions

- [A short power-of-two cycle for every voltage assignment](../../integrations/prove2me/missions/erdos-gyarfas-abelian-covers/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_82/hex_fe/Sol_Prove2MeAbelianCoverPowerCycles_power_cycle_at_most_32.lean) · [@kaiyue](https://prove2.me/submissions/ac688614-8b28-4a72-9268-ccd7f9efea3a) · 2026-12-14

**Supporting statements**

- [The sharp example on nineteen sheets](../../integrations/prove2me/missions/erdos-gyarfas-abelian-covers/sharp-nineteen-sheets.lean) · [@kaiyue](https://prove2.me/submissions/28d89ec9-fb6d-45e5-a189-950cc9225b71) · 2026-12-14 · [Lean proof](../../integrations/mission-proofs/live/side/erdos-gyarfas-abelian-covers/sharp-nineteen-sheets.lean)

  Subdividing one edge of K₄ gives a graph with a connected 19-sheeted cyclic cover that has no simple cycle of length 4, 8 or 16. @kaiyue formalized the 95-vertex sharpness example with the same chord labels 1, 8 and 0 as in the written proof by OpenAI Codex and Cinna Davis. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e49bb6a86efa055e651889efa5dfa95317ba8efb/results/erdos-gyarfas-abelian-covers/PROOF.md#sharpness)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
