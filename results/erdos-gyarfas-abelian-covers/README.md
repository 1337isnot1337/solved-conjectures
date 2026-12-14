# Erdős–Gyárfás — a sharp bound for abelian covers of a subdivided tetrahedron

**The general problem is unresolved here.** Erdős and Gyárfás asked whether every finite simple graph of minimum degree three contains a cycle of power-of-two length. We prove that every abelian voltage cover of the graph obtained by subdividing one edge of $K_4$ contains a simple cycle of length 4, 8, 16 or 32. A 95-vertex cyclic cover has 32 as its shortest power-of-two cycle. [Proof and definitions](PROOF.md)

[Bounded-defect uniquely matched shores](BOUNDED-DEFECT-UNIQUE-SHORES.md) is a separate written Erdős–Gyárfás partial, not part of the formalized abelian-cover theorem.

The subdivided edge creates a degree-two vertex in the base. A graph obtained by adding edges to one of these covers to bring its minimum degree up to three already contains the cycle from the cover. The result places no restriction on general graphs outside this construction. For the broader problem see [Ducoffe and Dumitru](https://arxiv.org/abs/2609.28594). A [working paper claiming a general solution](https://zenodo.org/records/22019344) also exists. We have not verified that claim.

Run `python3 verify.py` and `python3 sharpness.py` with assertions enabled. The first checks every branch of the lattice certificate. The second builds the sharp example and checks its cycle lengths directly. The proof is unrefereed and carries no priority claim.

The [stretched-rail corridor result](STRETCHED-RAIL-STRIP-CYCLES.md) is a separate written partial with exact-length witnesses, outside the formalized abelian-cover theorem.

The unranked [four-port residue theorem](FOUR-PORT-RESIDUES.md) and [matched-shore peeling](MATCHED-FOUR-EDGE-SHORE-PEELING.md) are written partials for small shores, not a general result. [Scope and verification](FOUR-PORT-RESIDUES-AUDIT.md).

[Port-free Pfaffian barrier](PORT-FREE-PFAFFIAN-BARRIER.md) and [theta crossing gate](UNMARKED-THETA-CROSS-EARS.md) are separate written reductions. [Scope, attribution and replay](PORT-FREE-PFAFFIAN-BARRIER-AUDIT.md). They do not resolve the conjecture.

The [isolated-center tight-cut path](ISOLATED-CENTER-DECOMPOSITION-BOUND.md) is a separate unranked theorem: in the stated four-isolated-center case a nontrivial decomposition is a path with a bounded clean interior and order at most 214. See [two-cap classification](CLEAN-TWO-CAP-BRACES.md) and [thin-run replay](CLEAN-TIGHT-CUT-CHAIN-BOUND.md). No independent review, priority claim, or general resolution.

The [four-defect allowed-component restriction](NO-ADJACENT-UNMARKED-CENTERS.md) excludes adjacent degree-two vertices; the [brace refinement](SHARPER-ISOLATED-BRACE-BOUND.md) and [overlap-end obstruction](MIXED-OVERLAP-END-OBSTRUCTION.md) give the stated component bound and exclude overlapping terminal stars in the nontrivial path case. Unranked partials, no general resolution or independent mathematical review.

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
- The six-defect arguments exclude the [2+2+1+1](SIX-DEFECT-TWO-PLUS-TWO-PLUS-ONE-PLUS-ONE.md), [3+2+1](SIX-DEFECT-THREE-PLUS-TWO-PLUS-ONE.md) and [3+1+1+1](SIX-DEFECT-THREE-PLUS-ONE-PLUS-ONE-PLUS-ONE.md) layouts under their respective hypotheses.
- For the disjoint 2+1+1+1+1 branch, the proofs treat [simple planar braces](TWO-ONE-ONE-ONE-ONE-FOUR-DECAGONS.md), [parallel seams](TWO-ONE-ONE-ONE-ONE-ONE-DOUBLE-COMPLETE.md), [base braces](TWO-ONE-ONE-ONE-ONE-SMALL-BRACES.md), [ordinary](TWO-ONE-ONE-ONE-ONE-ORDINARY-SEAM-TRISUM.md) and [split](TWO-ONE-ONE-ONE-ONE-SPLIT-SEAM-TRISUM.md) trisums, [clean tight leaves](TWO-ONE-ONE-ONE-ONE-CLEAN-TIGHT-LEAVES.md), [collisions](TWO-ONE-ONE-ONE-ONE-PARALLEL-COLLISIONS.md) and [thick triples](TWO-ONE-ONE-ONE-ONE-THICK-TRIPLE-SUPPRESSION.md).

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
[Sharpness receipt](../../docs/verification/erdos-gyarfas-sharp-main-c6735b93.json).

`ErdosGyarfasVoltageNormalization.lean` constructs the actual graph
isomorphism removing the four tree voltages for every abelian group and
every seven-label assignment. Actual simple cycles of every specified
length are preserved in both directions. Normalized adjacency is expressed
through a homomorphism from integer chord-count vectors. The assignment
`[0,0,0,0,1,8,0]` over `ZMod 19` is proved to give exactly the sharp graph.
Its four-module closure passed the same three gates, auditing 131 project
theorems.
[Normalization receipt](../../docs/verification/erdos-gyarfas-voltage-normalization-0cf8667d.json) ·
[Full scope](../../docs/lean-status.md#complete-sharp-95-vertex-example-and-arbitrary-voltage-normalization).


`ErdosGyarfasUniversalMain.lean` proves the universal theorem for every
abelian group and all seven voltages. Its endpoint constructs an actual
simple graph cycle of length 4, 8, 16, or 32, with no certificate or lattice
hypothesis. The 64-node literal certificate and every collision branch are
checked in Lean. The 17-module closure passed deterministic input/source
reproduction, strict sources, a 304-theorem standard-axiom audit, and
independent pinned-kernel replay.
[Universal receipt](../../docs/verification/erdos-gyarfas-universal-daa7d2c5.json) ·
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

## Marked overlaps and singleton forests

These arguments concern the stated conformal blocks. The finite checks supplement the written proofs. The unrestricted conjecture remains open.

### Ordinary-double terminal stems

[Written exclusion](TWO-ONE-ONE-ONE-ONE-ORDINARY-MODULE-TIGHT-LEAVES.md) of terminal ordinary stems and the clean first nonordinary stem. No independent review or full conjecture claim.

### Disjoint marked six-defect layout

[Written exclusion](TWO-ONE-ONE-ONE-ONE-DELAYED-STEM-COMPLETE.md) for the six-defect marked layout with pairwise disjoint short stars; the mark may terminate at leaves. No independent review or full conjecture claim.

### Clean marked overlapping-star retracts

[Written exclusion](TWO-ONE-ONE-ONE-ONE-SINGLE-OVERLAP-TRISUM.md) for the one- and two-overlap clean contractions with no ordinary incidence loss (and no thick short-root seam in the singly overlapping nonbrace case). No independent review or full conjecture claim.

### Absorbed-mark overlap modules and thick seam

[Written exclusion](TWO-ONE-ONE-ONE-ONE-OVERLAP-ABSORBED-ORDINARY.md) for the sealed-mark ordinary stems, the separated clean modules, and a clean thick overlap seam. No independent review or full conjecture claim.

### Marked planar double-overlap contact

[Marked planar double-overlap contact theorem](TWO-ONE-ONE-ONE-ONE-PLANAR-CONTACT.md) excludes the simple planar brace with the two specified five-port modules and a visible mark, under the virtual facial residue condition. The final two hub contact patterns give explicit physical 16-cycles. No independent review or full conjecture claim.

### Marked planar single-overlap low excess

[Marked planar single-overlap theorem](TWO-ONE-ONE-ONE-ONE-SINGLE-OVERLAP-PLANAR-LOW-EXCESS.md) excludes the specified singly overlapping brace with a visible mark for all switch totals. The ten-switch corridor gives explicit 16-cycles and the twelve-switch proof excludes both contact layouts. No independent review or full conjecture claim.

The [twelve-switch continuation](TWO-ONE-ONE-ONE-ONE-SINGLE-OVERLAP-TWELVE-SWITCHES.md) completes the stated simple planar exclusion.

### Deleted doubles at a single overlap

[Written exclusion](TWO-ONE-ONE-ONE-ONE-SINGLE-OVERLAP-TWO-DOUBLES.md) for two deleted doubles in the cubic brace and a constant one-double planar frame. No independent review or full conjecture claim.

[The rest of the one-double planar proof](TWO-ONE-ONE-ONE-ONE-SINGLE-OVERLAP-OTHER-ONE-DOUBLE.md) completes that case for all three ordinary terminal modules.

### Singly overlapping marked six-defect layout

[Written exclusion](TWO-ONE-ONE-ONE-ONE-SINGLE-OVERLAP-COMPLETE.md) for the specified singly overlapping six-defect marked 2+1+1+1+1 layout. No independent review or full conjecture claim.

[Two-vertex double-overlap audit](TWO-ONE-ONE-ONE-ONE-DOUBLE-OVERLAP-TWO-VERTEX.md) checks the all-parallel endpoint not covered by the nontrivial-frame degree-one argument.

### Six-singleton forest and twin-claw exclusion

[Written exclusion](SIX-SINGLETONS-PORT-FOREST.md) for the twin-claw case and the port forest of six singleton defects. No independent review or full conjecture claim.

[Two three-edge port trees](SIX-SINGLETONS-TWO-PORT-TREES.md) covers both paths and claws, with any terminal ordinary-double continuations.

### Six singleton defects: 3 against 2+1

[Written exclusion](SIX-SINGLETONS-THREE-AGAINST-TWO-ONE.md) for the three-edge tree against a two-edge tree and a short star. No independent review or full conjecture claim.

### Six singleton defects: 3 against 1+1+1

[Written exclusion](SIX-SINGLETONS-ONE-TREE-THREE-STARS.md) of the specified planar and tight frames for one three-edge tree and three short stars. No independent review or full conjecture claim.

[Completion of the one-tree against three stars case](SIX-SINGLETONS-ONE-TREE-THREE-STARS-COMPLETE.md) includes thick classes, deleted seams and nonplanar factors.

### Four-root singleton exclusions

[Planar cubic thin frames](SIX-SINGLETONS-DOUBLE-TWO-ONE-CUBIC-PLANAR.md), [cubic leaf caps](SIX-SINGLETONS-DOUBLE-TWO-ONE-CUBIC-CAPS.md), and [merged, thick, and nonplanar frames](SIX-SINGLETONS-DOUBLE-TWO-ONE-NONPLANAR-AND-MERGES.md). [Shared-double planar frames](SIX-SINGLETONS-DOUBLE-TWO-ONE-SHARED-DOUBLES.md), [crossed-double planar frames](SIX-SINGLETONS-DOUBLE-TWO-ONE-CROSSED-DOUBLES.md), [separate-double planar frames](SIX-SINGLETONS-DOUBLE-TWO-ONE-SEPARATE-DOUBLES.md), and [nonplanar minimal-leaf caps](SIX-SINGLETONS-DOUBLE-TWO-ONE-NONPLANAR-CAPS.md) are also excluded. The [zero/one-deletion proof](SIX-SINGLETONS-DOUBLE-TWO-ONE-ZERO-ONE-PLANAR.md) completes the planar thin brace cases in this layout. The [coupled tight-leaf proof](SIX-SINGLETONS-DOUBLE-TWO-ONE-COMPLETE.md) handles the remaining planar caps and completes this conformal forest partition.

### Selected five-root singleton exclusions

[Written partial](SIX-SINGLETONS-TWO-ONE-THREE-STARS-THIN-PARTIAL.md) excludes the thin tight cases, thin planar cases with two or three deletions, and Heawood in the two-plus-one against three-short-stars forest.

[Thick continuations](SIX-SINGLETONS-TWO-ONE-THREE-STARS-THICK.md) and [cubic trisums](SIX-SINGLETONS-TWO-ONE-THREE-STARS-CUBIC-TRISUM.md) are also excluded. [Two-deletion shared](SIX-SINGLETONS-TWO-ONE-THREE-STARS-SHARED-TRISUM.md), [two-deletion disjoint](SIX-SINGLETONS-TWO-ONE-THREE-STARS-DISJOINT-TRISUM.md) and [lower-deletion trisums](SIX-SINGLETONS-TWO-ONE-THREE-STARS-LOW-TRISUMS.md) now complete the thin nonplanar branch. Thin planar frames with zero or one deletion remain open here.

### Nonplanar six-short singleton exclusion

[Written partial](SIX-SINGLETONS-SIX-SHORT-ORDINARY-TRISUM.md) excludes nonplanar simple braces in the mark-free six-short singleton forest, including ordinary-seam trisums and Heawood.

[Nonplanar tight-leaf caps](SIX-SINGLETONS-SIX-SHORT-NONPLANAR-CAPS.md) are excluded, and [two cubic cube shores with two direct cut edges](SIX-SINGLETONS-PAIRED-CONSTANT-CUBES.md) force a physical sixteen-cycle. Other planar cap configurations and planar braces are not covered.

The [same-color higher-degree planar cap profiles](SIX-SINGLETONS-SIX-SHORT-THREE-LONG-CAP.md) are excluded by short-cycle and disk arguments. Mixed-color caps and other planar braces are not covered.

### Mixed caps and terminal braces

The [mixed-color cubic minimal cap](SIX-SINGLETONS-SIX-SHORT-MIXED-CUBIC-CAP.md) is excluded in the six-short tight-leaf layout. Mixed caps of higher real degree are not covered.

The [mixed-color two-higher-root minimal cap](SIX-SINGLETONS-SIX-SHORT-MIXED-TWO-HIGHER.md) is excluded in the six-short tight-leaf layout. The one- and three-higher-root mixed caps are not covered.

The [all-three-higher mixed planar cap](SIX-SINGLETONS-SIX-SHORT-MIXED-ALL-HIGHER-EXCLUSION.md) is also excluded. The [one-higher-root mixed cap](SIX-SINGLETONS-SIX-SHORT-MIXED-ONE-HIGHER-EXCLUSION.md) is also excluded. This does not close the conjecture.

The [two-cube endpoint brace proof](SIX-SINGLETONS-TWO-CUBES-ENDPOINT-BRACE.md) excludes the remaining connection between two cube leaves in the marked-free six-short tight-cut branch. The corresponding simple planar frame is separate.

### Simple planar six-short profiles

The [zero-deletion planar three-interleaver proof](SIX-SINGLETONS-SIX-SHORT-PLANAR-THREE-LONG.md) excludes all zero-deletion simple planar six-short frames with at most three interleavers. Higher planar profiles are separate.

The [four-interleaver profile with exactly three long faces](SIX-SINGLETONS-SIX-SHORT-PLANAR-FOUR-THREE.md) is also excluded at zero deletions.

The [four-decagon profile](SIX-SINGLETONS-SIX-SHORT-PLANAR-FOUR-DECAGONS.md) completes the four-interleaver exclusion, and [three long faces at higher interleaver counts](SIX-SINGLETONS-SIX-SHORT-PLANAR-HIGH-THREE.md) are excluded as well. At zero deletions any survivor needs five or six interleavers and at least four long faces.

The [five-interleaver four-long-face profile](SIX-SINGLETONS-SIX-SHORT-PLANAR-FIVE-FOUR.md) is excluded as well. Five interleavers now require five decagons.

The [five-interleaver five-decagon exclusion](SIX-SINGLETONS-SIX-SHORT-PLANAR-FIVE-DECAGONS.md) rules out the remaining five-interleaver case. At zero deletions every true root must interleave.

The [six-hexagon audit](SIX-SINGLETONS-SIX-SHORT-PLANAR-HEX-FINAL.md) closes the simple planar zero-deletion branch with the other scoped reductions. Positive-deletion profiles remain.

The [stable-excess audit](SIX-SINGLETONS-SIX-SHORT-PLANAR-STABLE-EXCESS.md) rules out two deletions with no interleaver. At one deletion, [zero or one](SIX-SINGLETONS-SIX-SHORT-PLANAR-ONE-DELETION-ONE-INTERLEAVER.md) and [exactly two](SIX-SINGLETONS-SIX-SHORT-PLANAR-ONE-DELETION-TWO-INTERLEAVERS.md) interleavers are excluded. Other positive-deletion cases remain.

The [three-deletion closure](SIX-SINGLETONS-SIX-SHORT-PLANAR-THREE-DELETIONS-FINAL.md) excludes the cubic planar profile with all three doubled incidences deleted, under the six-short branch hypotheses.

The [two-deletion closure](SIX-SINGLETONS-SIX-SHORT-PLANAR-TWO-DELETIONS-FINAL.md) completes that planar profile in the six-short branch. The linked [one-deletion three-interleaver exclusion](SIX-SINGLETONS-SIX-SHORT-PLANAR-REQUIRED-UPPER.md) leaves only the four-interleaver case at one deletion.

The [one-deletion closure](SIX-SINGLETONS-SIX-SHORT-PLANAR-ONE-DELETION-FINAL.md) settles the final simple planar profile of the marked-free six-genuine-short conformal layout, not the full conjecture.
