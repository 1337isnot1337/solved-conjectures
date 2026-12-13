# Bollobás–Eldridge–Catlin: research chronology

The entries below preserve the 13 December BEC notes previously kept in the repository-wide history. The original headings remain at their original document so existing links still work. Unrestricted BEC remains open. These results do not have independent mathematical review or Lean formalization.

## 13 December 2026 — Exact BEC with balanced source rows

[Balanced source rows](BALANCED-SOURCE-ROWS.md) remove target piece-count and moderate-population restrictions for a cap-scale number of balanced capped source rows with a sparse interface. Direct written self-audit only.

## 13 December 2026 — Cap-ratio-free half-cap packing with moderate vertices

[Batch pin balancing](HALF-CAP-UNBALANCED-MODERATE.md) permits either cap ratio to diverge at or above the exact product, without additive near-regularity. Direct written self-audit only.

## 13 December 2026 — Sublinear moderate populations in exact BEC packing

[Asymmetric cap-scale recognition](ASYMMETRIC-CAP-SCALE-MODERATE.md) needs a sufficiently large constant times the source cap in moderate vertices. [Two-sided sublinear recognition](TWO-SIDED-SUBLINEAR-MODERATE.md) trades the part-count surpluses and allows sublinear moderate populations on both sides without a cap-ratio restriction.

## 13 December 2026 — Sharp pivot oversize and asymmetric BEC recognition

[Sharp oversize](SHARP-PIVOT-OVERSIZE.md), [asymmetric packing](HYBRID-PIVOT-OVERSIZE.md), and [directional pin balancing](DIRECTIONAL-PIN-BALANCING.md). Structured BEC results; written self-audit only.

## 13 December 2026 — Allow high-defect vertices in the exact half-cap BEC class

[High-defect clique control](HALF-CAP-BAD-CLIQUE-NUMBER.md) allows exceptions to the half-cap bound when their induced clique number is small. Both inputs still have a linear neighborhood-defect bound. Direct written self-audit only; no unrestricted resolution.

## 13 December 2026 — Exact BEC below half-cap neighborhood defect

[Half-cap recognition](HALF-CAP-NEIGHBORHOOD-DEFECT.md) removes the degree gap and moderate-degree fractions below the half-cap neighborhood defect. [Hybrid grids](HYBRID-SURPLUS-PARTS.md) allow unequal structural regimes on the two sides. Direct written self-audit only. Unrestricted BEC remains open.

## 13 December 2026 — Exact BEC for locally clique-like graphs with moderate degrees

[Pivot recognition](PIVOT-RECOGNITION-NO-DEGREE-GAP.md) removes the degree-gap assumption from the structure reduction. An [interval grid test](INTERVAL-SIMPLE-GRID.md) uses surplus part counts to handle bounded oversize. [Moderate-degree packing](MODERATE-DEGREE-NEAR-CLIQUES.md) combines them for exact packing under a fixed positive moderate-degree fraction in both graphs. Direct written self-audit only.

## 13 December 2026 — Cap-ratio-free exact BEC with growing near-clique errors

[Balanced exposure routing](BOUNDED-ERROR-NO-CAP-RATIO.md) removes cap comparability in bounded-error packing, and [growing errors](NEAR-CLIQUE-GROWING-ERROR.md) quantify a uniform larger class. Exact structured results, direct self-audit only; unrestricted BEC remains open.

## 13 December 2026 — Near-clique recognition with low vertices and bounded error

[Low-degree remainders](RECOGNITION-LOW-DEGREE.md) need no minimum part size. [Bounded-error recognition](BOUNDED-ERROR-RECOGNITION.md) handles arbitrary fixed linear coefficients and oversized counts; [undersized packing](BOUNDED-ERROR-UNDERSIZED.md) handles bounded deviations on the other count side. Written self-audits only; unrestricted BEC remains open. [Count-free recognition](BOUNDED-ERROR-ALL-COUNTS.md) handles the remaining mixed count direction and removes the count condition.

## 13 December 2026 — Exact BEC for mixed-axis grids and recognizable near-cliques

[Mixed-axis capacity](MIXED-AXIS-GRID-CAPACITY.md) combines clipped orientation quotas with a forced-pair swap test. [Neighborhood recognition](NEAR-CLIQUE-RECOGNITION.md) derives cap-sized sparse-interface parts directly from local missing-pair bounds. Direct written self-audit only; unrestricted BEC remains open.

## 13 December 2026 — Exact BEC with rectangular grid-count offsets

[Oversized base grids](OVERSIZED-BASE-GRID.md) use a common deletion layer. [Undersized grids](UNDERSIZED-CAPACITATED-PAIRS.md) use prescribed-size carrier coloring; [mixed quotas](MIXED-UNDERSIZED-QUOTAS.md) also allow [below-grid pieces](UNDERSIZED-BELOW-GRID-PIECES.md) under the stated deletion test. Written self-audit only; unrestricted BEC remains open.

## 13 December 2026 — Joint pair-and-deficit routing for linear BEC deviations

[Joint routing](JOINT-ROUTING-LINEAR-PROFILES.md) assigns adds and deletions together, allowing arbitrary sign profiles of linear size on both sides at exact equality. The [linear-surplus](LINEAR-SURPLUS-SMALL-DEFICITS.md) and [linear-deficit](NONNEGATIVE-CARRIERS-LINEAR-DEFICITS.md) proofs give complementary criteria. Written self-audit only; unrestricted BEC remains open.

## 13 December 2026 — Linear exterior bounds and opposite-sign grid corridors

[Bounded per-part exposure](LINEAR-EXTERIOR-FORCED-CARRIERS.md) removes the carrier-load exterior penalty at comparable caps. [Opposite-sign corridors](OPPOSITE-SIGN-CARRIERS.md) allow linear deviations by canceling overlapping edits of opposite sign. Structured results with direct written self-audits only.

## 13 December 2026 — Exact BEC with forced nonedges and load-bounded carriers

[Forced-pair routing](SIGN-FREE-FORCED-CARRIERS.md) removes neutral-part and extra complement matching requirements in the square-root deviation regime, with load-sensitive interfaces. A [fixed-grid obstruction](FIXED-DOUBLE-GRID-OBSTRUCTION.md) explains why routing matters even when exterior degree is one. Direct written self-audit only; unrestricted BEC remains open.

## 13 December 2026 — Exact BEC from locally sparse neighborhoods in one graph

The [locally sparse input theorem](LOCALLY-SPARSE-INPUTS.md) gives exact-product packing when one graph has a fixed nonedge fraction in each nearly full neighborhood, in the growing-cap regime. The other graph needs no cut or local sparsity hypothesis. Its [uniform forbidden board theorem](UNIFORM-FORBIDDEN-BOARD.md) allows fixed normalized forbidden density below the residual product slack. [Fixed product gain](LOCALLY-SPARSE-PRODUCT-GAIN.md) also allows ab≤(1+ρ)n and an arbitrary original o(n)-degree forbidden board for the same locally sparse class. Direct written self-audit; no independent mathematical review or Lean formalization. Unrestricted BEC remains open.

## 13 December 2026 — Exact BEC for mixed-size signed grids

[Neutral-part routing](MIXED-NEUTRAL-GRIDS.md) gives an automatic certificate for mixed underfull and overfull pieces. The [surplus-and-flow theorem](MIXED-SURPLUS-GRIDS.md) needs no neutral parts if its surplus bound holds. Both require weighted sparse interfaces. Written self-audit only; unrestricted BEC remains open. [Concentrated surplus](CONCENTRATED-SURPLUS-GRIDS.md) replaces the global gate by a row profile for a large-outlier family. The [square-root-scale corollary](BOUNDED-DEVIATION-GRIDS.md) removes sign-pattern and cap-ratio assumptions for all profiles in that scale.

## 13 December 2026 — Robust asymptotic list packing and a cut-free exact BEC transfer

The [written list-packing theorem](ASYMPTOTIC-LIST-PACKING.md) adapts Kim–Liu's large-cap fixed-slack proof to a prescribed sparse forbidden board. At the original exact BEC product it preserves a legal exceptional prepack when the remaining target has a fixed degree gap, without a target cut or neighborhood condition. The unrestricted conjecture remains open. Direct self-audit; no independent review or Lean formalization.

## 13 December 2026 — Upper-cut BEC packing with dense neighborhoods and attached islands

[Exceptional neighborhoods](EXCEPTIONAL-NEIGHBORHOODS.md) concentrate in a small union and permit exact packing under a source-neighborhood alternative. [Attached islands](ATTACHED-DENSE-ISLANDS.md) can be prepacked and completed against arbitrary capped sources when their orders and cross edges meet the stated constraints. [Island prepacking extensions](ISLAND-PREPACKING.md) address oversize and mutual edges separately for arbitrary capped sources, and together under an explicit frugal coloring assumption. The [adaptive reserve](ADAPTIVE-MATCHING-RESERVES.md) permits sublinear excess; [helper repair](ISLAND-HELPER-REPAIR.md) permits excess larger than the per-pair bound times the number of islands, and handles mixtures with short or exactly tight pieces. Written self-audits only; no unrestricted resolution, independent review, or Lean.

## 13 December 2026 — Exact BEC packing for strongly spectral targets

The [spectral-host theorem](EXACT-SPECTRAL-HOSTS.md) proves the exact product for its host class with neither lower two-hit test. [Regular matching lifts](SPECTRAL-TWO-HIT-OBSTRUCTIONS.md) show the change is substantive: the centered norm can be small even when a lower cut test would need to exclude nearly all vertices. The [upper-cut theorem](UPPER-CUT-HOSTS.md) weakens the norm assumption to a one-sided large-cut condition and local neighborhood sparsity. This does not resolve unrestricted BEC. Direct written self-audit; no independent mathematical review or Lean.

## 13 December 2026 — Exact BEC for paired sparse-interface decompositions

[Simple grids](TWO-SIDED-SPARSE-INTERFACES.md) pack two arbitrary large-piece partitions with sparse exterior incidence, including unequal orders. [Oriented double slots](ORIENTED-DOUBLE-SLOTS.md) and [asymmetric flows](ASYMMETRIC-DOUBLE-SLOTS.md) permit overfull pieces by reserving a nonedge on the designated side of each double cell. All results are structured; unrestricted BEC remains open. Direct written self-audits only, no independent review or Lean.

## 13 December 2026 — Two-hit exact BEC packing without local triangle bounds

[Written strengthening](TWO-HIT-PACKING-NO-CLUSTERING.md): global two-hit expansion forces the small near-cap deficit needed in the column argument. The packing theorem no longer assumes local clustering or pair/triple codegree bounds. Unrestricted BEC remains open; no independent review or Lean.

## 13 December 2026 — Exact BEC packing at balanced degrees under two-hit expansion

[Written theorem](BALANCED-TWO-HIT-PACKING.md): host expansion on small fixed-neighbor sets and localized column concentration yield a full exact-product packing theorem with balanced growing-degree examples. The host conditions are essential to the statement; the unrestricted conjecture remains open. No independent review or Lean.

## 13 December 2026 — Exact BEC packing without triple-neighborhood hypotheses

[Written theorem](LOWER-PAIR-CUT-PACKING.md): bounded tentative multiplicities convert lower pair counts into a reserve without triple-neighborhood control. The smaller degree cap may grow below the square root under the stated host conditions. Unrestricted BEC remains open; no independent review or Lean.

## 13 December 2026 — Pair-only robust cuts for exact BEC packing

[Written theorem](PAIR-ONLY-ROBUST-CUT-PACKING.md): the quadratic reserve eliminates the cutwise triple condition and extends the smaller cap below the cube root of the order under the stated hypotheses. No independent review or Lean; unrestricted BEC remains open.

## 13 December 2026 — Exact BEC packing under robust common-neighborhood cuts

[Written packing theorem](ROBUST-COMMON-NEIGHBORHOOD-PACKING.md): a clean fixing round and robust common-neighborhood bounds verify both hypotheses of Kim–Liu's rotation step at the exact degree product. This treats a restricted deterministic target class, not unrestricted BEC. No independent review or Lean.

## 13 December 2026 — Exact packing from quotas and source surplus

[Asymmetric exact packing without a target population condition](ASYMMETRIC-EXACT-NO-POPULATION.md); [Sharp pivot overflow and additive slack](SHARP-PIVOT-OVERFLOW.md); [Two-sided mean-deficit packing](TWO-SIDED-MEAN-DEFICITS.md); [Sharp half-cap recognition and degree cutoffs](SHARP-HALF-CAP-BAD-CLIQUE.md); [Source overflow with distinct capped carriers](CAPPED-CARRIER-OVERFLOW.md); [Shared and underfilled carriers](SHARED-CAP-CARRIERS.md); [Exact packing without target carrier supply](NO-TARGET-CARRIER-SUPPLY.md). The latest result removes target carrier-supply assumptions under its bounded source interface and surplus hypotheses. None resolves unrestricted BEC.

## 13 December 2026 — Exact BEC at all counts with fractional interfaces

Exact AB−1 for sufficiently large comparable caps, a fixed positive lower part fraction, bounded positive overshoots, and small fractional exterior degrees. No count or underfill-distribution condition. The recognition corollary assumes a two-band degree gap and linear missing pairs in high neighborhoods. Unrestricted BEC remains open. See the [audit and proof sources](AUDIT.md#all-part-counts-deficits-and-fractional-interfaces).

## 13 December 2026 — Balanced red block palettes

[Proof](BALANCED-BLOCK-PALETTES.md). The red graph uses equitable block palettes and bounded cross-block interference; the blue quotient can be arbitrary. This is exact AB−1 under the stated component/partition, residue, and exterior-loading hypotheses, not a full BEC resolution. A [signed residue extension](SIGNED-SMALL-PALETTES.md) handles mixed small and near-full residues with explicitly stated pairing conditions.

## 13 December 2026 — Residue-free red block palettes

[Proof](RESIDUE-FREE-BLOCK-PALETTES.md). Exact AB−1 for comparable caps, bounded red block size relative to the red cap and bounded red exterior degree, and small fractional blue exterior degree. All red block residues are allowed. A [local-dependency refinement](PALETTE-LOCAL-DEPENDENCIES.md) removes the cap-ratio condition. The blue parts still have prescribed full sizes except one short part; this is not a full BEC resolution.

## 13 December 2026 — Perturbed blue parts and balanced donors

[Proof](PERTURBED-BLUE-BALANCED-DONORS.md). Exact AB−1 for log(AB)=o(A): B blue parts may have bounded signed size deviations and bounded exterior degree; red has components of order O(B) divisible by B except the unique short residue. The [unit-deviation companion](UNIT-BLUE-DEVIATIONS.md) allows arbitrary red when blue parts of order A−1, A, A+1 have zero exterior degree. These are not a full BEC resolution.

## 13 December 2026 — Paired blue perturbations against arbitrary red

[Proof](PAIRED-BLUE-PERTURBATIONS.md). Exact AB−1 for arbitrary red and mutually anticomplete blue parts with a paired signed size profile after one short part, under the stated cap separation. This is not a full BEC resolution.
