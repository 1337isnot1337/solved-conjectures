#!/usr/bin/env bash
# From the repository's lean directory, run
# lake env bash ../research/general-position-spectrum-interval/verify_interval.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1

modules=(GPProfiles GPPaths GPClones GPJoins GPGeodesics GPShortJoins GPLongJoins GPValueTwo GPTraceable GPBipartite GPWeightedOrder GPTop GPBridges GPSuffixScores GPPathOrder GPTwoCliques GPComparability
         GPBounded GPShortChords GPDoubleStar GPNoOdd GPTriangleBand GPAnticomplete GPAnticompleteSmall GPAnticompleteCuts
         GPExtraClique GPSinkGlueDefs GPInducedSide GPSinkGlue GPExtraCliqueCut GPCliqueCut GPCutVertex
         GPPairDefs GPPairChoice GPPairClique GPPairEnds GPPairForce GPPairOrder GPPairUpper GPPairLower GPPairCount GPPairTransfer
         GPPairSideBridge GPPairSide GPConsecutivePair
         GPEndpointDefs GPEndpointBase GPEndpointClique GPEndpointLower GPEndpointSingle GPEndpointUpper GPEndpointCut GPHamiltonianCut
         GPDegreeRotation GPDegreeDetour GPDegreeGate GPDegreeSplit GPDegreePath
         GPEndLoss GPEndParity GPFirstFive GPDegreeFive GPTriangleDegree
         GPDegreeDefs GPClusterEntry GPConnectedTerminal GPFrontRotation GPTransitiveJoins
         GPDegreeProfile GPCrossBase GPCrossTerminal GPDegreeOuter GPDegreeFar GPDegreeFull
         GPTwinDefs GPTwinUpperCore GPTwinUpper GPTwinPath GPTwinRotation GPTwinForce GPTwinTransfer GPTwinGate
         GPTwinDetour GPMiddleStart GPMiddleReversal GPMiddleForce GPMiddleJoin GPMiddleProfileCore
         GPTwinProfile GPTwinCrossBase GPTwinCrossTerminal GPTwinOuter GPTwinFar GPTwinFull GPTwinSmall
         GPMiddleReposition GPMiddle
         GPMiddleOutside GPPathComponentUpper GPPathComponentPair GPPathComponent
         GPComponentDefs GPComponentThree GPComponentSource GPComponentTournament GPComponentForce
         GPComponentSplit GPComponentTripleCount GPComponentTriple GPComponentCliquePath GPComponentClique GPComponentSmall
         GPDual GPDualFloor GPDualCrossing GPDualClique GPDualJoin GPDualForce GPDualMiddle
         GPLongContact GPLongCases GPEndSegments GPScatteredDefs GPScatteredGeometry GPScatteredPlacement
         GPScatteredStart GPScatteredTransfer GPScatteredReach GPScatteredJoin GPScatteredLow GPScatteredNext
         GPScatteredGrowth GPScatteredHigh GPTwoCut GPLongEnds
         GPGeoDefs GPGeoMoves GPGeoSeed GPGeoCross GPGeoPotential GPGeoReversal GPGeoWeights
         GPGeoExtend GPGeoOrder GPGeoRank GPGeoRaise GPGeoEnd GPGeoCut GPGeoTerminal GPGeoSuffix
         GPThreeDefs GPThreeBase GPThreeCommon GPThreeGrow GPThreePaths GPThreeForce GPThreeConnector
         GPThreeMiddles GPThreeContacts GPThreeSplit GPThreeReroute GPThreeJoint GPThreeCut
         GPSourceChoice GPSourceReversal GPSourceForce GPSourceAnchor
         GPTopDefs GPTopBasic GPTopSelect GPTopEntry
         GPHamChoose GPHamSuffix GPHamPotential GPHamFlip GPHamCluster GPHamCross
         GPPivotOrderDefs GPPivotOrder GPPivotSplitDefs GPPivotSplit GPPivotRestore
         GPPivotLabel GPPivotOmitBase GPPivotOmitOrder GPPivotCells GPPivotOmit GPPivotAll GPHamilton
         GPTouchStep GPTouchUpper GPTouchTriple
         GPApexThree GPApexCluster
         GPApexLeafDefs GPApexLeafPath
         GPApexFull
         GPApexOut
         GPApexIn
         GPApexCycleDefs GPApexCycle
         GPApexGeo
         GPApexLeafClose GPApexLeafTwo GPApexLeaf
         GPApexGeoExample GPApexGeoPath GPApexGeoSpectrum
         GPAlmostDefs GPAlmostCore GPAlmostStep GPAlmostProject GPAlmostEntry
         GPAlmostFailure GPAlmostOut GPAlmostIn GPAlmostAlgebra
         GPAlmostRotate GPAlmostFinish GPAlmostIsolated GPAlmost
         GPCycleBase GPCyclePaths GPCycleBands GPCycleInterval GPCycleCover
         GPCycleTransit GPCycleSelection GPCycleSplits GPCycleWeights GPCycleGates
         GPCycleExterior GPCycleThird GPCycleLong GPCycleShort GPCycleMinimum
         GPModuleDefs GPModuleGlue GPModuleLift GPModuleEnds GPModuleHigh
         GPModuleMiddle GPModulePath GPModuleRoutes GPModuleCases GPModuleMoveBase
         GPModuleMove GPModuleSmall GPModuleThree GPModule GPModuleExample
         GPSplitDefs GPSplitScore GPSplitCapacity GPSplitEnds
         GPSplitGain GPSplitTail GPSplitHigh GPSplitLow
         GPSplitLeaf GPSplit
         GPFourOrder GPFourWalk GPFourTriple GPFourAway
         GPSingleDefs GPSingleMiddle GPSingleRotate GPSingleOuter GPFour
         GPCutStrong GPCutRoutes GPCutRooted GPCutForward GPCutOrder
         GPCutAvoid GPCutSink GPCutBound GPCutThree GPCutParts GPCutInterval
         GPContactEndOrder GPContactEndPath GPContactEndRoutes GPContactEndReach
         GPContactEndPairs GPContactEndMove GPContactEndCases
         GPContactEndSmall GPContactEndThree GPContactEnd)
cat > Audit.lean <<'LEAN'
import GPGeodesics
import GPValueTwo
import GPTraceable
import GPBipartite
import GPTop
import GPBridges
import GPComparability
import GPBounded
import GPNoOdd
import GPTriangleBand
import GPAnticompleteCuts
import GPCutVertex
import GPConsecutivePair
import GPEndpointCut
import GPHamiltonianCut
import GPDegreePath
import GPTriangleDegree
import GPDegreeFull
import GPTwinSmall
import GPMiddle
import GPPathComponent
import GPComponentSmall
import GPDualMiddle
import GPTwoCut
import GPLongEnds
import GPGeoSuffix
import GPThreeCut
import GPHamilton
import GPTouchTriple
import GPApexThree
import GPApexGeoSpectrum
import GPAlmost
import GPCycleCover
import GPCycleMinimum
import GPModuleExample
import GPFour
import GPCutInterval
import GPContactEnd

open GPInterval Finset
variable {V : Type*} [Fintype V]

example {ι : Type*} (p : V → ι) :
    ∃ a b : ℕ, a ≤ b ∧ ∀ k,
      (∃ D, Orients (fun u v => p u ≠ p v) D ∧ score D = k) ↔ a ≤ k ∧ k ≤ b :=
  multipartite_spectrum p

variable [DecidableEq V] (U : Arcs V) (X : Finset V)
  (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
  (adj : ∀ u ∈ X, ∀ v, U u v ↔ v ∉ X)
include sym loopless adj

example (size : 2 ≤ X.card)
    (cases : HasPath U univ ∨ (univ \ X).card + 1 < X.card) :
    ∃ a b : ℕ, a ≤ b ∧ ∀ k, (∃ D, Orients U D ∧ score D = k) ↔ a ≤ k ∧ k ≤ b :=
  join_spectrum U X sym loopless adj size cases

example (size : (univ \ X).card ≤ X.card + 1) :
    ∃ a b : ℕ, a ≤ b ∧ ∀ k, (∃ D, Orients U D ∧ score D = k) ↔ a ≤ k ∧ k ≤ b :=
  large_join_spectrum U X sym loopless adj size

example (size : 2 ≤ X.card) (path : HasPath U univ) (k : ℕ) :
    (∃ D, Orients U D ∧ score D = k) ↔ 2 ≤ k ∧ k ≤ X.card + cap U (univ \ X) :=
  traceable_spectrum U X ⟨sym,adj⟩ loopless size path k

omit adj in
example (P : Finset V) (path : HasPath U P) (t : ℕ)
    (lo : cap U (univ \ P) < t) (hi : t + 1 ≤ cap U univ) :
    ∃ H, Orients U H ∧ (score H = t ∨ score H = t + 1) :=
  Track.path_no_consecutive U sym loopless P path t lo hi

omit adj in
example (path : HasPath U univ) (size : 2 ≤ Fintype.card V) :
    (∀ D, Orients U D → 2 ≤ score D ∧ score D ≤ cap U univ) ∧
    (∃ D, Orients U D ∧ score D = 2) ∧
    (∃ D, Orients U D ∧ score D = cap U univ) ∧
    ∀ t : ℕ, 2 ≤ t → t + 1 ≤ cap U univ →
      ∃ D, Orients U D ∧ (score D = t ∨ score D = t + 1) :=
  Track.traceable_no_consecutive U sym loopless path size

omit adj in
example (path : HasPath U univ) (size : 3 ≤ Fintype.card V) :
    ∃ D, Orients U D ∧ score D = 3 :=
  Bip.three U sym loopless path size

omit adj loopless in
example (part : V → Bool) (bip : ∀ u v, U u v → part u ≠ part v)
    (path : HasPath U univ) (size : 2 ≤ Fintype.card V) (k : ℕ) :
    (∃ D, Orients U D ∧ score D = k) ↔ 2 ≤ k ∧ k ≤ Fintype.card V :=
  Bip.traceable_bipartite_spectrum U sym part bip path size k

omit adj loopless in
example (part : V → Bool) (bip : ∀ u v, U u v → part u ≠ part v)
    (path : HasPath U univ) : Interval U :=
  Bip.traceable_bipartite_interval U sym part bip path

omit loopless in
example (pos : 1 ≤ (univ \ X).card) (big : (univ \ X).card + 1 < X.card) :
    (∃ D, Orients U D ∧ score D = 2) ↔
      X.card = 4 ∧ (univ \ X).card = 2 ∧ ∀ a ∉ X, ∀ b ∉ X, ¬ U a b :=
  Two.large_join_two U X ⟨sym,adj⟩ pos big

omit sym loopless adj in
example {ι : Type*} [DecidableEq ι] (p : V → ι) (i : ι)
    (part : ∀ v, v ∈ X ↔ p v = i)
    (largest : ∀ j, (univ.filter (fun v => p v = j)).card ≤ X.card)
    (pos : 1 ≤ (univ \ X).card) :
    (∀ k, 2 ≤ k → k ≤ Fintype.card V → ∃ D, Orients (fun a b => p a ≠ p b) D ∧ score D = k) ↔
      X.card ≤ (univ \ X).card + 1 ∨
        (X.card = 4 ∧ (univ \ X).card = 2 ∧ ∀ a ∉ X, ∀ b ∉ X, p a = p b) :=
  Two.multipartite_full p i X part largest pos
omit adj in
example [Nonempty V] :
    (∃ D, Orients U D ∧ score D = cap U univ - 1) ↔
      ∃ x y z : V, y ≠ z ∧ U x y ∧ U x z :=
  Rank.penultimate_iff U sym loopless

omit adj in
example (path : HasPath U univ)
    (cut : ∃ A : Set V, ∃ a ∈ A, ∃ b ∉ A, U a b ∧
      ∀ x ∈ A, ∀ y ∉ A, U x y → x = a ∧ y = b) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  Rank.traceable_bridge_spectrum U sym loopless path cut t

omit adj in
example (path : HasPath U univ) (leaf : ∃ q p, ∀ v, U q v ↔ v = p) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  Rank.traceable_leaf_spectrum U sym loopless path leaf t
omit adj in
example (H : Finset V) (path : HasPath U (univ \ H))
    {a b c d e f : V} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (ab : U a b) (bc : U b c) (ac : a ≠ c) (no : ¬ U a c)
    (hd : d ∈ H) (he : e ∈ H) (hf : f ∈ H)
    (de : U d e) (ef : U e f) (df : d ≠ f) (gap : ¬ U d f)
    (sep : ∀ u ∈ H, (u = a ∨ u = b ∨ u = c ∨ U u a ∨ U u b ∨ U u c) →
      ¬ (u = d ∨ u = e ∨ u = f ∨ U u d ∨ U u e ∨ U u f)) :
    ∃ D, Orients U D ∧ score D = cap U H :=
  Rank.separated_score U sym loopless H path ha hb hc ab bc ac no hd he hf de ef df gap sep rfl

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (H : Finset V)
    (suffix : ∀ x, x ∈ H ↔ Fintype.card V - H.card ≤ r x)
    (comparable : ∃ D, Orients U D ∧ TransitiveOn D H)
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ H.card) :
    ∃ E, Orients U E ∧ score E = t :=
  Rank.suffix_comparability_band U sym loopless ord H suffix comparable t lo hi

omit adj in
example (path : HasPath U univ)
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ min 4 (Fintype.card V)) :
    ∃ D, Orients U D ∧ score D = t :=
  Rank.traceable_through_four U sym loopless path t lo hi

omit adj in
example (path : HasPath U univ) (comparable : ∃ D, Orients U D ∧ TransitiveOn D univ)
    (size : 2 ≤ Fintype.card V) (t : ℕ) :
    (∃ E, Orients U E ∧ score E = t) ↔ 2 ≤ t ∧ t ≤ Fintype.card V :=
  Rank.traceable_comparability_spectrum U sym loopless path comparable size t
open scoped Classical in
omit adj in
example (path : HasPath U univ) (Δ : ℕ)
    (low : 2 ≤ Δ) (deg : ∀ x, (univ.filter (U x)).card ≤ Δ)
    (t : ℕ) (large : 3 * Δ^3 - 4 * Δ^2 + 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ E, Orients U E ∧ score E = t :=
  Rank.bounded_degree U sym loopless path Δ low deg t large hi

omit adj in
example (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (path : HasPath U univ) (size : 2 ≤ Fintype.card V) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  Rank.traceable_odd_girth_spectrum U sym loopless tri five path size t

omit adj in
example (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (path : HasPath U univ) : Interval U :=
  Rank.traceable_odd_girth_interval U sym loopless tri five path

omit adj in
example (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (path : HasPath U univ) (t : ℕ) (lo : 2 * (Fintype.card V - cap U univ) + 6 ≤ t)
    (hi : t ≤ cap U univ) : ∃ D, Orients U D ∧ score D = t :=
  Rank.triangle_high_band U sym loopless tri path t lo hi

open GPInterval.Rank

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (i j : ℕ)
    (li : 3 ≤ i) (lj : 3 ≤ j) (span : i + j ≤ Fintype.card V)
    (sep : ∀ x ∈ front r i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (left : ContainsP3 U (front r 3)) (right : ContainsP3 U (front (reverseRank r) 3))
    (t : ℕ) (lo : 2 ≤ t)
    (hi : t ≤ cap U (front r i) + cap U (front (reverseRank r) j)) :
    ∃ D, Orients U D ∧ score D = t :=
  anticomplete_scores U sym loopless ord i j li lj span sep left right t lo hi

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (i j : ℕ)
    (li : 3 ≤ i) (lj : 3 ≤ j) (span : i + j ≤ Fintype.card V)
    (short : Fintype.card V ≤ i + j + 2)
    (sep : ∀ x ∈ front r i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (left : ContainsP3 U (front r 3)) (right : ContainsP3 U (front (reverseRank r) 3))
    (t : ℕ) : (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  anticomplete_spectrum U sym loopless ord i j li lj span short sep left right t

omit adj in
example (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (path : HasPath U univ) (cut : ∃ z, DisconnectedOn U (univ.erase z)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  triangle_cut_vertex_spectrum U sym loopless tri path cut t

omit adj in
example {r : V → ℕ} (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (ord : PathOrder U univ r) (z w : V) (next : r z + 1 = r w)
    (cut : DisconnectedOn U ((univ.erase z).erase w)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  triangle_cut_pair_spectrum U sym loopless tri ord z w next cut t

omit adj in
example (path : HasPath U univ)
    (cut : ∃ z, DisconnectedOn U (univ.erase z)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  cut_vertex_spectrum U sym loopless path cut t

omit adj in
example (path : HasPath U univ)
    (cut : ∃ z, DisconnectedOn U (univ.erase z)) : Interval U :=
  cut_vertex_interval U sym loopless path cut
omit adj in
example (B : Finset V) (q : V)
    (connected : ∀ A ⊆ B, A.Nonempty → A ≠ B → ∃ x ∈ A, ∃ y ∈ B, y ∉ A ∧ U x y)
    (out : q ∉ B) (p3 : ContainsP3 U (insert q B)) :
    ∃ k : V → ℕ, (∀ u ∈ insert q B, ∀ v ∈ insert q B, k u = k v → u = v) ∧
      (∀ x ∈ B, k q < k x) ∧
      ∀ S ⊆ insert q B, ∀ D, Orients U D → TransitiveOn D S →
        (∀ u ∈ S, ∀ v ∈ S, D u v → k u < k v) →
        S.card < Pair.anchoredCap U q (insert q B) :=
  Pair.prescribed_order_connected sym loopless connected out p3

omit sym loopless adj in
example (A W : Finset V) (p q : V) (r : V → ℕ) (F : Arcs V)
    (base : Pair.Cut U A ∅ W p q r) (touch : ∃ x ∈ A, U x q)
    (o : Orients U F) (avoid : Pair.AvoidBound U F W p) (t : ℕ)
    (lo : scoreOn F W + 2 ≤ t) (hi : t ≤ scoreOn F W + cap U (A.erase p)) :
    ∃ D, Orients U D ∧ score D = t :=
  Pair.transfer_avoid base touch o avoid t lo hi

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (p q : V) (next : r p + 1 = r q)
    (cut : DisconnectedOn U ((univ.erase p).erase q)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  consecutive_pair_spectrum U sym loopless ord p q next cut t

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (p q : V) (next : r p + 1 = r q)
    (cut : DisconnectedOn U ((univ.erase p).erase q)) : Interval U :=
  consecutive_pair_interval U sym loopless ord p q next cut

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (p q : V) (first : r q = 0)
    (cut : DisconnectedOn U ((univ.erase q).erase p)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  endpoint_cut_spectrum U sym loopless ord p q first cut t

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (p q : V) (first : r q = 0)
    (cut : DisconnectedOn U ((univ.erase q).erase p)) : Interval U :=
  endpoint_cut_interval U sym loopless ord p q first cut

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r)
    (close : ∀ x y, r x + 1 = Fintype.card V → r y = 0 → U x y)
    (p q : V) (cut : DisconnectedOn U ((univ.erase q).erase p)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  hamiltonian_cut_spectrum U sym loopless ord close p q cut t

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r)
    (close : ∀ x y, r x + 1 = Fintype.card V → r y = 0 → U x y)
    (p q : V) (cut : DisconnectedOn U ((univ.erase q).erase p)) : Interval U :=
  hamiltonian_cut_interval U sym loopless ord close p q cut

open scoped Classical

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r)
    (close : ∀ x y, r x + 1 = Fintype.card V → r y = 0 → U x y)
    (degree : ∃ v, (univ.filter (U v)).card = 2) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  hamiltonian_degree_two_spectrum U sym loopless ord close degree t

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r)
    (close : ∀ x y, r x + 1 = Fintype.card V → r y = 0 → U x y)
    (degree : ∃ v, (univ.filter (U v)).card = 2) : Interval U :=
  hamiltonian_degree_two_interval U sym loopless ord close degree

omit adj in
example (B : Finset V) (q : V) (out : q ∉ B) :
    (∃ k : V → ℕ, (∀ u ∈ insert q B, ∀ v ∈ insert q B, k u = k v → u = v) ∧
      (∀ x ∈ B, k q < k x) ∧
      ∀ S ⊆ insert q B, ∀ D, Orients U D → TransitiveOn D S →
        (∀ u ∈ S, ∀ v ∈ S, D u v → k u < k v) → S.card < Pair.anchoredCap U q (insert q B)) ↔
    ContainsP3 U B ∨ ∃ x ∈ B, ∃ w ∈ B, U x q ∧ ¬ U w q ∧ U x w :=
  Pair.prescribed_order_iff sym loopless out

omit adj in
example (A : Finset V) (x p q : V) (s : V → ℕ)
    (ord : PathOrder U A s) (hp : p ∈ A) (first : s p = 0)
    (hx : x ∉ A) (hq : q ∉ A) (qx : q ≠ x) (neighbours : ∀ y, U x y ↔ y = p ∨ y = q)
    (p3 : ContainsP3 U ((univ \ A).erase x)) :
    ∃ D, Orients U D ∧ score D = cap U (univ \ A) :=
  Pair.degree_gate sym loopless ord hp first hx hq qx neighbours rfl p3

omit adj in
example (path : HasPath U univ) (k : ℕ)
    (bound : ∀ H : Finset V, (∀ a ∈ H, ∀ b ∈ H, a ≠ b → U a b) → H.card ≤ k)
    (degree : ∃ x, (univ.filter (U x)).card = 2)
    (t : ℕ) (lo : 3*k + 2 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  traceable_degree_two_band U sym loopless path bound degree t lo hi

omit adj in
example (path : HasPath U univ) (tri : ∀ u v w, U u v → U v w → ¬ U w u)
    (degree : ∃ x, (univ.filter (U x)).card = 2)
    (t : ℕ) (lo : 8 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  triangle_degree_two_band U sym loopless path tri degree t lo hi

omit adj in
example (s : V → ℕ) (ord : PathOrder U univ s) (tri : ∀ u v w, U u v → U v w → ¬ U w u)
    (i j : ℕ) (left : 3 ≤ i) (right : 3 ≤ j) (span : i+j ≤ Fintype.card V)
    (trans : ∃ D, Orients U D ∧ TransitiveOn D (front s i ∪ front (reverseRank s) j)) :
    ∃ D, Orients U D ∧ score D = i+j :=
  Pair.end_loss_pair sym loopless ord tri left right span trans

omit adj in
example (s : V → ℕ) (ord : PathOrder U univ s) (tri : ∀ u v w, U u v → U v w → ¬ U w u)
    (p x q a b : V) (px : s p + 1 = s x) (xq : s x + 1 = s q)
    (neighbours : ∀ y, U x y ↔ y = p ∨ y = q)
    (ap : s a ≤ s p) (qb : s q ≤ s b) (edge : U a b)
    (t : ℕ) (close : s a + reverseRank s b + 4 ≤ t) (hi : t < cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  Pair.short_detour sym loopless ord tri px xq neighbours ap qb edge close hi

omit adj in
example (path : HasPath U univ) (tri : ∀ u v w, U u v → U v w → ¬ U w u)
    (degree : ∃ x, (univ.filter (U x)).card = 2) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  traceable_triangle_degree_two_spectrum U sym loopless path tri degree t

omit adj in
example (path : HasPath U univ) (tri : ∀ u v w, U u v → U v w → ¬ U w u)
    (degree : ∃ x, (univ.filter (U x)).card = 2) : Interval U :=
  traceable_triangle_degree_two_interval U sym loopless path tri degree

omit adj in
example (H : Finset V) (path : HasPath U (univ \ H)) (out : H ≠ univ)
    (v : V) (hv : v ∈ H) (p3 : ContainsP3 U H)
    (cl : ¬ ContainsP3 U (H.erase v))
    (uniform : ∀ a ∈ H.erase v, ∀ b ∈ H.erase v, U a b → U v a → U v b) :
    ∃ D, Orients U D ∧ score D = H.card + 1 :=
  Pair.entry_clusters sym loopless path out v hv p3 cl uniform

omit adj in
example (H : Finset V) (path : HasPath U (univ \ H)) (big : 5 ≤ H.card)
    (conn : ∀ A ⊆ H, A.Nonempty → A ≠ H → ∃ x ∈ A, ∃ y ∈ H, y ∉ A ∧ U x y)
    (tr : ∃ D, Orients U D ∧ TransitiveOn D H)
    (missing : ∀ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ¬ U x y)
    (del : ∀ x ∈ H, ¬ Pair.Clique U (H.erase x)) : ∃ D, Orients U D ∧ score D = H.card :=
  Pair.connected_terminal sym loopless path big conn tr missing del

omit adj in
example (path : HasPath U univ) (degree : ∃ x, (univ.filter (U x)).card = 2) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  traceable_degree_two_spectrum U sym loopless path degree t

omit adj in
example (path : HasPath U univ) (degree : ∃ x, (univ.filter (U x)).card = 2) :
    Interval U :=
  traceable_degree_two_interval U sym loopless path degree

omit adj in
example (cl : Pair.Clique U X) (hom : ∀ a ∈ X, ∀ b ∈ X, ∀ y, y ∉ X → (U a y ↔ U b y))
    (big : 2 ≤ X.card) (p3 : ContainsP3 U (univ \ X)) (t : ℕ)
    (lo : cap U (univ \ X) < t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  Pair.twin_upper sym loopless cl hom big p3 t lo hi

omit adj in
example (p q x y : V) (ear : Pair.Ear U X p q) (hx : x ∈ X) (hy : y ∈ X) (xy : x ≠ y)
    (P : Finset V) (s : V → ℕ) (ord : PathOrder U P s) (dis : Disjoint X P)
    (hp : p ∈ P) (first : s p = 0) (later : q ∈ P → 0 < s q)
    (p3 : ContainsP3 U ((univ \ X) \ P)) :
    ∃ D, Orients U D ∧ score D = cap U (insert x (insert y ((univ \ X) \ P))) :=
  Pair.twin_gate sym loopless ear hx hy xy ord dis hp first later p3

omit adj in
example (path : HasPath U univ) (p q : V) (ne : X.Nonempty)
    (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (links : ∀ z ∈ X, ∀ v, U z v ↔ (v ∈ X ∧ v ≠ z) ∨ v = p ∨ v = q) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  traceable_ear_spectrum U sym loopless path X p q ne ⟨links, px, qx, pq⟩ t

omit adj in
example (path : HasPath U univ) (p q : V) (ne : X.Nonempty)
    (ear : Pair.Ear U X p q) : Interval U :=
  traceable_ear_interval U sym loopless path X p q ne ear

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (small : X.card ≤ 2)
    (cut : ∀ x ∈ X, ∀ y, U x y → y ∈ X ∨ y = p ∨ y = q) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  traceable_small_cut_spectrum U sym loopless path X p q pq px qx ne small cut t

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (small : X.card ≤ 2)
    (cut : ∀ x ∈ X, ∀ y, U x y → y ∈ X ∨ y = p ∨ y = q) : Interval U :=
  traceable_small_cut_interval U sym loopless path X p q pq px qx ne small cut

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (p q : V)
    (pq : r p + 1 < r q) (inside : ∀ z, z ∈ X ↔ r p < r z ∧ r z < r q)
    (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ cap U (univ \ X)) :
    ∃ D, Orients U D ∧ score D = t :=
  separated_middle U sym loopless ord X p q pq inside cut t lo hi

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    {s : V → ℕ} (ord : PathOrder U X s)
    (left : ∀ z ∈ X, s z = 0 → U p z) (right : ∀ z ∈ X, s z + 1 = X.card → U z q)
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ cap U (univ \ X)) :
    ∃ D, Orients U D ∧ score D = t :=
  traceable_block U sym loopless path X p q pq px qx ne cut ord left right t lo hi

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    {s : V → ℕ} (ord : PathOrder U X s)
    (induced : ∀ z ∈ X, ∀ v ∈ X, U z v → s z + 1 = s v ∨ s v + 1 = s z) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  traceable_path_component_spectrum U sym loopless path X p q pq px qx ne cut ord induced t

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    {s : V → ℕ} (ord : PathOrder U X s)
    (induced : ∀ z ∈ X, ∀ v ∈ X, U z v → s z + 1 = s v ∨ s v + 1 = s z) : Interval U :=
  traceable_path_component_interval U sym loopless path X p q pq px qx ne cut ord induced

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    (cl : Pair.Clique U X) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  traceable_clique_component_spectrum U sym loopless path X p q pq px qx ne cut cl t

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    (cl : Pair.Clique U X) : Interval U :=
  traceable_clique_component_interval U sym loopless path X p q pq px qx ne cut cl

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (small : X.card ≤ 3)
    (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  traceable_three_cut_spectrum U sym loopless path X p q pq px qx ne small cut t

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (small : X.card ≤ 3)
    (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q) : Interval U :=
  traceable_three_cut_interval U sym loopless path X p q pq px qx ne small cut

omit adj in
example (A B : Finset V) (q : V) (dis : Disjoint A B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ U x y) (qa : q ∉ A) (qb : q ∉ B)
    (left : ContainsP3 U A) (right : ContainsP3 U B)
    (outside : HasPath U (univ \ insert q (A ∪ B))) (t : ℕ)
    (lo : Pair.anchoredCap U q (insert q (A ∪ B)) ≤ t)
    (hi : t ≤ cap U (insert q (A ∪ B))) :
    ∃ E, Orients U E ∧ score E = t :=
  Pair.dual_score sym loopless dis sep qa qb left right outside lo hi

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (p q : V)
    (pq : r p + 1 < r q) (inside : ∀ z, z ∈ X ↔ r p < r z ∧ r z < r q)
    (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    (outside : 3 ≤ (univ \ X).card) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  separated_middle_spectrum U sym loopless ord X p q pq inside cut outside t

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    {s : V → ℕ} (ord : PathOrder U X s)
    (left : ∀ z ∈ X, s z = 0 → U p z) (right : ∀ z ∈ X, s z + 1 = X.card → U z q)
    (outside : 3 ≤ (univ \ X).card) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  traceable_block_spectrum U sym loopless path X p q pq px qx ne cut ord left right outside t

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    {s : V → ℕ} (ord : PathOrder U X s)
    (left : ∀ z ∈ X, s z = 0 → U p z) (right : ∀ z ∈ X, s z + 1 = X.card → U z q)
    (outside : 3 ≤ (univ \ X).card) : Interval U :=
  traceable_block_interval U sym loopless path X p q pq px qx ne cut ord left right outside

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q)
    (cut : ∃ C : Set V, ∃ a ∈ (univ.erase p).erase q, ∃ b ∈ (univ.erase p).erase q,
      a ∈ C ∧ b ∉ C ∧ ∀ x ∈ (univ.erase p).erase q, ∀ y ∈ (univ.erase p).erase q,
        U x y → (x ∈ C ↔ y ∈ C)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  two_cut_spectrum U sym loopless path p q pq cut t

omit adj in
example (path : HasPath U univ) (p q : V) (pq : p ≠ q)
    (cut : DisconnectedOn U ((univ.erase p).erase q)) : Interval U :=
  two_cut_interval U sym loopless path p q pq cut

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (p q : V)
    (start : r p = 0) (finish : r q + 1 = Fintype.card V)
    (far : ∀ k ≤ 6, ¬ Walk U k p q) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  distant_endpoints_spectrum U sym loopless ord p q start finish far t

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (p q : V)
    (start : r p = 0) (finish : r q + 1 = Fintype.card V)
    (far : ∀ k ≤ 6, ¬ Walk U k p q) : Interval U :=
  distant_endpoints_interval U sym loopless ord p q start finish far

omit sym loopless adj in
example (W : Finset V) (v : V) (P : Arcs V → Prop) (has : ∃ D, P D) :
    ∃ D, P D ∧ ∀ x ∈ W, ∀ E, P E →
      (∀ a b, a ≠ x → b ≠ x → (D a b ↔ E a b)) → (∀ a, ¬ E x a) →
      ∀ y ∈ W, v ≠ x → x ≠ y → v ≠ y → ¬ Between (restricted D W) v x y :=
  Pair.geo_potential W v P has

omit sym loopless adj in
example (D : Arcs V) (S W : Finset V) (x y : V)
    (gen : General D S) (hx : x ∈ S) (hy : y ∉ S) (mem : y ∈ W) (out : x ∉ W)
    (exit : ∀ a ∈ W, ∀ b, D a b → b = x ∨ b ∈ W)
    (clean : ∀ b ∈ S ∩ W, ∀ c ∈ W, y ≠ b → b ≠ c → y ≠ c →
      ¬ Between (restricted D W) y b c) :
    General (fun a b => (D a b ∧ (a ≠ y ∨ b ≠ x)) ∨ (a = x ∧ b = y)) (S.erase x) :=
  Pair.geo_reversal gen hx hy mem out exit clean

omit adj in
example (H : Finset V) (e : V)
    (path : ∃ r, PathOrder U (univ \ H) r)
    (conn : ¬ ∃ C : Set V, ∃ a ∈ H, ∃ b ∈ H, a ∈ C ∧ b ∉ C ∧
      ∀ x ∈ H, ∀ y ∈ H, U x y → (x ∈ C ↔ y ∈ C))
    (bad : ¬ ∃ D, Orients U D ∧ ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, D x y → D y z → D x z)
    (eh : e ∈ H)
    (cut : ∃ C : Set V, ∃ a ∈ H.erase e, ∃ b ∈ H.erase e, a ∈ C ∧ b ∉ C ∧
      ∀ x ∈ H.erase e, ∀ y ∈ H.erase e, U x y → (x ∈ C ↔ y ∈ C)) :
    ∃ D, Orients U D ∧ score D = cap U H :=
  Pair.terminal_cut sym loopless path conn bad eh cut

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (H : Finset V) (e : V)
    (suffix : ∀ x, x ∈ H ↔ Fintype.card V - H.card ≤ r x) (eh : e ∈ H)
    (cut : ∃ C : Set V, ∃ a ∈ H.erase e, ∃ b ∈ H.erase e, a ∈ C ∧ b ∉ C ∧
      ∀ x ∈ H.erase e, ∀ y ∈ H.erase e, U x y → (x ∈ C ↔ y ∈ C)) :
    ∃ D, Orients U D ∧ score D = cap U H :=
  Pair.suffix_cut_score sym loopless ord suffix eh cut

omit adj in
example (x a b c y : V) (t : ℕ) (lo : 5 ≤ t) (hi : t < cap U univ)
    (miss : ¬ ∃ D, Orients U D ∧ score D = t)
    (loss : ∃ f : V → ℕ, Function.Injective f ∧
      ∀ T ⊆ univ \ {x,a,b,c,y}, ∀ D, Orients U D → TransitiveOn D T →
        (∀ u ∈ T, ∀ v ∈ T, D u v → f u < f v) → T.card + 2 < t)
    (size : ({x,a,b,c,y} : Finset V).card = 5)
    (xa : U x a) (ab : U a b) (bc : U b c) (cy : U c y)
    (xb : ¬ U x b) (xc : ¬ U x c) (xy : ¬ U x y)
    (ac : ¬ U a c) (ay : ¬ U a y) (by' : ¬ U b y) :
    (∃ u, U x u ∧ U u c) ∧ (∃ v, U a v ∧ U v y) :=
  Pair.four_force ⟨sym, loopless, lo, hi, miss⟩ loss size xa ab bc cy xb xc xy ac ay by'

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (p q z : V)
    (pq : r p < r q) (qz : r q < r z) (C : Finset V)
    (split : ∀ x ∉ ({p,q,z} : Finset V), ∀ y ∉ ({p,q,z} : Finset V),
      U x y → (x ∈ C ↔ y ∈ C))
    (ci : ∀ x, r x < r p → x ∈ C) (cj : ∀ x, r z < r x → x ∉ C)
    (left : ∃ a b, r a < r p ∧ r b < r p ∧ a ≠ b ∧ ¬ U a b)
    (right : ∃ a b, r z < r a ∧ r z < r b ∧ a ≠ b ∧ ¬ U a b) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  refine three_cut_spectrum U sym loopless ord p q z pq qz C split ci cj ?_ ?_ t
  · obtain ⟨a,b,ha,hb,ne,gap⟩ := left
    exact fun cl => gap (cl _ (mem_front.mpr ha) _ (mem_front.mpr hb) ne)
  obtain ⟨a,b,ha,hb,ne,gap⟩ := right
  have last (v : V) (hv : r z < r v) : v ∈ front (reverseRank r) (reverseRank r z) := by
    have h : r v < Fintype.card V := by simpa using ord.lt v (mem_univ _)
    apply mem_front.mpr
    unfold reverseRank
    omega
  exact fun cl => gap (cl _ (last a ha) _ (last b hb) ne)

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (p q z : V)
    (pq : r p < r q) (qz : r q < r z) (C : Finset V)
    (split : Pair.ThreeSplit U C {p,q,z})
    (ci : ∀ x, r x < r p → x ∈ C) (cj : ∀ x, r z < r x → x ∉ C)
    (left : ¬ Pair.Clique U (front r (r p)))
    (right : ¬ Pair.Clique U (front (reverseRank r) (reverseRank r z))) : Interval U :=
  three_cut_interval U sym loopless ord p q z pq qz C split ci cj left right

omit loopless adj in
example (H : Finset V) (e : V) (t : ℕ) (D : Arcs V)
    (miss : ¬ ∃ E, Orients U E ∧ score E = t)
    (o : Orients U D) (closed : ∀ a ∈ H, ∀ b, D a b → b ∈ H)
    (small : scoreOn D (univ \ H) ≤ 2) (high : t ≤ score D) (he : e ∈ H) :
    ∃ E, Orients U E ∧ (∀ a b, a ∉ H ∨ b ∉ H → (E a b ↔ D a b)) ∧
      t < score E ∧ ∀ x ∈ H, ¬ E x e := by
  have no : Bip.Missing U t := fun E oe eq => miss ⟨E,oe,eq⟩
  obtain ⟨E,oe,same,hi,src⟩ := Pair.source_force sym no o closed small high he
  refine ⟨E,oe,same,lt_of_le_of_ne hi (no E oe).symm,?_⟩
  intro x xh xe
  exact (oe x e).2.1 xe (src x xh ((sym _ _).mp ((oe _ _).1 xe)))

omit loopless adj in
example (H : Finset V) (e : V) (t : ℕ) (D : Arcs V)
    (miss : Bip.Missing U t) (o : Orients U D) (r : V → ℕ) (ord : PathOrder U (univ \ H) r)
    (rank : Ranked D (univ \ H) r (univ \ H).card) (high : t ≤ score D) (he : e ∈ H) :
    ∃ E, Orients U E ∧ Ranked E (univ \ H) r (univ \ H).card ∧
      (∀ a b, a ∉ H ∨ b ∉ H → (E a b ↔ D a b)) ∧
      t ≤ score E ∧ ∀ x ∈ H, U e x → E e x := by
  obtain ⟨E,s,same,hi,src⟩ :=
    Pair.source_state sym miss (show Bip.State U H D from ⟨o,r,ord,rank⟩) high he
  refine ⟨E,s.o,⟨rank.lt,rank.onto,?_,?_⟩,same,hi,src⟩
  · exact fun a ha b hb eq => (same a b (Or.inr (mem_sdiff.mp hb).2)).mpr
      (rank.next a ha b hb eq)
  exact fun a b hb h => rank.step a b hb ((same a b (Or.inr (mem_sdiff.mp hb).2)).mp h)

omit adj in
example (H : Finset V) (e v z : V) (he : e ∈ H) (hv : v ∈ H) (hz : z ∈ H)
    (ev : U e v) (vz : U v z) (ne : e ≠ z) (ez : ¬ U e z) :
    ∃ r : V → ℕ, Function.Injective r ∧ (∀ x ∈ H, x ≠ e → r e < r x) ∧
      ∀ S ⊆ H, ∀ D, Orients U D → TransitiveOn D S →
        (∀ x ∈ S, ∀ y ∈ S, D x y → r x < r y) →
        ∃ M ⊆ H, S ⊆ M ∧ e ∈ M ∧ Pair.Anchored U e M ∧ M.card = S.card + 1 :=
  Pair.anchor_extension sym loopless he hv hz ev vz ne ez

omit adj in
example (H : Finset V) (e : V) (path : HasPath U (univ \ H)) (he : e ∈ H)
    (miss : ¬ ∃ D, Orients U D ∧ score D = cap U H) :
    ∃ M ⊆ H, e ∈ M ∧ M.card = cap U H ∧
      ∃ E, Orients U E ∧ TransitiveOn E M ∧ ∀ x ∈ M, ¬ E e x := by
  obtain ⟨M,sub,em,⟨E,o,tr,sink⟩,size⟩ :=
    Pair.compulsory_anchor sym loopless path (fun D o eq => miss ⟨D,o,eq⟩) he
  exact ⟨M,sub,em,size,E,o,tr,sink em⟩

omit adj in
example (H : Finset V) (e : V) (path : HasPath U (univ \ H)) (he : e ∈ H)
    (miss : Bip.Missing U (cap U H)) : Pair.anchoredCap U e H = cap U H :=
  Pair.compulsory_cap sym loopless path miss he

omit adj in
example (H : Finset V) (e : V) (path : HasPath U (univ \ H)) (he : e ∈ H)
    (bad : ∀ M ⊆ H, e ∈ M → Pair.Anchored U e M → M.card < cap U H) :
    ∃ D, Orients U D ∧ score D = cap U H :=
  Pair.anchor_score sym loopless path he bad

omit adj in
example (H S T : Finset V) (e : V) (path : HasPath U (univ \ H)) (he : e ∈ H)
    (good : ∃ D, Orients U D ∧ TransitiveOn D (H.erase e))
    (sh : S ⊆ H) (th : T ⊆ H) (meet : S ∩ T ⊆ {e})
    (bad : ∀ A, A = S ∨ A = T → e ∈ A ∧ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
      U e a ∧ U a b ∧ U b c ∧ U c d ∧ U d e ∧ ¬ U e b ∧ ¬ U a c ∧ ¬ U b d ∧ ¬ U e c) :
    ∃ D, Orients U D ∧ score D = cap U H := by
  have obstruction (A) (h : A = S ∨ A = T) : ¬ Pair.Anchored U e A := by
    obtain ⟨ea,a,ha,b,hb,c,hc,d,hd,x,y,z,w,r,p,q,j,k⟩ := bad A h
    exact Pair.anchor_path_obstruction sym ea ha hb hc hd x y z w r p q j k
  exact Pair.anchor_obstructions sym loopless path he good sh th meet
    (obstruction S (Or.inl rfl)) (obstruction T (Or.inr rfl))
omit adj [DecidableEq V] in
example (path : HasPath U univ) (size : 2 ≤ Fintype.card V) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  traceable_spectrum U sym loopless path size t

omit adj [DecidableEq V] in
example (path : HasPath U univ) (D E : Arcs V) (od : Orients U D) (oe : Orients U E)
    (t : ℕ) (lo : score D ≤ t) (hi : t ≤ score E) : ∃ F, Orients U F ∧ score F = t :=
  traceable_interval U sym loopless path D E od oe t lo hi

omit sym loopless adj in
example {t : ℕ} {J B N : Finset V} {e : V} {r : V → ℕ}
    (ctx : Pair.Top.Exterior U t J B) (ord : PathOrder U B r)
    (he : e ∈ B) (first : r e = 0) (tight : cap U (insert e J) = t)
    (nbor : ∀ x, x ∈ N ↔ x ∈ J ∧ U e x) :
    ¬ ContainsP3 U N ∧ ∀ v ∈ J, v ∉ N → ¬ ∃ i ∈ N, U v i :=
  Pair.Top.pivot_components ctx ord he first tight nbor

omit adj in
example {J B K : Finset V} {r : V → ℕ} {e : V}
    (ord : PathOrder U B r) (cover : B = univ \ J) (he : e ∈ B) (first : r e = 0)
    (step : cap U J + 1 = cap U (insert e J))
    (rest : ∃ a ∈ J, ∃ b ∈ J, ∃ c ∈ J, U a b ∧ U b c ∧ a ≠ c ∧ ¬ U a c)
    (sub : K ⊆ insert e J) (mem : e ∈ K)
    (conn : ¬ ∃ C : Set V, ∃ a ∈ K, ∃ b ∈ K, a ∈ C ∧ b ∉ C ∧
      ∀ x ∈ K, ∀ y ∈ K, U x y → (x ∈ C ↔ y ∈ C))
    (seed : ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, U a b ∧ U b c ∧ a ≠ c ∧ ¬ U a c) :
    ∃ D, Orients U D ∧ score D = cap U (insert e J) :=
  touch_step sym loopless ord cover he first step rest sub mem conn seed

omit adj in
example {B K : Finset V} {r : V → ℕ} {e : V}
    (ord : PathOrder U B r) (he : e ∈ B) (first : r e = 0) (sub : K ⊆ univ \ B)
    (conn : ¬ ∃ C : Set V, ∃ a ∈ K, ∃ b ∈ K, a ∈ C ∧ b ∉ C ∧
      ∀ x ∈ K, ∀ y ∈ K, U x y → (x ∈ C ↔ y ∈ C))
    (seed : ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, U a b ∧ U b c ∧ a ≠ c ∧ ¬ U a c)
    (edge : ∃ x ∈ K, U e x) (t : ℕ)
    (lo : cap U (univ \ B) < t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  path_touch_upper sym loopless ord he first sub conn seed edge t lo hi

omit adj in
example {B : Finset V} {r : V → ℕ} {a b c : V}
    (ord : PathOrder U B r) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (ra : r a = 0) (rb : r b = 1) (rc : r c = 2) (gap : ¬ U a c)
    (t : ℕ) (lo : cap U (univ \ B) + 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  path_triple_upper sym loopless ord ha hb hc ra rb rc gap t lo hi

omit adj in
example {a b z : V} (path : HasPath U (univ \ {z})) (za : U z a) (zb : U z b)
    (ab : a ≠ b) : ∃ D, Orients U D ∧ score D = 3 :=
  Pair.Top.apex_three sym loopless path za zb ab

omit adj in
example {z : V} {r : V → ℕ} (ord : PathOrder U (univ \ {z}) r)
    {t : ℕ} (lo : 3 ≤ t) (hi : t ≤ cap U univ) (miss : Bip.Missing U t) :
    Pair.Clique U (Pair.before (univ \ {z}) r (t-2)) ∧
      ∀ x ∈ Pair.before (univ \ {z}) r (t-2), ¬ U z x :=
  Pair.Top.apex_end sym loopless rfl ord lo hi miss

omit sym loopless adj [DecidableEq V] in
example {D : Arcs V} {z : V} (src : ∀ v, ¬ D v z) (small : score D ≤ 2)
    (nonempty : Fintype.card V ≠ 2 ∨ ∃ v, D z v) :
    ∃ r, PathOrder D univ r ∧ r z = 0 ∧ ∀ v, Two.Geo D z v (r v) :=
  source_geodesic_order src small nonempty

omit adj loopless [DecidableEq V] in
example {D : Arcs V} {z v : V} (o : Orients U D) (small : score D ≤ 2) (edge : U z v)
    (extreme : (∀ u, ¬ D u z) ∨ (∀ u, ¬ D z u)) :
    ∃ r, PathOrder U univ r ∧ r z = 0 :=
  extreme_geodesic_path sym o small edge extreme

omit adj [DecidableEq V] in
example (z c : V) (zc : U z c) (leaf : ∀ v, U z v → v = c) :
    (∃ D, Orients U D ∧ score D = 2) ↔ HasPath U univ :=
  leaf_two_iff U sym loopless z c zc leaf

omit adj in
example (z c : V) (zc : U z c) (leaf : ∀ v, U z v → v = c)
    (path : HasPath U (univ \ {z})) (t : ℕ) (lo : 3 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  omitted_leaf_band U sym loopless z c zc leaf path t lo hi

omit adj in
example (z c : V) (zc : U z c) (leaf : ∀ v, U z v → v = c)
    (path : HasPath U (univ \ {z})) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔
      2 ≤ t ∧ t ≤ cap U univ ∧ (t = 2 → HasPath U univ) :=
  omitted_leaf_spectrum U sym loopless z c zc leaf path t

omit adj in
example (z c : V) (zc : U z c) (leaf : ∀ v, U z v → v = c)
    (path : HasPath U (univ \ {z})) : Interval U :=
  omitted_leaf_interval U sym loopless z c zc leaf path

omit sym loopless adj [DecidableEq V] in
example (t : ℕ) :
    (∃ D, Orients Pair.Top.CycleLeaf.graph D ∧ score D = t) ↔ 3 ≤ t ∧ t ≤ 9 :=
  Pair.Top.CycleLeaf.spectrum t

omit sym loopless adj in
example (D : Arcs V) (z : V) (dead : ∀ u v, D u v → u ≠ z ∧ v ≠ z) :
    score D = scoreOn D (univ \ {z}) + 1 :=
  isolated_score D z dead

omit adj in
example (z : V) (path : HasPath U (univ \ {z})) (isol : ∀ v, ¬ U z v) (t : ℕ) (lo : 3 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  omitted_isolated_band U sym loopless z isol path t lo hi

omit adj in
example (z : V) (path : HasPath U (univ \ {z})) (t : ℕ) (lo : 3 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  omitted_vertex_band U sym loopless z path t lo hi

omit adj in
example (z : V) (path : HasPath U (univ \ {z})) : ∀ D E, Orients U D → Orients U E → ∀ t, score D ≤ t → t ≤ score E →
    ∃ F, Orients U F ∧ score F = t :=
  omitted_vertex_interval U sym loopless z path

omit sym loopless adj [DecidableEq V] in
example {m : ℕ} (hm : 4 ≤ m) (p : V → Fin m) (onto : Function.Surjective p)
    (edges : ∀ a b, U a b ↔ Copies.Next m (p a) (p b) ∨ Copies.Next m (p b) (p a))
    (sparse : ∀ a b c d, a ≠ b → p a = p b → c ≠ d → p c = p d → ¬ U a c) :
    ∃ a, 2 ≤ a ∧ a ≤ Fintype.card V - m%2 ∧ ∀ k,
      (∃ D, Orients U D ∧ score D = k) ↔ a ≤ k ∧ k ≤ Fintype.card V - m%2 :=
  Copies.cycle_spectrum_of_surjective hm p onto edges sparse

omit sym loopless adj [DecidableEq V] in
example {m : ℕ} (C : Copies.Cycle V m) (h : ∀ i < m, (C.fiber i).card ≤ 2) (k : ℕ) :
    C.HasScore k ↔ 2 ≤ k ∧ k ≤ Fintype.card V - m%2 := C.doubled_spectrum h k

omit sym loopless adj [DecidableEq V] in
example (h : ℕ) (hh : 3 ≤ h) :
    (∀ k, (Copies.alternating h hh).HasScore k ↔ 2 ≤ k ∧ k ≤ 3*h) ∧
    (∀ P, Copies.PathCover (Copies.alternating h hh).graph P → h ≤ P.card) ∧
    ∃ P, Copies.PathCover (Copies.alternating h hh).graph P ∧ P.card = h :=
  Copies.alternating_spectrum h hh

omit sym loopless adj [DecidableEq V] in
example {m : ℕ} (C : Copies.Cycle V m) : ∃ i j k, C.Top i j k := C.exists_top

omit sym loopless adj [DecidableEq V] in
example {m i j k : ℕ} (C : Copies.Cycle V m) (hm : 5 ≤ m) (top : C.Top i j k)
    (big : 2 ≤ C.size i) (t : ℕ) :
    (∃ D, Orients C.graph D ∧ score D = t) ↔
      (if C.size j < C.size i ∧ C.size i % 2 = 0 ∧ C.size j % 2 = 0 ∧
        2 * C.size k ≤ C.size j ∧ (m = 5 ∨ 3 ≤ min (Copies.cw m i j) (Copies.cw m j i))
      then (C.size i + C.size j)/2
      else min (C.size i) ((C.size i + C.size j + 2)/2)) ≤ t ∧ t ≤ Fintype.card V - m%2 := by
  have h := C.exact_spectrum hm top t
  rw [C.formula hm top big] at h
  exact h

omit sym loopless adj [DecidableEq V] in
example {m i j k : ℕ} (C : Copies.Cycle V m) (hm : 5 ≤ m) (top : C.Top i j k) :
    (∃ D, Orients C.graph D ∧ score D = 2) ↔ C.size i ≤ 2 := C.score_two_iff hm top

omit sym loopless adj [DecidableEq V] in
example {m i j k : ℕ} (C : Copies.Cycle V m) (hm : 5 ≤ m) (top : C.Top i j k)
    (big : 2 ≤ C.size i) (one : C.size j = 1) (t : ℕ) :
    (∃ D, Orients C.graph D ∧ score D = t) ↔ (C.size i + 1)/2 + 1 ≤ t ∧ t ≤ Fintype.card V - m%2 :=
  C.one_enlarged hm top big one t

omit adj in
example (z : V) (path : HasPath U (univ \ {z})) (touch : ∃ v, U z v)
    (s : ℕ) (lo : 3 ≤ s) (hi : s ≤ Fintype.card V)
    (ends : ∀ r, PathOrder U (univ \ {z}) r →
      Pair.Clique U (Pair.before (univ \ {z}) r (s-2)) ∧
      ∀ x ∈ Pair.before (univ \ {z}) r (s-2), ¬ U z x) :
    ∃ D S, Orients U D ∧ (∀ x, ¬ D z x) ∧ General D S ∧ z ∈ S ∧
      S.card = s ∧ score D = s :=
  Pair.Top.apex_selected_sink sym loopless z path touch s lo hi ends

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (hom : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, U a b ↔ U a c)
    (z : V) (hz : z ∈ B) (D : Arcs V) (o : Orients U D)
    (into : ∀ a ∈ A, ∀ b ∈ B, U a b → D a b) :
    score D = max (scoreOn D A) (Pair.Top.sinkScore U D A z + scoreOn D B) :=
  Pair.Top.module_score ⟨sym,loopless,cover,dis,hom⟩ hz o into

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (hom : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, U a b ↔ U a c)
    (path : HasPath U A) (bn : B.Nonempty)
    (t : ℕ) (lo : cap U B + 2 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  module_upper_band U sym loopless A B cover dis hom path bn t lo hi

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (hom : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, U a b ↔ U a c)
    (path : HasPath U A) (other : HasPath U B) (touch : ∃ a ∈ A, ∃ b ∈ B, U a b)
    (t : ℕ) (lo : 3 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  traceable_module_band U sym loopless A B cover dis hom path other touch t lo hi

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (hom : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, U a b ↔ U a c)
    (path : HasPath U A) (other : HasPath U B) :
    ∀ D E, Orients U D → Orients U E → ∀ t, score D ≤ t → t ≤ score E →
      ∃ F, Orients U F ∧ score F = t :=
  traceable_module_interval U sym loopless A B cover dis hom path other

omit sym loopless adj [DecidableEq V] in
example (T : Finset (Fin 7)) (path : HasPath Pair.Top.ThreeArms.graph T) : T.card ≤ 5 :=
  Pair.Top.ThreeArms.path_bound T path

omit sym loopless adj [DecidableEq V] in
example (t : ℕ) :
    (∃ D, Orients Pair.Top.ThreeArms.graph D ∧ score D = t) ↔ 3 ≤ t ∧ t ≤ 7 :=
  Pair.Top.ThreeArms.spectrum t

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ U x b ∧ U y a)
    (D : Arcs V) (o : Orients U D) (into : ∀ x ∈ A, ∀ y ∈ B, U x y → D x y) :
    score D = max (max (scoreOn D A + Pair.Top.awayScore U (Bip.rev D) B a)
        (Pair.Top.awayScore U D A b + scoreOn (Bip.rev D) B))
      (Pair.Top.sinkScore U D A b + Pair.Top.sinkScore U (Bip.rev D) B a) :=
  Pair.Top.split_score ⟨sym,loopless,cover,dis,ha,hb,ab,cross⟩ o into

omit adj in
example (A B Z C : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (bn : B.Nonempty)
    (t : ℕ) (lo : cap U B + 2 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  split_upper_band U sym loopless A B Z C cover dis cross path bn t lo hi

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ U x b ∧ U y a)
    (path : HasPath U A) (other : HasPath U B)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U B + 1)
    (miss : ∀ F, Orients U F → score F ≠ t) (E : Arcs V) (e : Orients U E) :
    max (scoreOn E B) (Pair.Top.sinkScore U E B a + 1) ≠ t - 1 := by
  obtain ⟨small,large⟩ := Pair.Top.split_reduce
    ⟨sym,loopless,cover,dis,ha,hb,ab,cross⟩ path other hard t lo hi miss e
  have := Pair.Top.sinkScore_le U E (disjoint_left.mp dis ha)
  omega

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ U x b ∧ U y a)
    (path : HasPath U A) (other : HasPath U B) (hi : 4 ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = 4 :=
  Pair.Top.split_four ⟨sym,loopless,cover,dis,ha,hb,ab,cross⟩ path other hi

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ U x b ∧ U y a)
    (path : HasPath U A) (other : HasPath U B)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b)
    (one : ∀ y ∈ B, U y a → y = b) (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  Pair.Top.split_hard ⟨sym,loopless,cover,dis,ha,hb,ab,cross⟩ path other hard t lo hi (.inl one)

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (only : ∀ x ∈ A, ∀ y ∈ B, U x y → x = a ∧ y = b)
    (D : Arcs V) (o : Orients U D) (two : score D ≤ 2) :
    HasPath U univ :=
  bridge_two_path sym loopless cover dis ha hb ab only o two

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (only : ∀ x ∈ A, ∀ y ∈ B, U x y → x = a ∧ y = b)
    (path : HasPath U A) (other : HasPath U B)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  bridge_parts_band U sym loopless A B cover dis a b ha hb ab only path other t lo hi

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (only : ∀ x ∈ A, ∀ y ∈ B, U x y → x = a ∧ y = b)
    (path : HasPath U A) (other : HasPath U B) :
    ∀ D E, Orients U D → Orients U E → ∀ t, score D ≤ t → t ≤ score E →
      ∃ F, Orients U F ∧ score F = t :=
  bridge_parts_interval U sym loopless A B cover dis a b ha hb ab only path other

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ U x b ∧ U y a)
    (path : HasPath U A) (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b)
    (x : V) (hx : x ∈ A) (xb : U x b) (xa : x ≠ a) :
    ∃ D, Orients U D ∧ scoreOn D A = 3 ∧ Pair.Top.sinkScore U D A b = 3 :=
  Pair.Top.four_triple ⟨sym,loopless,cover,dis,ha,hb,ab,cross⟩ path hard
    (fun h => xa (h x hx xb))

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ U x b ∧ U y a)
    (path : HasPath U A) (other : HasPath U B)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b)
    (x : V) (hx : x ∈ A) (xb : U x b) (xa : x ≠ a)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  Pair.Top.four_hard ⟨sym,loopless,cover,dis,ha,hb,ab,cross⟩ path other hard
    (fun h => xa (h x hx xb)) t lo hi

omit adj in
example (A B Z C : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (za : Z ⊆ A) (cb : C ⊆ B) (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (other : HasPath U B) (left : 2 ≤ Z.card) (right : 2 ≤ C.card)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  split_multiple_band U sym loopless A B Z C cover dis za cb cross path other left right t lo hi

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ U x b ∧ U y a)
    (path : HasPath U A) (only : ∀ x ∈ A, U x b → x = a) (size : 4 ≤ A.card)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b) :
    ∃ D, Orients U D ∧ scoreOn D A ≤ 3 ∧
      (3 ≤ Pair.Top.sinkScore U D A b ∨ 2 ≤ Pair.Top.awayScore U D A b) :=
  Pair.Top.single_good ⟨sym,loopless,cover,dis,ha,hb,ab,cross⟩ path only size hard

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ U x b ∧ U y a)
    (path : HasPath U A) (other : HasPath U B)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  Pair.Top.split_band ⟨sym,loopless,cover,dis,ha,hb,ab,cross⟩ path other t lo hi

omit adj in
example (A B Z C : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (za : Z ⊆ A) (cb : C ⊆ B) (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (other : HasPath U B) (left : Z.Nonempty) (right : C.Nonempty)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  split_parts_band U sym loopless A B Z C cover dis za cb cross path other left right t lo hi

omit sym loopless adj [DecidableEq V] in
example (D : Arcs V) (small : score D ≤ 2)
    (cut : ∀ u v, v ∈ X → D u v → u ∈ X)
    (x y : V) (hx : x ∈ X) (hy : y ∉ X) (edge : D x y) :
    ∃ r, PathOrder D X r ∧ r x + 1 = X.card :=
  directed_cut_order small cut hx hy edge

omit sym loopless adj [DecidableEq V] in
example (D : Arcs V) (small : score D ≤ 2)
    (cut : ∀ u v, v ∈ X → D u v → u ∈ X)
    (x y : V) (hx : x ∈ X) (hy : y ∉ X) (edge : D x y) :
    ∃ r, PathOrder D univ r ∧ r x + 1 = r y ∧ r y = X.card :=
  directed_cut_path small cut hx hy edge

omit sym loopless adj [DecidableEq V] in
example (D : Arcs V) (o : Orients U D) (small : score D ≤ 2)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ x ∈ S, ∃ y ∉ S, U x y) :
    (∀ a b, ∃ n, Walk D n a b) ∨ HasPath U univ :=
  strong_or_path o small conn

omit loopless adj [DecidableEq V] in
example (D : Arcs V) (o : Orients U D) (small : score D ≤ 2)
    (conn : ¬ DisconnectedOn U univ) :
    (∀ a b, ∃ n, Walk D n a b) ∨ HasPath U univ :=
  strong_or_path_connected sym o small conn

omit adj [DecidableEq V] in
example (A B : Finset V) (z : V) (za : z ∈ A) (zb : z ∈ B)
    (only : ∀ u ∈ A, u ∈ B → u = z) (span : ∀ u, u ∈ A ∨ u ∈ B)
    (edges : ∀ u v, U u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (left : ∃ u ∈ A, u ≠ z) (right : ∃ v ∈ B, v ≠ z)
    (conn : ¬ DisconnectedOn U univ) (path : HasPath U A)
    (D : Arcs V) (o : Orients U D) (small : score D ≤ 2) :
    ∃ E, Orients U E ∧ score E = 3 :=
  cut_vertex_three ⟨sym,loopless,za,zb,only,span,edges,left,right⟩ conn path o small

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (path : HasPath U A) (other : HasPath U B) (z : V)
    (cut : DisconnectedOn U (univ.erase z)) :
    ∃ H K, Joint U H K z ∧ HasPath U H :=
  Joint.of_partition sym loopless cover dis path other cut

omit adj in
example (A B : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (path : HasPath U A) (other : HasPath U B) (z : V)
    (conn : ¬ DisconnectedOn U univ) (cut : DisconnectedOn U (univ.erase z))
    (D : Arcs V) (o : Orients U D) (small : score D ≤ 2) :
    ∃ E, Orients U E ∧ score E = 3 :=
  cut_parts_three sym loopless conn cut cover dis path other o small

omit adj in
example (A B Z C : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (za : Z ⊆ A) (cb : C ⊆ B) (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (other : HasPath U B) (left : Z.Nonempty) (right : C.Nonempty)
    (z : V) (cut : DisconnectedOn U (univ.erase z)) : Interval U :=
  cut_split_interval U sym loopless A B Z C cover dis za cb cross path other left right z cut

omit adj in
example (A B Z C : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (za : Z ⊆ A) (cb : C ⊆ B) (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (left : Z.Nonempty) (right : 2 ≤ C.card)
    (s : V → ℕ) (order : PathOrder U B s) (h : V) (hc : h ∈ C) (last : s h + 1 = B.card)
    (D : Arcs V) (o : Orients U D) (low : score D ≤ 2) :
    ∃ E, Orients U E ∧ score E = 3 :=
  split_contact_end_right_three U sym loopless A B Z C cover dis za cb cross path left right
    ⟨s,order,h,hc,last⟩ D o low

omit adj in
example (A B Z C : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (za : Z ⊆ A) (cb : C ⊆ B) (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (other : HasPath U B) (left : 2 ≤ Z.card) (right : 2 ≤ C.card)
    (endpoint : (∃ r, PathOrder U A r ∧ ∃ a ∈ Z, r a + 1 = A.card) ∨
      (∃ s, PathOrder U B s ∧ ∃ b ∈ C, s b + 1 = B.card))
    (D : Arcs V) (o : Orients U D) (two : score D = 2) :
    ∃ E, Orients U E ∧ score E = 3 :=
  split_contact_end_three U sym loopless A B Z C cover dis za cb cross path other left right
    endpoint D o two

omit adj in
example (A B Z C : Finset V) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (za : Z ⊆ A) (cb : C ⊆ B) (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (other : HasPath U B) (left : 2 ≤ Z.card) (right : 2 ≤ C.card)
    (endpoint : (∃ r, PathOrder U A r ∧ ∃ a ∈ Z, r a + 1 = A.card) ∨
      (∃ s, PathOrder U B s ∧ ∃ b ∈ C, s b + 1 = B.card)) : Interval U :=
  split_contact_end_interval U sym loopless A B Z C cover dis za cb cross path other left right
    endpoint
LEAN
lean --version | grep -F 'version 4.35.0,'
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M2200 -DwarningAsError=true -o "$module.olean" "$module.lean"
    case "$module" in
        GPShortJoins|GPLongJoins|GPValueTwo) prefix=GPInterval.Two ;;
        *) prefix=GPInterval ;;
    esac
    awk -v ns="$prefix" '
        /^namespace GPInterval\./ {ns=$2}
        /^namespace Cycle$/ {ns="GPInterval.Copies.Cycle"}
        /^end Cycle$/ {ns="GPInterval.Copies"}
        {sub(/^@\[simp\][[:space:]]+/, "")}
        /^theorem / {print "#print axioms " ns "." $2}
    ' "$module.lean" >> Audit.lean
done
test "${#modules[@]}" -eq 291
grep -Fxq '#print axioms GPInterval.Rank.Pair.Top.mem_remaining' Audit.lean
test "$(grep -c '^example ' Audit.lean)" -eq 144
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 1022
lean -j1 -M2200 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 1022
echo 'Checked 144 conclusions and 1022 axiom reports.'
leanchecker -v "${modules[@]}"
