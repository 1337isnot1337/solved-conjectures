#!/usr/bin/env bash
# From lean/ with the repository's pinned dependencies available, run
# lake env bash ../research/generalized-stars/verify_suffix.sh
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
modules=(SuffixLoss SuffixEntropy SuffixChain SuffixFibers SuffixSubmodular SuffixSupport SuffixBridge
         SuffixPowers SuffixObstruction SuffixGrowth SuffixLower SuffixCode SuffixScale SuffixBounds
         StarDefs StarAvoid StarRoutes StarRows StarCounts StarPack StarThin StarEmbed
         StarPathCount StarOrder StarTrimming StarHost StarTransfer StarConstruct StarUpper
         StarBlocks StarMaxima StarGreedy StarGreedySuffix
         StarFirstDefs StarFirstCost StarFirstGreedy StarFirstExposure
         StarFirstClosure StarFirstLower StarFirst
         StarLocal StarWalk StarSteiner StarStability
         StarCliques StarCliquePacking StarCycle StarCliqueDefect StarTriple
         StarConvex StarPointwise StarNeighborhood StarRounding StarResidual StarResidue
         StarPuncture StarDeletion StarStrict StarRigid StarRigidLink StarVariable
         StarOneSmall StarSingle StarComplete StarLeftover StarRoundedEquality StarRoundedHost
         StarRigidity StarFortyEight StarHostRank StarHostRankSharp StarHostRankWidth
         StarRoundedCliques StarRankPuncture StarFortyEightRank
         StarTwentyThree StarSixtyFour StarRoundedExamples StarVertexBlocks StarVertexCliques
         StarBeyondDefs StarBeyondOverlap StarBeyondPrivate StarBeyondSize StarBeyondMissing
         StarBeyondHit StarBeyondUpper StarBeyondWidth StarBeyond StarBeyondVertex
         StarFourLocal StarFour StarSevenOverlap StarSevenTight StarSevenBlock
         StarSevenDefs StarSevenGrouping StarSevenIncidence StarSevenNine StarSevenPattern
         StarSevenCubic StarSevenBound StarShadowTransfer StarSeven StarSevenExample
         StarExceptionalPairs StarGoodBlocks
         StarStrictLYM StarKKShadow StarKKEquality StarKKNext StarVertexDegree
         StarVertexMaximum StarVertexExtend StarVertexPeel StarVertexRecurrence
         StarVertexGround StarVertexTest
         StarTenDefs StarTenTriangles StarTenDense StarTenInternal
         StarTenCrossing StarTenPairs StarTenPeel StarTen
         StarElevenDefs StarElevenBase StarElevenDelete StarElevenFive StarElevenFan
         StarElevenSupport StarElevenNeighbors StarElevenAvoid StarElevenRemoval StarElevenCompact
         StarElevenLift StarElevenDense StarElevenAverage StarElevenGroup StarElevenSmall
         StarElevenCommon StarElevenPairs StarElevenOutside StarElevenTen StarElevenBound
         StarEleven StarEqualPeel StarEqualGlue StarEqualGroupDefs StarEqualGroupRim StarEqualGroup
         StarEqualLightPairs StarEqualLight StarEqualTwinFan StarEqualTwin
         StarEqualLowCover StarEqualLowCount StarEqualLow StarEqualNonadjTypes
         StarEqualNonadjCount StarEqualNonadj StarEqualSpace StarEqualOverlapDefs
         StarEqualOverlapInc StarEqualOverlapLocal StarEqualOverlap StarEqualCentreDefs
         StarEqualCentreDegree StarEqualCentreLink StarEqualCentre StarEqualPaired
         StarEqualLightPattern StarEqual StarEqualExampleData StarEqualExample
         StarEqualGroupIsoPairs StarEqualGroupIsoModel StarEqualGroupIsoLabels
         StarEqualSideIsoTen StarEqualGroupIso StarEqualSideIso StarEqualCanonical
         StarEqualSevenData StarEqualSeven StarEqualSevenOnly
         SuffixSmallerDefs SuffixSmallerSets SuffixSmallerAverage SuffixSmallerLoss
         SuffixSmallerClosed SuffixSmallerStep SuffixSmallerChain SuffixSmallerRelation
         SuffixSmallerArithmetic SuffixSmallerFamily SuffixSmallerBounds SuffixSmallerBoundsLower
         SuffixSmallerBoundsMax SuffixSmallerBoundsLong
         StarFourTailDefs StarFourTailBlocks StarFourTailSingle
         StarFourTailZero StarFourTailFirst StarFourTailSecond
         StarFourTailStructure StarFourSystemCount StarFourSystem
         GSFourLowerSums GSFourLowerOrder GSFourLower
         StarFourTransferCosts StarFourTransferUpper StarFourTransfer
         StarNestedSelection StarNestedCost StarNested
         StarNestedLower
         StarExtraRows StarExtraCost StarSplitOrder
         StarExtraOrder StarExtraMax StarExtraCode
         StarExtraLower StarPacking
         StarSharpDefs
         StarSharpMiss StarSharpColumn StarSharpOne
         StarSharpRatio StarSharpPath StarSharpNested
         StarSharpNestedRules StarSharpNestedBase StarSharpNestedEqual
         StarSharpNestedStrict StarNestedSharp StarSharpWidth
         StarSharpPair StarSharpMarch StarSharpSeed
         StarSharpTable StarSharpFinite StarSharpLarge
         StarExtraSharp
         StarGreedyDefs StarGreedyCommon
         StarGreedyCover StarGreedyUnion StarGreedyForced
         StarGreedyPrice StarGreedySelection StarGreedyReduction
         StarGreedySharp
         StarFirstAnyDefs StarFirstAnyValue StarFirstAnyEligible
         StarFirstSingleton StarFirstAnyReach StarFirstAnyMixed
         StarFirstAnyCount StarFirstAnyMate StarFirstAnyPairs
         StarFirstAny StarFirstAnyOdd StarFirstAnyLower
         StarFirstAnyTwo StarFirstAnyLast StarFirstAnyUpper
         StarFirstAnyEndpoint StarFirstAnyPacking StarFirstAnyTransfer)
cd "$work"
export LEAN_PATH="$PWD:${LEAN_PATH:?Run under lake env from lean/}"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.35.0,'
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
lean -j1 -M5000 -DwarningAsError=true --stdin <<'LEAN'
import SuffixBounds
import StarUpper
import StarMaxima
import StarGreedySuffix
import StarFirst
import StarRigidity
import StarFortyEight
import StarRoundedExamples
import StarVertexCliques
import StarBeyondVertex
import StarSevenExample
import StarFortyEightRank
import StarHostRankSharp
import StarHostRankWidth
import StarGoodBlocks
import StarShadowTransfer
import StarVertexTest
import StarTen
import StarEqual
import StarEqualExample
import StarEqualSevenOnly
import StarCliqueDefect
import StarTriple
import StarCliquePacking
import StarCycle
open Finset

-- This check spells out both numerical bounds and every support witness.
-- No separate assumptions on entropy or on a set selection lemma are used.
example {V A : Type*} [DecidableEq V] [DecidableEq A] [Fintype V] [Fintype A]
    (R : Finset (V → A)) (ne : R.Nonempty) (n : ℕ) (size : Fintype.card A ≤ n)
    (q : ℕ × ℕ) (tail : List (ℕ × ℕ)) (hm : q.1 ≤ Fintype.card V)
    (large : let p := min (Fintype.card V - q.1 + 1) q.1
             ((Fintype.card V : ℝ) - p) * Real.log n + p * Real.log q.2 < Real.log R.card)
    (steps : (q :: tail).IsChain fun (a b : ℕ × ℕ) =>
      0 < b.1 ∧ b.1 < a.1 ∧ 0 < b.2 ∧ b.2 ≤ a.2 ∧ a.2 ≤ n ∧
        max (((Fintype.card V : ℝ) - a.1) * Real.log n + a.1 * Real.log a.2)
          (((Fintype.card V : ℝ) - 1) * Real.log n + Real.log a.2 -
            ((a.1 : ℝ) - 1) * (Real.log a.2 - Real.log b.2) / ((a.1 - b.1 : ℕ) : ℝ)) < Real.log R.card) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = univ ∧ ∀ v ∈ q :: tail,
      (l.drop (Fintype.card V - v.1)).length = v.1 ∧
      ∀ i ∈ l.drop (Fintype.card V - v.1), ∃ x ∈ R,
        v.2 < ((R.filter (fun y =>
          ∀ j ∈ (l.take (Fintype.card V - v.1)).toFinset, x j = y j)).image (fun y => y i)).card := by
  have expand (P : Finset V) (x : V → A) :
      Stars.fiber R P x = R.filter (fun y => ∀ j ∈ P, x j = y j) := by
    ext y
    rw [Stars.mem_fiber, mem_filter]
    rfl
  simpa only [expand] using Stars.relation_order R ne n size q tail hm large steps

-- Restate the obstruction in reduction.md using one-based positions.
section
variable (r n : ℕ) (d : ℕ → ℕ)

def obstructs (R : Finset (Fin r → Fin n)) : Prop :=
  ∀ l : List (Fin r), l.Nodup → l.toFinset = univ →
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ r ∧ 1 < d i ∧
    ∃ y, l[j-1]? = some y ∧ ∀ x ∈ R,
      ((R.filter fun z => ∀ w ∈ (l.take i).toFinset, x w = z w).image
        fun z => z y).card ≤ ∏ k ∈ Ico i j, d k

example (R : Finset (Fin r → Fin n)) :
    Stars.Obstructing R d ↔ obstructs r n d R := by
  have expand (P : Finset (Fin r)) (x : Fin r → Fin n) :
      Stars.fiber R P x = R.filter (fun y => ∀ j ∈ P, x j = y j) := by
    ext y
    rw [Stars.mem_fiber, mem_filter]
    rfl
  simp only [Stars.Obstructing, obstructs, Fintype.card_fin, expand, Stars.blockProduct]

variable (a : ℕ) (tail : List ℕ)
  (pos : ∀ k ∈ Ico 1 r, 0 < d k)
  (sorted : (a :: tail).Pairwise (· < ·))
  (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
include pos sorted active

example (R : Finset (Fin r → Fin n)) (small : (∏ k ∈ Ico a r, d k) ≤ n)
    (obs : Stars.Obstructing R d) :
    let p := min (a + 1) (r - a)
    R.card ≤ n ^ (r - p) * (∏ k ∈ Ico a r, d k) ^ p ∨
    (∃ i ∈ a :: tail, R.card ≤ n ^ i * (∏ k ∈ Ico i r, d k) ^ (r - i)) ∨
    ∃ i j, List.IsInfix [i,j] (a :: tail) ∧
      R.card ^ (j - i) * d i ^ (r - i - 1) ≤ (n ^ (r - 1) * ∏ k ∈ Ico i r, d k) ^ (j - i) :=
  Stars.obstruction_bound R r n d a tail (Fintype.card_fin r) (Fintype.card_fin n).le
    pos sorted active small obs

variable (late : r - a ≤ a + 1)
  (growth : ∀ i j, List.IsInfix [i,j] (a :: tail) →
    n ^ (j - i) ≤ d i * (∏ k ∈ Ico i r, d k) ^ (j - i))
include late growth

example (small : (∏ k ∈ Ico a r, d k) ≤ n) :
    (∃ R : Finset (Fin r → Fin n), Stars.Obstructing R d ∧
      n ^ a * (∏ k ∈ Ico a r, d k) ^ (r - a) ≤ (2 * r) ^ a * R.card) ∧
    (∀ S : Finset (Fin r → Fin n), Stars.Obstructing S d →
      S.card ≤ n ^ a * (∏ k ∈ Ico a r, d k) ^ (r - a)) :=
  Stars.relation_bounds r n d a tail pos sorted active late growth small

example (B : Type*) [Field B] [Fintype B] (enough : r ≤ Fintype.card B)
    (eq : n = Fintype.card B * ∏ k ∈ Ico a r, d k) :
    IsGreatest {m : ℕ | ∃ R : Finset (Fin r → Fin n), Stars.Obstructing R d ∧ R.card = m}
      (n ^ a * (∏ k ∈ Ico a r, d k) ^ (r - a)) :=
  Stars.relation_exact r n d a tail pos sorted active late growth B enough eq
end


-- A nontrivial exact example with two consecutive splits.
def degrees (i : ℕ) : ℕ := if i = 3 then 7 else if i = 4 then 2 else 1

example : IsGreatest {m : ℕ | ∃ R : Finset (Fin 7 → Fin 98),
    Stars.Obstructing R degrees ∧ R.card = m} 36156831872 := by
  have q : Stars.blockProduct degrees 3 7 = 14 := by decide +kernel
  have pos (k : ℕ) (_ : k ∈ Ico 1 7) : 0 < degrees k := by
    unfold degrees
    split_ifs <;> decide
  have active (k : ℕ) : k ∈ [3,4] ↔ 1 ≤ k ∧ k < 7 ∧ 1 < degrees k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, degrees]
    split_ifs <;> omega
  have gap (i j : ℕ) (adj : List.IsInfix [i,j] [3,4]) :
      98 ^ (j - i) ≤ degrees i * Stars.blockProduct degrees i 7 ^ (j - i) := by
    have eq := adj.sublist.eq_of_length rfl
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨rfl, rfl⟩ := eq
    rw [q]
    decide
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have th := Stars.relation_exact 7 98 degrees 3 [4] pos (by decide) active (by decide)
    gap (ZMod 7) (by rw [ZMod.card]) (by rw [ZMod.card, q])
  rw [q] at th
  exact th

-- Direct hypergraph statements, with uniformity and constants expanded.
open Stars Finset

example {A : Type*} [DecidableEq A] [Fintype A] (E : Finset (Finset A))
    (r n : ℕ) (d : ℕ → ℕ) (a : ℕ) (tail : List ℕ)
    (size : Fintype.card A ≤ n) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (sorted : (a :: tail).Pairwise (· < ·))
    (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : (∏ k ∈ Ico a r, d k) ≤ n)
    (uniform : ∀ e ∈ E, e.card = r) (free : ¬ ∃ U, Branch E d r ∅ U) :
    let c := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    let p := min (a + 1) (r - a)
    E.card ≤ c * (n ^ (r - p) * (∏ k ∈ Ico a r, d k) ^ p) ∨
    (∃ i ∈ a :: tail, E.card ≤ c * (n ^ i * (∏ k ∈ Ico i r, d k) ^ (r - i))) ∨
    ∃ i j, List.IsInfix [i,j] (a :: tail) ∧
      E.card ^ (j - i) * d i ^ (r - i - 1) ≤
        (c * n ^ (r - 1) * (∏ k ∈ Ico i r, d k)) ^ (j - i) :=
  direct_any E r n d a tail size pos sorted active small uniform free

example (r n : ℕ) (d : ℕ → ℕ) (a : ℕ) (tail : List ℕ) (room : r ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (sorted : (a :: tail).Pairwise (· < ·))
    (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : (∏ k ∈ Ico a r, d k) ≤ n) (late : r - a ≤ a + 1)
    (growth : ∀ i j, List.IsInfix [i,j] (a :: tail) →
      n ^ (j - i) ≤ d i * (∏ k ∈ Ico i r, d k) ^ (j - i)) :
    let c := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    let m := n^a * (∏ k ∈ Ico a r, d k)^(r-a)
    (∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = r) → (¬ ∃ U, Branch E d r ∅ U) →
      E.card ≤ c*m) ∧
    (∃ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = r) ∧ (¬ ∃ U, Branch E d r ∅ U) ∧
      m ≤ (2*r)^r * r.choose a * E.card) :=
  direct_bounds r n d a tail room pos sorted active small late growth

example {r i n : ℕ} (d : ℕ → ℕ) (lo : 1 ≤ i) (hi : i < r)
    (split : 1 < blockProduct d i r) (pos : ∀ k ∈ Ico 1 r, 0 < d k) (room : r ≤ n) :
    ∃ E : Finset (Finset (Fin n)), Uniform E r ∧ ¬ HasStar E r d ∧
      n^i * (min n (∑ j ∈ Ico i r, blockProduct d i (j+1)))^(r-i) ≤
        (2*r)^r * r.choose i * E.card :=
  direct_lower d lo hi split pos room

example {r i n p T : ℕ} (d : ℕ → ℕ) (lo : 1 ≤ i) (hi : i < r)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (hp : 0 < p) (fit : r * (p*T) ≤ n)
    (small : (r-i)*T < ∑ j ∈ Ico i r, blockProduct d i (j+1)) :
    ∃ E : Finset (Finset (Fin n)), Uniform E r ∧ ¬ HasStar E r d ∧
      p ^ i * T ^ r ≤ r.choose i * E.card :=
  packing_lower d lo hi pos hp fit small

example (r n : ℕ) (d : ℕ → ℕ) (room : r ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (split : ∃ i ∈ Ico 1 r, 1 < d i) :
    let u := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    let v := (2*r)^r * (4*r.factorial)^r.factorial
    (∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = r) → (¬ ∃ U, Branch E d r ∅ U) →
      ∃ R : Finset (Fin r → Fin n), Obstructing R d ∧ E.card ≤ u * R.card) ∧
    (∀ R : Finset (Fin r → Fin n), Obstructing R d →
      ∃ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = r) ∧ (¬ ∃ U, Branch E d r ∅ U) ∧
        R.card ≤ v * E.card) :=
  finite_reduction r n d room pos split

-- An obstruction in the greedy order bounds every step up to its target.
example (r n : ℕ) (d : ℕ → ℕ) (R : Finset (Fin r → Fin n)) (obs : Obstructing R d) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ r ∧ 1 < d i ∧
      R.card ≤ n^(r-(j-i)) * (min n (∏ k ∈ Ico i j, d k))^(j-i) :=
  greedy_obstruction_bound R r n d (Fintype.card_fin r) (Fintype.card_fin n).le obs

example (r n : ℕ) (d : ℕ → ℕ) :
    relationMaximum r n d ≤ ((Ico 1 r).filter fun i => 1 < d i).sup fun i =>
      (Ioc i r).sup fun j => n^(r-(j-i)) * (∏ k ∈ Ico i j, d k)^(j-i) :=
  greedy_relation_maximum r n d

example {A : Type*} [DecidableEq A] [Fintype A] (E : Finset (Finset A))
    (r n : ℕ) (d : ℕ → ℕ) (size : Fintype.card A ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (split : ∃ i ∈ Ico 1 r, 1 < d i)
    (uniform : ∀ e ∈ E, e.card = r) (free : ¬ ∃ U, Branch E d r ∅ U) :
    let u := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ r ∧ 1 < d i ∧
      E.card ≤ u * (n^(r-(j-i)) * (min n (∏ k ∈ Ico i j, d k))^(j-i)) :=
  greedy_star_bound E r n d size pos split uniform free

-- Only the last degree has to be maximal. All suffix products may exceed n.
example (r n : ℕ) (d : ℕ → ℕ) (room : r ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (split : ∃ i ∈ Ico 1 r, 1 < d i)
    (last : ∀ k ∈ Ico 1 r, d k ≤ d (r-1)) :
    let u := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    let f := ((Ico 1 r).filter fun i => 1 < d i).sup fun i =>
      n^i * (min n (∏ k ∈ Ico i r, d k))^(r-i)
    starMaximum r n d ≤ u * relationMaximum r n d ∧
      relationMaximum r n d ≤ f ∧ f ≤ (4*r)^r * starMaximum r n d :=
  greedy_suffix_bounds room pos split last

example (r n : ℕ) (d : ℕ → ℕ) (room : r ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (split : ∃ i ∈ Ico 1 r, 1 < d i)
    (mono : MonotoneOn d (Set.Ico 1 r)) (fit : (∏ k ∈ Ico 1 r, d k) ≤ n) :
    let f := ((Ico 1 r).filter fun i => 1 < d i).sup fun i =>
      n^i * (∏ k ∈ Ico i r, d k)^(r-i)
    relationMaximum r n d ≤ f ∧ f ≤ (4*r)^r * starMaximum r n d := by
  have h := (greedy_suffix_bounds room pos split (lastDegreeMaximal_of_monotone mono)).2
  rw [suffixMaximum_of_fits pos fit] at h
  exact h

-- In (2,2,1,1,1,2) the first two degrees have greater product than the last two.
def greedyDegrees (i : ℕ) : ℕ := if i ≤ 2 ∨ i = 6 then 2 else 1

example : (∏ k ∈ Ico 5 7, greedyDegrees k) < (∏ k ∈ Ico 1 3, greedyDegrees k) ∧
    relationMaximum 7 16 greedyDegrees ≤ 33554432 := by
  have h := greedy_suffix_bounds (r := 7) (n := 16) (d := greedyDegrees)
    (by decide) (by decide +kernel) (by decide +kernel)
    (by unfold LastDegreeMaximal; decide +kernel)
  exact ⟨by decide +kernel, h.2.1.trans (by unfold suffixMaximum; decide +kernel)⟩

-- The first degree is arbitrary. Only the degrees from level two
-- onward must be at most the final one.
example (r n : ℕ) (d : ℕ → ℕ) (hr : 3 ≤ r) (room : r ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (split : ∃ i ∈ Ico 1 r, 1 < d i)
    (last : ∀ k ∈ Ico 2 r, d k ≤ d (r-1)) (fit : (∏ k ∈ Ico 1 r, d k) ≤ n) :
    let u := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    let v := (2*r)^r * (4*r.factorial)^r.factorial
    let s := ((Ico 1 r).filter fun i => 1 < d i).sup fun i =>
      n^i * (∏ k ∈ Ico i r, d k)^(r-i)
    let m := (Ico 2 r).sup fun i =>
      n^(r-i) * (∏ k ∈ Ico 1 i, d k)^(i-1) * ∏ k ∈ Ico 1 (i+1), d k
    starMaximum r n d ≤ u * relationMaximum r n d ∧
      relationMaximum r n d ≤ max s m ∧
      max s m ≤ max ((4*r)^r) v * starMaximum r n d := by
  have h := greedy_first_bounds hr room pos split last
  change blockProduct d 1 r ≤ n at fit
  rw [firstMaximum, ite_eq_left fit, suffixMaximum_of_fits pos fit] at h
  exact h

example (r n : ℕ) (d : ℕ → ℕ) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (split : ∃ i ∈ Ico 1 r, 1 < d i) (full : n ≤ ∏ k ∈ Ico 1 r, d k) :
    relationMaximum r n d = n^r :=
  first_full_relation pos split full

example (r n i : ℕ) (d : ℕ → ℕ) (lo : 2 ≤ i) (hi : i < r) (split : 1 < d 1)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (fit : (∏ k ∈ Ico 1 r, d k) ≤ n) :
    ∃ R : Finset (Fin r → Fin n), Obstructing R d ∧
      R.card = n^(r-i) * (∏ k ∈ Ico 1 i, d k)^(i-1) * ∏ k ∈ Ico 1 (i+1), d k :=
  first_marked_lower lo hi split pos fit

-- The marked pair gives a strictly larger term than every suffix.
def firstDegrees (i : ℕ) : ℕ := if i = 1 then 6 else if i = 6 then 2 else 1

example : suffixMaximum 7 17 firstDegrees = 50761728 ∧
    relationMaximum 7 17 firstDegrees = 51114852 := by
  have suffix : suffixMaximum 7 17 firstDegrees = 50761728 := by decide +kernel
  have marked : firstMaximum 7 17 firstDegrees = 51114852 := by decide +kernel
  have strict : suffixMaximum 7 17 firstDegrees < firstMaximum 7 17 firstDegrees := by
    rw [suffix, marked]
    decide
  exact ⟨suffix, (first_relation_exact (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) strict).trans marked⟩

-- Equation (2) on the finite maxima, with the factors expanded.
example (r n : ℕ) (d : ℕ → ℕ) (room : r ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (split : ∃ i ∈ Ico 1 r, 1 < d i) :
    let u := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    let v := (2*r)^r * (4*r.factorial)^r.factorial
    (starMaximum r n d ≤ u * relationMaximum r n d ∧
      relationMaximum r n d ≤ v * starMaximum r n d) ∧
    (n ≤ relationMaximum r n d ∧ 0 < starMaximum r n d) :=
  ⟨maxima_reduction r n d room pos split, maxima_nonempty r n d room pos split⟩

example {i k r n : ℕ} (K : Type*) [Field K] [Fintype K] (d : ℕ → ℕ)
    (pos : ∀ j ∈ Ico 1 r, 0 < d j) (lo : 1 ≤ i) (hi : i < r) (rk : r ≤ k)
    (enough : k ≤ Fintype.card K) (fit : k * Fintype.card K ≤ n)
    (small : k-i < ∑ j ∈ Ico i r, blockProduct d i (j+1)) :
    ((Fintype.card K)^i + (if i = 1 then 0 else k)) * k.choose r ≤ starMaximum r n d :=
  polynomial_maximum_lower K d pos lo hi rk enough fit small

-- Exact under the pair link condition, a lower bound for the star alone.
example : linkMaximum 4 49 2 5 = 1960 ∧ 1960 ≤ starMaximum 4 49 (fun _ => 2) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have eq : linkMaximum 4 49 2 5 = 1960 :=
    plane_maximum (q := 7) (r := 4) (ZMod 7) (ZMod.card 7) (by decide) (by decide)
  exact ⟨eq, eq.ge.trans (linkMaximum_le (i := 2) (r := 4) (n := 49) (t := 5)
    (fun _ => 2) (fun _ _ => by decide)
    (by decide) (by decide) (by decide))⟩

section
variable {A : Type*} [DecidableEq A] [Fintype A] {r i t : ℕ} {E H : Finset (Finset A)}

example (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    (Uniform E r ∧ ShortLinks E i t ∧
      E.card * r.choose i = (Fintype.card A).choose i * t.choose (r-i)) ↔
    ∃ B, IsSteiner B i (i+t) ∧ E = B.biUnion (powersetCard r) :=
  steiner_iff gap fit

example {n : ℕ} (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    linkMaximum r n i t * r.choose i = n.choose i * t.choose (r-i) ↔
    ∃ B : Finset (Finset (Fin n)), IsSteiner B i (i+t) :=
  linkMaximum_eq_iff_steiner gap fit

example (cap : ShortLinks E i t) (u : Uniform E r)
    (gap : i+2 ≤ r) (fit : r-i ≤ t) :
    ∃ B : Finset (Finset A), Uniform B (i+t) ∧
      (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard i) ∧
      B.biUnion (powersetCard r) ⊆ E ∧
      (powersetCard i univ \ B.biUnion (powersetCard i)).card ≤
        (i+t).choose i * linkDeficit E r i t ∧
      (E \ B.biUnion (powersetCard r)).card ≤
        ((i+t).choose r - 1) * linkDeficit E r i t :=
  ShortLinks.stability cap u gap fit

example (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    (Uniform H (i+1) ∧ (∀ P : Finset A, P.card = i → linkDegree H P ≤ t) ∧
      (cliques H i r).card * r.choose i = (Fintype.card A).choose i * t.choose (r-i)) ↔
    ∃ B, IsSteiner B i (i+t) ∧ H = B.biUnion (powersetCard (i+1)) :=
  clique_steiner_iff gap fit

example (u : Uniform H (i+1))
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t)
    (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    let E := cliques H i r
    let D := linkDeficit E r i t
    ∃ B : Finset (Finset A), Uniform B (i+t) ∧
      (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard i) ∧
      B.biUnion (powersetCard r) ⊆ E ∧ B.biUnion (powersetCard (i+1)) ⊆ H ∧
      (powersetCard i univ \ B.biUnion (powersetCard i)).card ≤ (i+t).choose i * D ∧
      (E \ B.biUnion (powersetCard r)).card ≤ ((i+t).choose r - 1) * D ∧
      (H \ B.biUnion (powersetCard (i+1))).card ≤ (i+t).choose (i+1) * D :=
  clique_stability u degree gap fit

example (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    (Uniform H (i+1) ∧ (∀ P : Finset A, P.card = i → linkDegree H P ≤ t) ∧
      (cliques H i r).card * (i+t).choose (i+1) = H.card * (i+t).choose r) ↔
    ∃ B : Finset (Finset A), Uniform B (i+t) ∧
      (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard i) ∧
      H = B.biUnion (powersetCard (i+1)) :=
  clique_packing_iff gap fit

example :
    Uniform cycle4 2 ∧
    (∀ P : Finset (Fin 4), P.card = 1 → linkDegree cycle4 P ≤ 2) ∧
    (cliques cycle4 1 2).card * Nat.choose 2 1 =
      (Fintype.card (Fin 4)).choose 1 * Nat.choose 2 (2-1) ∧
    (cliques cycle4 1 2).card * Nat.choose 3 2 = cycle4.card * Nat.choose 3 2 ∧
    (¬ ∃ B : Finset (Finset (Fin 4)), Uniform B 3 ∧
      (↑B : Set (Finset (Fin 4))).PairwiseDisjoint (powersetCard 1) ∧
      cycle4 = B.biUnion (powersetCard 2)) ∧
    (¬ ∃ B, IsSteiner B 1 3 ∧ cycle4 = B.biUnion (powersetCard 2)) :=
  cycle4_endpoint
end

section
variable {A : Type*} [DecidableEq A] [Fintype A] {r i t : ℕ} {E H : Finset (Finset A)}

example (u : Uniform H (i+1))
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t)
    (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    let E := cliques H i r
    let B := cliques H i (i+t)
    let D := H.card * (i+t).choose r - E.card * (i+t).choose (i+1)
    let m := (H \ B.biUnion (powersetCard (i+1))).card
    let e := (E \ B.biUnion (powersetCard r)).card
    Uniform B (i+t) ∧ (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard i) ∧
      B.biUnion (powersetCard r) ⊆ E ∧ B.biUnion (powersetCard (i+1)) ⊆ H ∧
      m * (i+t).choose r = D + e * (i+t).choose (i+1) ∧
      m * (i+t).choose r ≤ D + ((i+t).choose r - 1) * (r.choose i * D) ∧
      m ≤ r.choose i * D :=
  clique_edge_stability u degree gap fit

example :
    (∃ B : Finset (Finset (Fin 13)), IsSteiner B 2 4 ∧
      (B.biUnion (powersetCard 3)).card = 52) ∧
    ∃ H : Finset (Finset (Fin 13)), Uniform H 3 ∧
      (∀ P : Finset (Fin 13), P.card = 2 → linkDegree H P = 2) ∧
      H.card = 52 ∧ (cliques H 2 3).card = 52 ∧
      ¬ ∃ B : Finset (Finset (Fin 13)), Uniform B 4 ∧ H = B.biUnion (powersetCard 3) :=
  triple_endpoint
end

section
variable {A : Type*} [DecidableEq A] [Fintype A] {r i t : ℕ} {E H : Finset (Finset A)}

example (cap : ShortLinks E (i+1) t)
    (u : Uniform E r) (gap : i+3 ≤ r) :
    E.card * r.choose i ≤ (Fintype.card A).choose i * rounded (Fintype.card A-i) (t+1) (r-i) :=
  ShortLinks.rounded_bound cap u gap

example {B : Finset (Finset A)} (design : IsSteiner B (i+1) (i+1+t)) (z : A)
    (gap : i+3 ≤ r) (fit : r ≤ i+1+t) :
    let E := puncture B z r
    Uniform E r ∧ ShortLinks E (i+1) t ∧ (∀ e ∈ E, z ∉ e) ∧
    E.card * r.choose i = (Fintype.card A - 1).choose i *
      rounded (Fintype.card A - 1 - i) (t+1) (r-i) :=
  IsSteiner.deleted design z gap fit

example {B : Finset (Finset A)} (design : IsSteiner B (i+1) (i+1+t)) (z : A)
    (gap : i+3 ≤ r) (fit : r ≤ i+1+t) :
    let H := puncture B z (i+2)
    Uniform H (i+2) ∧ (∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t) ∧
    (∀ e ∈ H, z ∉ e) ∧ cliques H (i+1) r = puncture B z r :=
  IsSteiner.deleted_cliques design z gap fit

example (z : A) (gap : i+3 ≤ r) (fit : r ≤ i+t)
    (rem : (Fintype.card A - 1 - i) % (t+1) = t) :
    (Uniform E r ∧ ShortLinks E (i+1) t ∧ (∀ e ∈ E, z ∉ e) ∧
      E.card * r.choose i = (Fintype.card A - 1).choose i *
        rounded (Fintype.card A - 1 - i) (t+1) (r-i)) ↔
    ∃ D, IsSteiner D (i+1) (i+1+t) ∧ E = puncture D z r :=
  punctured_iff z gap fit rem

example (z : A) (gap : i+3 ≤ r) (fit : r ≤ i+t)
    (rem : (Fintype.card A - 1 - i) % (t+1) = t) :
    (Uniform H (i+2) ∧ (∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t) ∧
      (∀ e ∈ H, z ∉ e) ∧ (cliques H (i+1) r).card * r.choose i =
        (Fintype.card A - 1).choose i * rounded (Fintype.card A - 1 - i) (t+1) (r-i)) ↔
    ∃ D, IsSteiner D (i+1) (i+1+t) ∧ H = puncture D z (i+2) :=
  punctured_cliques_iff z gap fit rem

example :
    IsGreatest {m : ℕ | ∃ E : Finset (Finset (Fin 49)), Uniform E 4 ∧ ShortLinks E 2 5 ∧
      (∀ e ∈ E, 0 ∉ e) ∧ E.card = m} 1800 :=
  forty_eight_links

example :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin 49)), Uniform H 3 ∧
      (∀ P : Finset (Fin 49), P.card = 2 → linkDegree H P ≤ 5) ∧
      (∀ e ∈ H, 0 ∉ e) ∧ (cliques H 2 4).card = m} 1800 :=
  forty_eight_cliques
end

-- Expand the two possible block sizes, the cover and the full-block count.
section
variable {A : Type*} [DecidableEq A] {V : Finset A}
    {B E : Finset (Finset A)} {i t r : ℕ}

example :
    RoundedBlocks V B i t r ↔
      (∀ X ∈ B, X ⊆ V) ∧
      (∀ X ∈ B, X.card = i+1+t ∨ X.card = i +
        (if (V.card-i)%(t+1) < r-i then 1 else (V.card-i)%(t+1))) ∧
      (∀ P : Finset A, P ⊆ V → P.card = i+1 → ∃! X, X ∈ B ∧ P ⊆ X) ∧
      (∀ P : Finset A, P ⊆ V → P.card = i →
        (B.filter fun X => P ⊆ X ∧ X.card = i+1+t).card = (V.card-i)/(t+1)) :=
  ⟨fun d => ⟨d.inside, d.shapes, d.cover, d.count⟩,
    fun ⟨sub, shapes, cover, count⟩ => ⟨sub, shapes, cover, count⟩⟩

example (gap : i+3 ≤ r) (fit : r ≤ i+1+t) :
    (Uniform E r ∧ ShortLinks E (i+1) t ∧ (∀ e ∈ E, e ⊆ V) ∧
      E.card * r.choose i = V.card.choose i *
        (((V.card-i)/(t+1)) * (t+1).choose (r-i) + ((V.card-i)%(t+1)).choose (r-i))) ↔
    ∃ B, RoundedBlocks V B i t r ∧ E = B.biUnion (powersetCard r) :=
  rounded_iff gap fit

example (d : RoundedBlocks V B i t r) (gap : i+3 ≤ r)
    (large : r-i ≤ (V.card-i)%(t+1)) (P : Finset A) (pv : P ⊆ V) (hp : P.card = i) :
    ∃! X, X ∈ B ∧ P ⊆ X ∧ X.card = i + ((V.card-i)%(t+1)) :=
  d.unique_short gap large P pv hp
end

-- Check the support criterion with the numerical threshold expanded.
section
variable {A : Type*} [DecidableEq A] [Fintype A] {i j r s t D : ℕ}
    {B H : Finset (Finset A)}

example (space : i+t+1 ≤ Fintype.card A) (low : i+2 ≤ j+1) (high : j+1 ≤ r)
    (fit : r ≤ i+t) (base : t.choose (j+1-i) ≤ D) :
    D + (2*(r-i) - (t+1)).choose (j+1-i) < 2*(r-i).choose (j+1-i) ↔
      ∀ H : Finset (Finset A), Uniform H (j+1) →
        (∀ P : Finset A, P.card = i → linkDegree H P ≤ D) →
        ShortLinks (cliques H j r) i t :=
  hostRankRoom_iff space low high fit base

example {m u c e : ℕ} (width : m+c = t) (lo : 2 ≤ u) (fit : u ≤ m)
    (room : 1 + (c*c+2*c+e)*(u-1) < t) :
    t.choose u + e + (2*m - (t+1)).choose u < 2*m.choose u :=
  hostRankRoom_of_width width lo fit room

example {m c e : ℕ} (width : m+c = t) (fit : 2 ≤ m) :
    t.choose 2 + e + (2*m - (t+1)).choose 2 < 2*m.choose 2 ↔ (c+1)^2 + e < t :=
  hostRankRoom_two_iff (e := e) width fit

example (degree : ∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ D)
    (gap : i+3 ≤ r) (fit : r ≤ i+1+t) (lo : i+2 ≤ j+1) (hi : j+1 ≤ r)
    (room : HostRankRoom (r-(i+1)) (j+1-(i+1)) t D) :
    (cliques H j r).card * r.choose i ≤
      (Fintype.card A).choose i * rounded (Fintype.card A-i) (t+1) (r-i) ∧
    ((cliques H j r).card * r.choose i =
        (Fintype.card A).choose i * rounded (Fintype.card A-i) (t+1) (r-i) ↔
      ∃ B, RoundedBlocks univ B i t r ∧ B.biUnion (powersetCard (j+1)) ⊆ H) :=
  ⟨cliques_rounded_of_room degree lo hi gap fit room,
    rounded_cliques_of_room_iff degree gap fit lo hi room⟩

-- At the binomial cap every extra host edge is confined to the leave.
example (gap : i+3 ≤ r) (fit : r ≤ i+1+t)
    (lo : i+2 ≤ j+1) (hi : j+1 ≤ r)
    (range : j = i+1 ∨ HostRankGap (r-(i+1)) (j+1-(i+1)) t)
    (u : Uniform H (j+1)) :
    ((∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t.choose (j+1-(i+1))) ∧
      (cliques H j r).card * r.choose i =
        (Fintype.card A).choose i * rounded (Fintype.card A-i) (t+1) (r-i)) ↔
      ∃ B, RoundedBlocks univ B i t r ∧ B.biUnion (powersetCard (j+1)) ⊆ H ∧
        ∀ X ∈ H, X ∉ B.biUnion (powersetCard (j+1)) → powersetCard (i+1) X ⊆ B :=
  rounded_cliques_iff gap fit lo hi range u

example (d : RoundedBlocks univ B i t r)
    (gap : i+3 ≤ r) (fit : r ≤ i+1+t) (lo : i+2 ≤ s) (hi : s ≤ r)
    (u : Uniform H s) (inside : B.biUnion (powersetCard s) ⊆ H)
    (degree : ∀ Q : Finset A, Q.card = i+1 → linkDegree H Q ≤ t.choose (s-(i+1)))
    {F : Finset A} (hf : F ∈ H) (out : F ∉ B.biUnion (powersetCard s)) :
    s-i ≤ (Fintype.card A-i)%(t+1) ∧ (Fintype.card A-i)%(t+1) < r-i :=
  RoundedBlocks.extra_range d gap fit lo hi u inside degree hf out

example (z : A) (low : i+1 < j+1) (high : j+1 ≤ r)
    (gap : i+3 ≤ r) (fit : r ≤ i+t)
    (rank : HostRankGap (r-(i+1)) (j+1-(i+1)) t)
    (rem : (Fintype.card A - 1 - i) % (t+1) = t) :
    (Uniform H (j+1) ∧
      (∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t.choose (j+1-(i+1))) ∧
      (∀ e ∈ H, z ∉ e) ∧ (cliques H j r).card * r.choose i =
        (Fintype.card A - 1).choose i * rounded (Fintype.card A - 1 - i) (t+1) (r-i)) ↔
    ∃ D, IsSteiner D (i+1) (i+1+t) ∧ H = puncture D z (j+1) :=
  punctured_rank_cliques_iff z low high gap fit rank rem

end

-- Control the exceptional set and recover the blocks through a good point.
section
variable {A : Type*} [DecidableEq A] {V : Finset A} {E : Finset (Finset A)} {r t B : ℕ}
    (cap : ShortLinks E 2 t) (u : Uniform E r) (sub : ∀ F ∈ E, F ⊆ V)
include cap u sub

example (gap : 4 ≤ r) (fit : r ≤ 2+t)
    (loss : V.card * rounded (V.card-1) (t+1) (r-1) - E.card * r ≤ B) :
    let L := ((V.card-1) % (t+1)) * t.choose (r-2) + (r-1) * B
    let X := badPoints V E r t
    X.card ≤ B ∧ (∀ x ∈ V, (deficientNeighbors V E t x).card ≤ L) ∧
      (X ∪ X.biUnion (deficientNeighbors V E t)).card ≤ B * (1+L) :=
  ⟨cap.bad_points_le u gap V sub loss,
    fun _ hx => cap.deficient_neighbors_le u gap fit V sub loss hx,
    cap.exceptional_points_le u gap fit V sub loss⟩

example (gap : 4 ≤ r) (fit : r ≤ t+2) {v : A} (hv : v ∈ V) (good : v ∉ badPoints V E r t) :
    ∃ C, RoundedBlocks (V \ {v}) C 0 t (r-1) ∧
      linkFamily E {v} = C.biUnion (powersetCard (r-1)) ∧
      ∀ X ∈ C, (∀ y ∈ X, linkBlock E {v,y} = insert v X) ∧
        (X.card = t+1 → FullPairBlock E t (insert v X)) :=
  cap.good_partition u gap fit V sub hv good

example (gap : 4 ≤ r) (fit : r ≤ t+2) {v : A} (hv : v ∈ V) (good : v ∉ badPoints V E r t) :
    let b := (V.card-1) % (t+1)
    let W := deficientNeighbors V E t v
    (∃ C : Finset (Finset A), C.card = (V.card-1)/(t+1) ∧
      ∀ Y, Y ∈ C ↔ Y ⊆ V ∧ v ∈ Y ∧ FullPairBlock E t Y) ∧
    W.card = b ∧ ∀ y ∈ W, linkBlock E {v,y} = if b < r-1 then {v,y} else insert v W :=
  ⟨cap.good_full_blocks u gap fit V sub hv good, cap.good_deficient u gap fit V sub hv good⟩

example {X : Finset A} (inside : X ⊆ V) (size : X.card = t+2)
    (recover : ∀ P ⊆ X, P.card = 2 → linkBlock E P = X)
    (maximal : ∀ G, E ⊆ G → Uniform G r → (∀ F ∈ G, F ⊆ V) → ShortLinks G 2 t → G ⊆ E) :
    powersetCard r X ⊆ E :=
  FullPairBlock.fill ⟨size, recover⟩ cap u sub inside maximal
end

-- The transfer to clique counts holds at every threshold on finite sets.
section
variable {i j t D r n : ℕ} (low : i < j+1) (high : j+1 ≤ r) (fit : r ≤ i+t)
    (range : (j = i ∧ D = t) ∨ HostRankRoom (r-i) (j+1-i) t D)
include low high fit range

example (A : Type*) [DecidableEq A] [Fintype A] (budget : t.choose (j+1-i) ≤ D) (m : ℕ) :
    (∃ H : Finset (Finset A), Uniform H (j+1) ∧
      (∀ P : Finset A, P.card = i → linkDegree H P ≤ D) ∧ m ≤ (cliques H j r).card) ↔
      ∃ E : Finset (Finset A), Uniform E r ∧ ShortLinks E i t ∧ m ≤ E.card :=
  clique_threshold_iff low high fit budget range m

example (budget : t.choose (j+1-i) ≤ D) :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin n)), Uniform H (j+1) ∧
      (∀ P : Finset (Fin n), P.card = i → linkDegree H P ≤ D) ∧
      (cliques H j r).card = m} (linkMaximum r n i t) :=
  clique_linkMaximum_isGreatest low high fit budget range n

example {H : Finset (Finset (Fin n))}
    (degree : ∀ P : Finset (Fin n), P.card = i → linkDegree H P ≤ D) :
    (cliques H j r).card = linkMaximum r n i t ↔
      ∃ E : Finset (Finset (Fin n)), Uniform E r ∧ ShortLinks E i t ∧
        E.card = linkMaximum r n i t ∧ E.biUnion (powersetCard (j+1)) ⊆ H :=
  clique_linkMaximum_iff degree low high fit range
end

-- Concrete optima for small and large remainders.
example :
    IsGreatest {m : ℕ | ∃ E : Finset (Finset (ZMod 23)), Uniform E 4 ∧ ShortLinks E 2 3 ∧
      E.card = m} 115 :=
  twenty_three_links

example :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (ZMod 23)), Uniform H 3 ∧
      (∀ P : Finset (ZMod 23), P.card = 2 → linkDegree H P ≤ 3) ∧ (cliques H 2 4).card = m} 115 :=
  twenty_three_cliques

example :
    IsGreatest {m : ℕ | ∃ E : Finset (Finset (ZMod 8 × ZMod 8)), Uniform E 4 ∧ ShortLinks E 2 4 ∧
      E.card = m} 1936 :=
  sixty_four_links

example :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (ZMod 8 × ZMod 8)), Uniform H 3 ∧
      (∀ P : Finset (ZMod 8 × ZMod 8), P.card = 2 → linkDegree H P ≤ 4) ∧
      (cliques H 2 4).card = m} 1936 :=
  sixty_four_cliques

-- Six-cliques in 4-uniform hosts on the 48 nonzero points.
example {H : Finset (Finset (Fin 49))} :
    (Uniform H 4 ∧ (∀ P : Finset (Fin 49), P.card = 2 → linkDegree H P ≤ 10) ∧
      (∀ e ∈ H, 0 ∉ e) ∧ (cliques H 3 6).card = 344) ↔
    ∃ D, IsSteiner D 2 7 ∧ H = puncture D 0 4 :=
  forty_eight_rank_cliques_iff

example {H : Finset (Finset (Fin 49))} :
    (Uniform H 4 ∧ (∀ P : Finset (Fin 49), P.card = 2 → linkDegree H P ≤ 10) ∧
      (∀ e ∈ H, 0 ∉ e) ∧ (cliques H 3 6).card = 344) ↔
    (Uniform H 4 ∧ ShortLinks H 2 5 ∧ (∀ e ∈ H, 0 ∉ e) ∧ H.card = 1800) :=
  forty_eight_rank_cliques_iff_links

example :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin 49)), Uniform H 4 ∧
      (∀ P : Finset (Fin 49), P.card = 2 → linkDegree H P ≤ 10) ∧
      (∀ e ∈ H, 0 ∉ e) ∧ (cliques H 3 6).card = m} 344 :=
  forty_eight_rank_cliques

-- Vertex degree bounds, with the extremal number expanded.
example (A : Type*) [DecidableEq A] [Fintype A] {j r t D : ℕ}
    (low : 1 ≤ j) (high : j+1 ≤ r)
    (gap : 3 ≤ r) (fit : r ≤ t+1) (base : t.choose j ≤ D)
    (range : (j = 1 ∧ D = t) ∨ HostRankRoom (r-1) j t D) :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset A), Uniform H (j+1) ∧
      (∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D) ∧ (cliques H j r).card = m}
      ((Fintype.card A / (t+1)) * (t+1).choose r + (Fintype.card A % (t+1)).choose r) :=
  vertex_cliques_isGreatest A low high gap fit base range

example (A : Type*) [DecidableEq A] [Fintype A] {D : ℕ} (lo : 28 ≤ D) (hi : D ≤ 31) :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset A), Uniform H 3 ∧
      (∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D) ∧ (cliques H 2 8).card = m}
      ((Fintype.card A / 9) * (9 : ℕ).choose 8 + (Fintype.card A % 9).choose 8) :=
  triple_eight_isGreatest A lo hi

-- The degree interval describes an optimum valid simultaneously for every n.
example {k r j c D : ℕ} (width : r+c = k) (fit : r < k) (lo : 2 ≤ j) (hi : j+1 ≤ r)
    (large : (c*c+3*c+1)*(j-1) ≤ k-2) (hit : (j+1)^2*c < k) :
    (∀ n : ℕ, IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin n)), Uniform H (j+1) ∧
      (∀ P : Finset (Fin n), P.card = 1 → linkDegree H P ≤ D) ∧ (cliques H j r).card = m}
      ((n / k) * k.choose r + (n % k).choose r)) ↔
    (k-1).choose j ≤ D ∧ D < (k-1).choose j + (r-2).choose (j-1) :=
  beyond_vertex_range_of_width width fit lo hi large hit

-- Equality recovers the smaller support bound and the partition.
example {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)}
    {k r j c D : ℕ} (width : r+c = k) (fit : r < k) (lo : 2 ≤ j) (hi : j+1 ≤ r)
    (large : (c*c+3*c+1)*(j-1) ≤ k-2) (hit : (j+1)^2*c < k)
    (cost : D < (k-1).choose j + (r-2).choose (j-1))
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D) :
    ((cliques H j r).card = rounded (Fintype.card A) k r →
      ShortLinks (cliques H j r) 1 (k-1)) ∧
    ((cliques H j r).card = rounded (Fintype.card A) k r ↔
      ∃ B, RoundedBlocks univ B 0 (k-1) r ∧ B.biUnion (powersetCard (j+1)) ⊆ H) := by
  obtain ⟨wide, room⟩ := extra_clique_geometry width fit lo hi large
  have rank := extra_clique_room width fit lo hi large (D := D) cost
  rw [show c = k+1-r-1 by omega] at hit
  exact ⟨(beyond_bound lo hi fit wide room hit rank cost degree).2,
    beyond_vertex_iff lo hi fit wide room hit rank cost degree⟩

-- In triples the support cap can fail at 62. The count persists through 63.
example : ∃ H : Finset (Finset (Fin 13)), Uniform H 3 ∧
    (∀ P : Finset (Fin 13), P.card = 1 → linkDegree H P ≤ 62) ∧ ¬ ShortLinks (cliques H 2 11) 1 11 :=
  exists_large_clique_support (A := Fin 13) (i := 1) (t := 11) (r := 11) (j := 2) (D := 62)
    (by simp) (by decide) (by decide) (by decide) (by decide) (by unfold HostRankRoom; decide)

example {D : ℕ} :
    (∀ n : ℕ, IsGreatest (vertexCliqueCounts (Fin n) 2 11 D) (rounded n 12 11)) ↔
      55 ≤ D ∧ D < 64 :=
  beyond_vertex_range_of_width (c := 1) (k := 12) (r := 11) (j := 2)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)

example : IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin 13)), Uniform H 3 ∧
    (∀ P : Finset (Fin 13), P.card = 1 → linkDegree H P ≤ 63) ∧ (cliques H 2 11).card = m} 12 :=
  triple_eleven_isGreatest (Fin 13) (D := 63) (by decide) le_rfl

example : ∃ H : Finset (Finset (Fin 13)), Uniform H 3 ∧
    (∀ P : Finset (Fin 13), P.card = 1 → linkDegree H P ≤ 64) ∧ 12 < (cliques H 2 11).card :=
  extra_clique_witness (j := 2) (r := 11) (k := 12)
    (Fintype.card_fin 13) (by decide) (by decide) (by decide)

-- For four-cliques in triples the cap-six equality case has a block description.
example {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)} (u : Uniform H 3) :
    ((∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 6) ∧
      (cliques H 2 4).card = rounded (Fintype.card A) 5 4) ↔
    ∃ B, RoundedBlocks univ B 0 4 4 ∧ B.biUnion (powersetCard 3) ⊆ H ∧
       ∀ T ∈ H, T ∉ B.biUnion (powersetCard 3) → powersetCard 1 T ⊆ B :=
  triple_four_iff u

-- The same count holds at degree seven.
example {D : ℕ} :
    (∀ n : ℕ, IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin n)), Uniform H 3 ∧
      (∀ P : Finset (Fin n), P.card = 1 → linkDegree H P ≤ D) ∧ (cliques H 2 4).card = m}
      (n / 5 * 5 + (n % 5).choose 4)) ↔ 6 ≤ D ∧ D ≤ 7 :=
  triple_four_degree_range

example : IsGreatest (vertexCliqueCounts (Fin 8) 2 4 7) 5 :=
  triple_four_degree_isGreatest (Fin 8) (D := 7) (by decide) le_rfl

example : ∃ H : Finset (Finset (Fin 9)), Uniform H 3 ∧
    (∀ P : Finset (Fin 9), P.card = 1 → linkDegree H P ≤ 7) ∧
    (cliques H 2 4).card = 6 ∧ ¬ ShortLinks (cliques H 2 4) 1 4 :=
  triple_four_seven_example

example : ∃ H : Finset (Finset (Fin 6)), Uniform H 3 ∧
    (∀ P : Finset (Fin 6), P.card = 1 → linkDegree H P ≤ 8) ∧ 5 < (cliques H 2 4).card :=
  extra_clique_witness (j := 2) (r := 4) (k := 5)
    (Fintype.card_fin 6) (by decide) (by decide) (by decide)

-- In a residual family with all clique degrees at most three, equality
-- on at least five vertices forces two triples and three common leaves.
example {A : Type*} [DecidableEq A] [Fintype A] {H E : Finset (Finset A)} {V : Finset A}
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V)
    (large : 5 ≤ V.card) (light : ∀ x : A, linkDegree E {x} ≤ 3)
    (eq : E.card = rounded V.card 5 4) :
    ∃ P Q L : Finset A, P.card = 3 ∧ Q.card = 3 ∧ L.card = 3 ∧
      Disjoint P Q ∧ Disjoint P L ∧ Disjoint Q L ∧ V = P ∪ Q ∪ L ∧
        E = L.image (fun x => insert x P) ∪ L.image (fun x => insert x Q) :=
  (seven_light_bound degree sub onV large light).2 eq

-- Test the descriptions both for the entire clique family and for the
-- host, which may contain extra triples subject to the degree cap.
example {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)}
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7) :
    (cliques H 2 4).card = rounded (Fintype.card A) 5 4 ↔
      SevenPattern univ (cliques H 2 4) :=
  triple_four_seven_pattern_iff degree

example {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)}
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7) :
    (cliques H 2 4).card = Fintype.card A / 5 * 5 + (Fintype.card A % 5).choose 4 ↔
      ∃ E, SevenPattern univ E ∧ E.biUnion (powersetCard 3) ⊆ H :=
  triple_four_seven_iff degree

-- Six-vertex blocks at degree ten, for every order and every optimizer.
example {a b : ℕ} (small : b < 6) :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin (6*a+b))), Uniform H 3 ∧
      (∀ P : Finset (Fin (6*a+b)), P.card = 1 → linkDegree H P ≤ 10) ∧
      (cliques H 2 4).card = m} (15*a + b.choose 4) := by
  have h := triple_ten_isGreatest (Fin (6*a+b))
  rw [Fintype.card_fin, show rounded (6*a+b) 6 4 = 15*a + b.choose 4 by
    rw [Nat.mul_comm 6 a, rounded_eval small, show Nat.choose 6 4 = 15 by decide,
      Nat.mul_comm a]] at h
  exact h

example {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)} (u : Uniform H 3) :
    ((∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 10) ∧
      (cliques H 2 4).card = rounded (Fintype.card A) 6 4) ↔
    ∃ B, RoundedBlocks univ B 0 5 4 ∧ B.biUnion (powersetCard 3) ⊆ H ∧
       ∀ T ∈ H, T ∉ B.biUnion (powersetCard 3) → powersetCard 1 T ⊆ B :=
  triple_ten_iff u

-- Classify the family of four-cliques without restricting unused triples.
example {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)}
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 11) :
    (cliques H 2 4).card = Fintype.card A / 6 * 15 + (Fintype.card A % 6).choose 4 ↔
      ∃ (B : Finset (Finset A)) (W : Finset A) (F : Finset (Finset A)),
        (∀ C ∈ B, C ⊆ univ ∧ C.card = 6) ∧
        (B : Set (Finset A)).Pairwise Disjoint ∧
        W = univ \ B.biUnion id ∧ cliques H 2 4 = B.biUnion (powersetCard 4) ∪ F ∧
        ((W.card < 6 ∧ F = powersetCard 4 W) ∨ W.card = 10 ∧
          ((∃ L R M, Eleven.Group (F.biUnion (powersetCard 3)) W L R ∧ Eleven.Matched W L R M ∧
            F = Eleven.groupFamily W L R M) ∨
           ∃ L R U M N P Q P' Q', Eleven.Paired W L R U M N P Q P' Q' ∧
            F = Eleven.sideFamily L U M P Q ∪ Eleven.sideFamily R U N P' Q')) :=
  triple_eleven_equality degree

example {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)}
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 11) :
    (cliques H 2 4).card = rounded (Fintype.card A) 6 4 ↔
      ∃ F, Eleven.Pattern univ F ∧ F.biUnion (powersetCard 3) ⊆ H :=
  triple_eleven_contains degree

open Eleven.Examples in
example (i : Fin 6) :
    Uniform (host i) 3 ∧ (host i).card = 36 ∧
    (∀ P : Finset (Fin 10), P.card = 1 → linkDegree (host i) P ≤ 11) ∧
    cliques (host i) 2 4 = family i ∧ (cliques (host i) 2 4).card = 16 ∧
    moment (cliques (host i) 2 4) = value i := extremal i

example {i j : Fin 6} (ne : i ≠ j) (p : Equiv.Perm (Fin 10)) :
    (Eleven.Examples.host i).map (mapEmbedding p.toEmbedding).toEmbedding ≠
      Eleven.Examples.host j :=
  Eleven.Examples.nonisomorphic ne p

-- Expand the six choices and check uniqueness of the index at order ten.
example {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)}
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 11) :
    (cliques H 2 4).card = Fintype.card A / 6 * 15 + (Fintype.card A % 6).choose 4 ↔
      ∃ (B : Finset (Finset A)) (W : Finset A) (F : Finset (Finset A)),
        (∀ C ∈ B, C ⊆ univ ∧ C.card = 6) ∧
        (B : Set (Finset A)).Pairwise Disjoint ∧
        W = univ \ B.biUnion id ∧ cliques H 2 4 = B.biUnion (powersetCard 4) ∪ F ∧
        ((W.card < 6 ∧ F = powersetCard 4 W) ∨
          ∃ (i : Fin 6) (f : Fin 10 ↪ A), univ.map f = W ∧
            (Eleven.Examples.family i).map (mapEmbedding f).toEmbedding = F) :=
  triple_eleven_six_examples_iff degree

open Eleven.Examples in
example (i : Fin 7) :
    Uniform (sevenHost i) 3 ∧
      (∀ P : Finset (Fin 10), P.card = 1 → linkDegree (sevenHost i) P ≤ 11) ∧
      cliques (sevenHost i) 2 4 = seven i ∧ (seven i).card = 16 := seven_extremal i

open Eleven.Examples in
example {H : Finset (Finset (Fin 10))}
    (degree : ∀ P : Finset (Fin 10), P.card = 1 → linkDegree H P ≤ 11) :
    (cliques H 2 4).card = 16 ↔
      ∃! i : Fin 7, ∃ p : Equiv.Perm (Fin 10),
        (seven i).map (mapEmbedding p.toEmbedding).toEmbedding = cliques H 2 4 :=
  seven_only degree

-- Exactly the degree caps ten and eleven give the six-vertex formula at every order.
example {D : ℕ} :
    (∀ n : ℕ, IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin n)), Uniform H 3 ∧
      (∀ P : Finset (Fin n), P.card = 1 → linkDegree H P ≤ D) ∧ (cliques H 2 4).card = m}
      (n / 6 * 15 + (n % 6).choose 4)) ↔ 10 ≤ D ∧ D ≤ 11 :=
  triple_six_degree_range

example : IsGreatest (vertexCliqueCounts (Fin 10) 2 4 11) 16 :=
  triple_six_degree_isGreatest (Fin 10) (D := 11) (by decide) le_rfl

example : ∃ H : Finset (Finset (Fin 7)), Uniform H 3 ∧
    (∀ P : Finset (Fin 7), P.card = 1 → linkDegree H P ≤ 12) ∧ 15 < (cliques H 2 4).card :=
  extra_clique_witness (j := 2) (r := 4) (k := 6)
    (Fintype.card_fin 7) (by decide) (by decide) (by decide)

example {A : Type*} [DecidableEq A] {F : Finset (Finset A)} {m t u : ℕ}
    (pos : 1 ≤ u) (gap : u < m) (fit : m ≤ t) :
    (Uniform F m ∧ (F.biUnion (powersetCard u)).card = t.choose u ∧ F.card = t.choose m) ↔
      ∃ X : Finset A, X.card = t ∧ F = powersetCard m X :=
  kk_iff pos gap fit

example {A : Type*} [DecidableEq A] {F : Finset (Finset A)} {m t u : ℕ}
    (pos : 1 ≤ u) (gap : u < m) (fit : m ≤ t) (unif : Uniform F m)
    (large : t.choose m < F.card) :
    t.choose u + (m-1).choose (u-1) ≤ (F.biUnion (powersetCard u)).card :=
  kk_next pos gap fit unif large

example {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)} {V : Finset A}
    {j r t : ℕ} (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ t.choose j)
    (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1) (inside : ∀ T ∈ H, T ⊆ V)
    (many : V.card * t.choose (r-1) < (cliques H j r).card * r + V.card) :
    ∃ X ⊆ V, X.card = t+1 ∧ X.powersetCard (j+1) ⊆ H ∧
      (∀ T ∈ H, ¬Disjoint T X → T ⊆ X) ∧
      ∀ F ∈ cliques H j r, ¬Disjoint F X → F ⊆ X :=
  vertex_forced_block degree low high fit inside many

example {j t r : ℕ} {n : ℕ} (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1)
    (big : vertexCutoff t r (n % (t+1)) < n + (t+1)) :
    vertexOpt (n+(t+1)) j r (t.choose j) =
      vertexOpt n j r (t.choose j) + (t+1).choose r :=
  vertexOpt_step low high fit big

example {j t r : ℕ} (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1) :
    (∀ n, vertexOpt n j r (t.choose j) = rounded n (t+1) r) ↔
    (∀ b < t+1, vertexOpt (vertexTest t r b) j r (t.choose j) =
      rounded (vertexTest t r b) (t+1) r) :=
  vertexOpt_iff low high fit

example : (List.range 6).map (vertexTest 5 4) = [0, 1, 14, 21, 28, 23] := by decide

open Lean
run_cmd do
  for name in [
      ``Stars.suffix_loss, ``Stars.Polymatroid.bound, ``Stars.suffix_bound,
      ``Stars.suffix_step, ``Stars.safe_union, ``Stars.peel,
      ``Stars.safe_piece, ``Stars.frankl_katona, ``Stars.select_exact,
      ``Stars.initial_suffix, ``Stars.suffix_chain, ``Stars.Agree.refl,
      ``Stars.Agree.symm, ``Stars.Agree.trans, ``Stars.Agree.mono,
      ``Stars.mem_fiber, ``Stars.fiber_eq, ``Stars.mass_eq,
      ``Stars.mass_pos, ``Stars.entropy_empty, ``Stars.entropy_submod,
      ``Stars.entropy_support, ``Stars.entropy_single_le, ``Stars.entropy_single,
      ``Stars.entropy_mono, ``Stars.entropy_full, ``Stars.support_of_entropy,
      ``Stars.entropy_polymatroid_le, ``Stars.entropy_polymatroid, ``Stars.relation_order,
      ``Stars.blockProduct_pos, ``Stars.adjacent_product, ``Stars.volume_log_lt,
      ``Stars.power_step, ``Stars.obstruction_bound, ``Stars.first_suffix_bound,
      ``Stars.lower_from_code, ``Stars.polynomial_code, ``Stars.suffix_scale,
      ``Stars.suffix_scale_small, ``Stars.suffix_scale_field, ``Stars.suffix_scale_prime,
      ``Stars.field_relation, ``Stars.suffix_lower_bound, ``Stars.relation_bounds,
      ``Stars.relation_exact,
      ``Stars.tagged_relation, ``Stars.Branch.card_levels, ``Stars.Branch.at_level,
      ``Stars.Branch.support, ``Stars.greedy_code, ``Stars.continuation_lower,
      ``Stars.packing_lower, ``Stars.direct_lower, ``Stars.fiber_subset_of_prefix,
      ``Stars.prefix_density, ``Stars.embedding, ``Stars.host_from_embedding,
      ``Stars.host_from_relation, ``Stars.class_host, ``Stars.Branch.no_single,
      ``Stars.Routes.order_bound, ``Stars.layer_pack, ``Stars.level_remove_used,
      ``Stars.Routes.at_pos, ``Stars.Routes.in_set, ``Stars.Routes.lift_bound,
      ``Stars.Routes.order_large, ``Stars.nodeProduct_head, ``Stars.nodeProduct_eq,
      ``Stars.Branch.routes, ``Stars.Routes.branch, ``Stars.Routes.path,
      ``Stars.card_routeUnion, ``Stars.Routes.card, ``Stars.row_relation,
      ``Stars.extend_prefix, ``Stars.partite_rows, ``Stars.level_thin_order,
      ``Stars.level_pigeon, ``Stars.realize, ``Stars.extract_relation,
      ``Stars.finite_reduction, ``Stars.shrink_alphabet, ``Stars.trim_tests,
      ``Stars.ShortLinks.avoids, ``Stars.ShortLinks.edge_bound, ``Stars.block_lower,
      ``Stars.polynomial_block_lower, ``Stars.plane_link_optimal,
      ``Stars.conditionalSupport_le, ``Stars.obstructing_iff,
      ``Stars.starMaximum_isGreatest, ``Stars.relationMaximum_isGreatest,
      ``Stars.maxima_reduction, ``Stars.maxima_nonempty,
      ``Stars.greedy_obstruction_bound, ``Stars.greedy_star_bound, ``Stars.greedy_relation_maximum,
      ``Stars.lastDegreeMaximal_of_monotone, ``Stars.greedy_interval_le_suffix,
      ``Stars.greedy_suffix_relation, ``Stars.suffix_maximum_lower, ``Stars.greedy_suffix_bounds,
      ``Stars.suffixMaximum_of_fits,
      ``Stars.peak_mono, ``Stars.greedy_order, ``Stars.words_step,
      ``Stars.words_interval, ``Stars.greedy_test_bound, ``Stars.greedy_interval_le_suffix_from,
      ``Stars.first_prefix_mono, ``Stars.first_cost_bound, ``Stars.first_marked_inactive,
      ``Stars.first_assignments, ``Stars.first_exposure, ``Stars.first_closure,
      ``Stars.first_marked_lower, ``Stars.first_full_relation, ``Stars.first_relation_bound,
      ``Stars.first_construction_bound, ``Stars.first_relation_exact, ``Stars.greedy_first_bounds,
      ``Stars.linkMaximum_isGreatest, ``Stars.linkMaximum_bound, ``Stars.linkMaximum_le,
      ``Stars.polynomial_maximum_lower, ``Stars.plane_maximum,
      ``Stars.subset_linkBlock, ``Stars.subset_linkBlock_of_edge, ``Stars.ShortLinks.block_card_le,
      ``Stars.ShortLinks.degree_le, ``Stars.goodLink_iff, ``Stars.ShortLinks.block_eq,
      ``Stars.sum_linkDegree, ``Stars.exchange_walk, ``Stars.IsSteiner.linkBlock_eq,
      ``Stars.ShortLinks.walk, ``Stars.IsSteiner.recover, ``Stars.ShortLinks.equality_iff,
      ``Stars.IsSteiner.attains, ``Stars.steiner_iff, ``Stars.linkMaximum_eq_iff_steiner,
      ``Stars.ShortLinks.bad_count, ``Stars.ShortLinks.stability, ``Stars.cliques_uniform,
      ``Stars.clique_support, ``Stars.cliques_short, ``Stars.clique_bound,
      ``Stars.clique_shadow_iff, ``Stars.clique_steiner_iff, ``Stars.packing_shadow_size,
      ``Stars.uncovered_edges, ``Stars.clique_stability, ``Stars.clique_edge_bound,
      ``Stars.ShortLinks.packing, ``Stars.clique_packing_iff, ``Stars.cycle4_no_shadow,
      ``Stars.cycle4_endpoint,
      ``Stars.clique_blocks_disjoint, ``Stars.clique_edge_stability, ``Stars.triple_endpoint,
      ``Stars.rounded_eval, ``Stars.choose_increment, ``Stars.rounded_step, ``Stars.pointwise,
      ``Stars.neighbourhood_sum, ``Stars.neighbourhood_full, ``Stars.small_neighbourhood,
      ``Stars.ShortLinks.mono, ``Stars.ShortLinks.rank_one, ``Stars.linkFamily_card,
      ``Stars.ShortLinks.in_link, ``Stars.sum_linkDegree_on, ``Stars.ShortLinks.rounded_degree,
      ``Stars.ShortLinks.rounded_on, ``Stars.ShortLinks.rounded_bound,
      ``Stars.IsSteiner.puncture_degree, ``Stars.ShortLinks.rounded_avoid, ``Stars.cliques_avoid,
      ``Stars.IsSteiner.deleted, ``Stars.IsSteiner.deleted_cliques, ``Stars.rounded_shape,
      ``Stars.ShortLinks.rigid, ``Stars.linkFamily_block, ``Stars.ShortLinks.rounded_local_eq,
      ``Stars.ShortLinks.rigid_link_all, ``Stars.variable_blocks_all, ``Stars.full_parts_iff,
      ``Stars.residue_count_iff, ``Stars.RoundedBlocks.unique_short,
      ``Stars.RoundedBlocks.leave_size, ``Stars.complete_design, ``Stars.extra_avoids_full,
      ``Stars.leftover_edges, ``Stars.ShortLinks.blocks_of_rounded, ``Stars.RoundedBlocks.short,
      ``Stars.RoundedBlocks.attain, ``Stars.rounded_iff, ``Stars.RoundedBlocks.exact_shadow,
      ``Stars.RoundedBlocks.leave_degree, ``Stars.RoundedBlocks.host_iff,
      ``Stars.RoundedBlocks.extra_range, ``Stars.punctured_blocks, ``Stars.restore,
      ``Stars.punctured_iff, ``Stars.punctured_cliques_iff, ``Stars.forty_eight_links,
      ``Stars.forty_eight_cliques, ``Stars.shadow_rounding, ``Stars.shadow_support_bound,
      ``Stars.support_of_shadow_cap, ``Stars.ShortLinks.of_shadow_room,
      ``Stars.ShortLinks.of_shadow_gap, ``Stars.cliques_short_of_room, ``Stars.cliques_short_of_gap,
      ``Stars.cliques_rounded_of_room, ``Stars.cliques_rounded_of_gap,
      ``Stars.cliques_vertex_rounded_of_room, ``Stars.cliques_vertex_rounded_of_gap,
      ``Stars.exists_large_clique_support, ``Stars.hostRankRoom_iff, ``Stars.hostRankGap_iff,
      ``Stars.hostRankRoom_of_width, ``Stars.hostRankGap_of_width, ``Stars.hostRankRoom_two_iff,
      ``Stars.hostRankGap_two_iff, ``Stars.RoundedBlocks.shadow_iff,
      ``Stars.rounded_cliques_of_short_iff, ``Stars.rounded_cliques_of_room_iff,
      ``Stars.rounded_cliques_iff, ``Stars.RoundedBlocks.attain_cliques, ``Stars.rank_cliques_avoid,
      ``Stars.IsSteiner.deleted_rank_cliques, ``Stars.cliques_rounded_avoid_of_room,
      ``Stars.punctured_rank_cliques_iff, ``Stars.forty_eight_rank_cliques_iff,
      ``Stars.forty_eight_rank_cliques_iff_links, ``Stars.forty_eight_rank_cliques,
      ``Stars.twenty_three_blocks, ``Stars.sixty_four_blocks, ``Stars.twenty_three_links,
      ``Stars.twenty_three_cliques, ``Stars.sixty_four_links, ``Stars.sixty_four_cliques,
      ``Stars.exists_vertex_blocks, ``Stars.vertex_cliques_isGreatest,
      ``Stars.triple_eight_isGreatest,
      ``Stars.choose_growth, ``Stars.choose_shift,
      ``Stars.touching_diff, ``Stars.zone_disjoint, ``Stars.private_cover, ``Stars.zone_card,
      ``Stars.missing_point, ``Stars.double_hit_bound, ``Stars.extra_clique_witness,
      ``Stars.extra_clique_geometry, ``Stars.extra_clique_room, ``Stars.beyond_bound,
      ``Stars.beyond_vertex_iff, ``Stars.beyond_vertex_isGreatest, ``Stars.beyond_vertex_range,
      ``Stars.beyond_vertex_range_of_width, ``Stars.triple_eleven_isGreatest,
      ``Stars.through_count, ``Stars.pair_small, ``Stars.meet_pair, ``Stars.through_three_cost,
      ``Stars.triple_four_block, ``Stars.triple_four_strict_or_short, ``Stars.triple_four_bound,
      ``Stars.triple_four_iff, ``Stars.triple_four_isGreatest, ``Stars.full_block_base,
      ``Stars.seven_near, ``Stars.seven_core, ``Stars.seven_tight, ``Stars.seven_block,
      ``Stars.seven_group_data, ``Stars.seven_core_subset, ``Stars.seven_groups_disjoint,
      ``Stars.seven_grouping, ``Stars.seven_incidence, ``Stars.seven_arithmetic,
      ``Stars.seven_nine, ``Stars.SevenPattern.data, ``Stars.seven_light_bound,
      ``Stars.seven_pattern_iff, ``Stars.triple_four_seven_pattern_iff, ``Stars.triple_four_seven_iff,
      ``Stars.seven_not_cubic, ``Stars.seven_bound_on, ``Stars.triple_four_seven_bound,
      ``Stars.triple_four_degree_isGreatest, ``Stars.triple_four_degree_range,
      ``Stars.triple_four_seven_example,
      ``Stars.Ten.two_more, ``Stars.Ten.triangle_support, ``Stars.Ten.dense_six, ``Stars.Ten.inside_bound,
      ``Stars.Ten.crossing_bound, ``Stars.Ten.outside_at, ``Stars.Ten.outside_bound,
      ``Stars.Ten.count_bound, ``Stars.Ten.peel, ``Stars.triple_ten_strict_or_short,
      ``Stars.triple_ten_bound, ``Stars.triple_ten_iff, ``Stars.triple_ten_isGreatest,
      ``Stars.Eleven.Setup.sub, ``Stars.Eleven.Setup.cap, ``Stars.Eleven.mem_nbr,
      ``Stars.Eleven.Setup.nbr_subset, ``Stars.Eleven.trim, ``Stars.Eleven.delete_bound,
      ``Stars.Eleven.five_triangles, ``Stars.Eleven.fan_bound, ``Stars.Eleven.spare_edges,
      ``Stars.Eleven.neighbors_bound, ``Stars.Eleven.two_blocks, ``Stars.Eleven.through_five,
      ``Stars.Eleven.avoid_bound, ``Stars.Eleven.remove_few, ``Stars.Eleven.remove_pair,
      ``Stars.Eleven.compact_remove, ``Stars.Eleven.setup_graph, ``Stars.Eleven.lift_group,
      ``Stars.Eleven.block_inter, ``Stars.Eleven.high, ``Stars.Eleven.eight,
      ``Stars.Eleven.average_group, ``Stars.Eleven.average_light, ``Stars.Eleven.group_rim,
      ``Stars.Eleven.small_group, ``Stars.Eleven.common_nbr, ``Stars.Eleven.Setup.host_uniform,
      ``Stars.Eleven.Setup.host_inside, ``Stars.Eleven.Setup.host_nbr, ``Stars.Eleven.outside_many,
      ``Stars.Eleven.ten_impossible, ``Stars.Eleven.stopped_bound, ``Stars.triple_cap_eleven_bound,
      ``Stars.triple_six_degree_isGreatest, ``Stars.triple_six_degree_range,
      ``Stars.Eleven.avoid_saturation, ``Stars.Eleven.loss_few, ``Stars.Eleven.loss_pair,
      ``Stars.Eleven.compact_loss, ``Stars.Eleven.equal_classify, ``Stars.Eleven.equality_loss,
      ``Stars.Eleven.peel_equality, ``Stars.Eleven.glue_count, ``Stars.Eleven.small_remainder,
      ``Stars.Eleven.Group.seven, ``Stars.Eleven.Group.four, ``Stars.Eleven.Group.outsideSize,
      ``Stars.Eleven.Group.ten, ``Stars.Eleven.rim_outside_disjoint, ``Stars.Eleven.single_rim,
      ``Stars.Eleven.groupFamily_card, ``Stars.Eleven.groupFamily_data, ``Stars.Eleven.rim_capacity,
      ``Stars.Eleven.tight_rim, ``Stars.Eleven.group_equality, ``Stars.Eleven.Light.degree_sum,
      ``Stars.Eleven.Light.misses_low, ``Stars.Eleven.light_equality, ``Stars.Eleven.Light.twin_fan,
      ``Stars.Eleven.Light.has_twin, ``Stars.Eleven.Light.Low.missed, ``Stars.Eleven.Light.Low.six_low,
      ``Stars.Eleven.Light.Low.fifteen_low, ``Stars.Eleven.Light.Low.few_single,
      ``Stars.Eleven.Light.low_reduction, ``Stars.Eleven.Light.incidence_count,
      ``Stars.Eleven.Light.high_types, ``Stars.Eleven.Light.four_adjacent_impossible,
      ``Stars.Eleven.Light.not_all_adj, ``Stars.Eleven.Light.exists_nonadj, ``Stars.Eleven.Light.space,
      ``Stars.Eleven.Light.incidences_sum, ``Stars.Eleven.Light.link_pairs_inside,
      ``Stars.Eleven.Light.patch_subset, ``Stars.Eleven.Light.patch_card,
      ``Stars.Eleven.Light.common_opposite, ``Stars.Eleven.Light.cost_sum,
      ``Stars.Eleven.Light.shared_cost, ``Stars.Eleven.Light.cost_five, ``Stars.Eleven.Light.cost_four,
      ``Stars.Eleven.Light.overlap, ``Stars.Eleven.Centre.adjoin_inj,
      ``Stars.Eleven.Centre.three_parts, ``Stars.Eleven.sideFamily_data,
      ``Stars.Eleven.sideFamily_card, ``Stars.Eleven.sideFamily_degree,
      ``Stars.Eleven.Centre.tight_link, ``Stars.Eleven.centre, ``Stars.Eleven.Side.data,
      ``Stars.Eleven.Side.eight, ``Stars.Eleven.Paired.data, ``Stars.Eleven.paired,
      ``Stars.Eleven.Setup.complete, ``Stars.Eleven.light_pattern, ``Stars.Eleven.Remainder.data,
      ``Stars.Eleven.Pattern.uniform, ``Stars.Eleven.Pattern.count, ``Stars.Eleven.remainder_of_equal,
      ``Stars.Eleven.Setup.equality, ``Stars.triple_eleven_equality, ``Stars.triple_eleven_contains,
      ``Stars.Eleven.Examples.distinct, ``Stars.Eleven.Examples.data, ``Stars.Eleven.Examples.extremal,
      ``Stars.Eleven.Examples.nonisomorphic,
      ``Stars.Eleven.Examples.pair_partitions, ``Stars.Eleven.Examples.GroupIso.first,
      ``Stars.Eleven.Examples.GroupIso.model, ``Stars.Eleven.Examples.GroupIso.map_attachment,
      ``Stars.Eleven.Examples.GroupIso.map_group, ``Stars.Eleven.Examples.GroupIso.labels,
      ``Stars.Eleven.Examples.ten_embedding, ``Stars.Eleven.Examples.group_iso,
      ``Stars.Eleven.Examples.paired_iso, ``Stars.Eleven.Pattern.named,
      ``Stars.Eleven.NamedRemainder.data, ``Stars.Eleven.NamedPattern.count,
      ``Stars.triple_eleven_six_examples_iff, ``Stars.Eleven.Examples.seven_eq,
      ``Stars.Eleven.Examples.ordinary_eq, ``Stars.Eleven.Examples.seven_data,
      ``Stars.Eleven.Examples.seven_distinct, ``Stars.Eleven.Examples.seven_extremal,
      ``Stars.Eleven.Examples.seven_nonisomorphic, ``Stars.Eleven.Examples.seven_only,
      ``Stars.ShortLinks.point_deficit_sum, ``Stars.ShortLinks.bad_points_le,
      ``Stars.ShortLinks.point_degree_eq, ``Stars.ShortLinks.deficient_pairs_count,
      ``Stars.ShortLinks.deficient_neighbors_le, ``Stars.ShortLinks.exceptional_points_le,
      ``Stars.RoundedBlocks.singleton_block, ``Stars.ShortLinks.good_partition,
      ``Stars.ShortLinks.full_pair_of_good, ``Stars.FullPairBlock.inter_le_one,
      ``Stars.FullPairBlock.edge_subset, ``Stars.FullPairBlock.complete, ``Stars.FullPairBlock.fill,
      ``Stars.ShortLinks.good_full_blocks, ``Stars.ShortLinks.good_deficient,
      ``Stars.ShortLinks.shadow, ``Stars.ShortLinks.shadow_degree, ``Stars.subset_cliques_iff_shadow,
      ``Stars.cliques_short_of_range, ``Stars.shortLinks_iff_clique_subfamily,
      ``Stars.clique_threshold_iff, ``Stars.clique_linkMaximum_isGreatest,
      ``Stars.cliques_eq_of_optimal_shadow, ``Stars.clique_linkMaximum_iff,
      ``Stars.strict_lym, ``Stars.KK.complete_shadow, ``Stars.KK.split_card,
      ``Stars.KK.split_shadow, ``Stars.KK.link_uniform, ``Stars.KK.on_layer,
      ``Stars.KK.over_layer, ``Stars.kk_eq, ``Stars.KK.relabel,
      ``Stars.kk_eq_on, ``Stars.kk_bound, ``Stars.kk_iff,
      ``Stars.kk_next, ``Stars.kk_bound_of_lt_next, ``Stars.clique_codegree,
      ``Stars.clique_codegree_next, ``Stars.clique_link_complete, ``Stars.clique_codegree_block,
      ``Stars.clique_vertex_degree, ``Stars.clique_vertex_degree_next, ``Stars.clique_vertex_block,
      ``Stars.vertexMax_spec, ``Stars.vertexMax_congr, ``Stars.vertexMax_extend,
      ``Stars.vertexMax_rounded, ``Stars.vertex_forced_block, ``Stars.vertexMax_peel,
      ``Stars.vertexMax_recurrence, ``Stars.vertexMax_residue_iff, ``Stars.vertexMax_residue_single,
      ``Stars.vertexMax_card, ``Stars.vertexMax_ground, ``Stars.vertexTest_spec,
      ``Stars.vertexOpt_step, ``Stars.vertexOpt_residue, ``Stars.vertexOpt_iff,
      ``Stars.direct_upper, ``Stars.direct_bounds, ``Stars.direct_any] do
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
LEAN
# Check the smaller-set estimates separately to limit peak memory.
lean -j1 -M5000 -DwarningAsError=true --stdin <<'LEAN'
import SuffixSmallerBoundsLong
import SuffixSmallerBoundsMax

open Stars Finset

-- A witness is required on every g-set. The small block itself needs no
-- singleton bound. The residual and combined estimates do need one.
section
variable {V : Type*} [DecidableEq V] {U : Finset V} {w : Finset V → ℝ}
    {g : ℕ} {δ β : ℝ} (zero : w ∅ = 0)
    (mono : ∀ ⦃S T⦄, S ⊆ T → T ⊆ U → w S ≤ w T)
    (inc : ∀ S T P, T ⊆ P → P ⊆ U → S ⊆ U → Disjoint S P →
      w (S ∪ T) - w T ≤ w (S ∪ P) - w P)
    (gap : 0 < g)
    (bad : ∀ Y ⊆ U, Y.card = g → ∃ x ∈ U, x ∉ Y ∧ β ≤ w (insert x Y) - w Y)
include zero mono inc gap bad

example (size : 2*g+2 ≤ U.card) :
    ∃ S ⊆ U, S.card = 2*g+2 ∧ ((g : ℝ)+1)*β ≤ w S :=
  Smaller.closed_block ⟨zero, mono, inc⟩ gap size bad

variable (single : ∀ x ∈ U, w {x} ≤ δ)
include single

example (size : g < U.card) {η : ℝ} (nonneg : 0 ≤ η)
    (step : ((g : ℝ)+1)*η ≤ β) (reverse : (g : ℝ)*η+δ ≤ β)
    (P : Finset V) (sub : P ⊆ U) (fit : g ≤ (U \ P).card) :
    ((U \ P).card : ℝ)*η ≤ w U - w P :=
  Smaller.residual ⟨zero, mono, inc⟩ gap size nonneg step reverse single bad sub fit

example (size : 3*g+2 ≤ U.card) (hd : 0 ≤ δ) (hb : δ ≤ β) :
    ((g : ℝ)+1)*β + ((U.card : ℝ)-2*g-2)*min δ ((β-δ)/g) ≤ w U :=
  Smaller.closed_lower ⟨zero, mono, inc⟩ gap size hd hb single bad
end

-- Check both branches of the rate and the exact long-suffix threshold.
section
variable {m g : ℕ} {δ β : ℝ}

example : Smaller.rate m g δ β =
    if 3*g+2 ≤ m then ((g : ℝ)+1)*β + ((m : ℝ)-2*g-2)*min δ ((β-δ)/g)
    else (↑(min (g+1) (m-g)) : ℝ)*β := rfl

example (gap : 1 ≤ g) (size : g < m) (hd : 0 ≤ δ) (hb : δ ≤ β) :
    min ((m : ℝ)*δ) (δ + ((m : ℝ)-1)*((β-δ)/g)) ≤ Smaller.rate m g δ β ∧
      Smaller.rate m g δ β ≤ ((m-g : ℕ) : ℝ)*β :=
  ⟨Smaller.rate_dominates gap size hd hb, Smaller.rate_le gap size hd hb⟩

example (gap : 1 ≤ g) (size : 3*g+2 ≤ m) (hd : 0 ≤ δ) :
    (m : ℝ)*δ ≤ Smaller.rate m g δ β ↔
    (g : ℝ)*(m-(g : ℝ)-1)*δ ≤ ((m : ℝ)+(g : ℝ)^2-g-2)*(β-δ) :=
  Smaller.rate_long_iff gap size hd

example (gap : 2 ≤ g) (square : m = (g+1)^2) (hd : 0 ≤ δ)
    (growth : (g : ℝ)^2*δ ≤ (2*g-1 : ℝ)*(β-δ)) :
    (m : ℝ)*δ ≤ Smaller.rate m g δ β :=
  Smaller.rate_square gap square hd growth
end

#guard_msgs in
example : Smaller.rate 8 2 (5 : ℚ) 13 = 47 := by decide +kernel

-- The earlier suffix must be safe. The later suffix fails safety at
-- every possible choice of the g additional prefix coordinates.
example {V : Type*} [DecidableEq V] {H : Finset V → ℝ} {N D B : ℝ}
    {Ω U : Finset V} (h : Polymatroid H N) (sub : U ⊆ Ω)
    (g : ℕ) (gap : 0 < g) (size : g < U.card) (hd : D ≤ N) (hb : B ≤ D)
    (safe : ∀ x ∈ U, D < H (insert x (Ω \ U)) - H (Ω \ U))
    (blocked : ∀ T ⊆ U, T.card = U.card-g → ¬ ∀ x ∈ T, B < H (insert x (Ω \ T)) - H (Ω \ T)) :
    Smaller.rate U.card g (N-D) (N-B) ≤ (Ω.card : ℝ)*N - H Ω :=
  Smaller.suffix_bound h sub g gap size hd hb safe blocked

-- Any common lower bound on the first and adjacent losses suffices.
-- Use the full suffix products in the logarithms.
section
variable {r n a : ℕ} {d : ℕ → ℕ} (tail : List ℕ) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (sorted : (a :: tail).Pairwise (· < ·))
    (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : (∏ k ∈ Ico a r, d k) ≤ n)
include pos sorted active small

example {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A] [Fintype A]
    (R : Finset (V → A)) (ne : R.Nonempty) (hr : Fintype.card V = r)
    (size : Fintype.card A ≤ n) (obs : Obstructing R d) (L : ℝ)
    (first : L ≤ ↑(min (a+1) (r-a)) * (Real.log n - Real.log ↑(∏ k ∈ Ico a r, d k)))
    (steps : ∀ i j, List.IsInfix [i,j] (a :: tail) →
      L ≤ Smaller.rate (r-i) (j-i)
        (Real.log n - Real.log ↑(∏ k ∈ Ico i r, d k))
        (Real.log n - Real.log ↑(∏ k ∈ Ico j r, d k))) :
    L ≤ r * Real.log n - Real.log R.card :=
  Smaller.obstruction_loss R ne r n d a tail hr size pos sorted active small L first steps obs

example (L : ℝ)
    (first : L ≤ ↑(min (a+1) (r-a)) * (Real.log n - Real.log ↑(∏ k ∈ Ico a r, d k)))
    (steps : ∀ i j, List.IsInfix [i,j] (a :: tail) →
      L ≤ Smaller.rate (r-i) (j-i)
        (Real.log n - Real.log ↑(∏ k ∈ Ico i r, d k))
        (Real.log n - Real.log ↑(∏ k ∈ Ico j r, d k))) :
    (relationMaximum r n d : ℝ) ≤ (n : ℝ)^r * Real.exp (-L) :=
  Smaller.relation_upper tail pos sorted active small L first steps

example (late : r-a ≤ a+1)
    (steps : ∀ i j, List.IsInfix [i,j] (a :: tail) →
      let δ := Real.log n - Real.log ↑(∏ k ∈ Ico i r, d k)
      let β := Real.log n - Real.log ↑(∏ k ∈ Ico j r, d k)
      ↑(r-i) * δ ≤ Smaller.rate (r-i) (j-i) δ β) :
    relationMaximum r n d ≤ n^a * (∏ k ∈ Ico a r, d k)^(r-a) :=
  Smaller.first_upper tail pos sorted active small late steps
end

-- With exactly two splits the minimum can be written explicitly.
section
variable {r n a b : ℕ} {d : ℕ → ℕ} (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (ab : a < b) (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : (∏ k ∈ Ico a r, d k) ≤ n)
include pos ab active small

example :
    let δ := Real.log n - Real.log ↑(∏ k ∈ Ico a r, d k)
    let β := Real.log n - Real.log ↑(∏ k ∈ Ico b r, d k)
    (relationMaximum r n d : ℝ) ≤ (n : ℝ)^r * Real.exp
      (-min (↑(min (a+1) (r-a)) * δ) (Smaller.rate (r-a) (b-a) δ β)) :=
  Smaller.two_upper pos ab active small

example (late : r-a ≤ a+1)
    (steps : let δ := Real.log n - Real.log ↑(∏ k ∈ Ico a r, d k)
             let β := Real.log n - Real.log ↑(∏ k ∈ Ico b r, d k)
             min (↑(r-a) * δ) (↑(r-b) * β) ≤ Smaller.rate (r-a) (b-a) δ β) :
    relationMaximum r n d ≤ max (n^a * (∏ k ∈ Ico a r, d k)^(r-a))
      (n^b * (∏ k ∈ Ico b r, d k)^(r-b)) :=
  Smaller.two_volumes pos ab active small late steps
end

-- Direct power comparisons, without assumptions on logarithms or on
-- the intermediate rate. Spell out both transfer factors for the stars.
section
variable {r n a b : ℕ} {d : ℕ → ℕ} (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (ab : a < b) (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (late : r-a ≤ a+1)
include pos ab active late

section
variable (long : 3*(b-a)+2 ≤ r-a)
    (growth : n^((b-a)*(r-a-(b-a)-1)) ≤
      d a^(r-a+(b-a)^2-(b-a)-2) * (∏ k ∈ Ico a r, d k)^((b-a)*(r-a-(b-a)-1)))
include long growth

example (small : (∏ k ∈ Ico a r, d k) ≤ n) :
    relationMaximum r n d ≤ n^a * (∏ k ∈ Ico a r, d k)^(r-a) :=
  Smaller.long_upper pos ab active small late long growth

example (K : Type*) [Field K] [Fintype K] (enough : r ≤ Fintype.card K)
    (eq : n = Fintype.card K * ∏ k ∈ Ico a r, d k) :
    relationMaximum r n d = n^a * (∏ k ∈ Ico a r, d k)^(r-a) :=
  Smaller.long_exact pos ab active late long growth K enough eq

example (small : (∏ k ∈ Ico a r, d k) ≤ n) :
    n^a * (∏ k ∈ Ico a r, d k)^(r-a) ≤ (2*r)^a * relationMaximum r n d ∧
      relationMaximum r n d ≤ n^a * (∏ k ∈ Ico a r, d k)^(r-a) :=
  Smaller.long_bounds pos ab active small late long growth

example (small : (∏ k ∈ Ico a r, d k) ≤ n) (room : r ≤ n) :
    let u := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    let v := (2*r)^r * (4*r.factorial)^r.factorial
    let volume := n^a * (∏ k ∈ Ico a r, d k)^(r-a)
    volume ≤ (2*r)^a * (v * starMaximum r n d) ∧ starMaximum r n d ≤ u * volume :=
  Smaller.long_stars pos ab active small late long growth room
end

section
variable (gap : 2 ≤ b-a) (square : r-a = (b-a+1)^2)
    (growth : n^((b-a)^2) ≤ d a^(2*(b-a)-1) * (∏ k ∈ Ico a r, d k)^((b-a)^2))
include gap square growth

example (small : (∏ k ∈ Ico a r, d k) ≤ n) :
    relationMaximum r n d ≤ n^a * (∏ k ∈ Ico a r, d k)^(r-a) :=
  Smaller.family_upper pos ab active small late gap square growth

example (K : Type*) [Field K] [Fintype K] (enough : r ≤ Fintype.card K)
    (eq : n = Fintype.card K * ∏ k ∈ Ico a r, d k) :
    relationMaximum r n d = n^a * (∏ k ∈ Ico a r, d k)^(r-a) :=
  Smaller.family_exact pos ab active late gap square growth K enough eq

example (small : (∏ k ∈ Ico a r, d k) ≤ n) :
    n^a * (∏ k ∈ Ico a r, d k)^(r-a) ≤ (2*r)^a * relationMaximum r n d ∧
      relationMaximum r n d ≤ n^a * (∏ k ∈ Ico a r, d k)^(r-a) :=
  Smaller.family_bounds pos ab active small late gap square growth

example (small : (∏ k ∈ Ico a r, d k) ≤ n) (room : r ≤ n) :
    let u := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    let v := (2*r)^r * (4*r.factorial)^r.factorial
    let volume := n^a * (∏ k ∈ Ico a r, d k)^(r-a)
    volume ≤ (2*r)^a * (v * starMaximum r n d) ∧ starMaximum r n d ≤ u * volume :=
  Smaller.family_stars pos ab active small late gap square growth room
end
end

-- At gap two the square criterion already works with A=44, B=2 and
-- n/D=17. The earlier test would require A ≥ 17².
def squareDegrees (k : ℕ) : ℕ := if k = 8 then 44 else if k = 10 then 2 else 1

#guard_msgs in
example : relationMaximum 17 1496 squareDegrees = 1496^8 * 88^9 := by
  have prod : blockProduct squareDegrees 8 17 = 88 := by decide +kernel
  have pos (k : ℕ) (_ : k ∈ Ico 1 17) : 0 < squareDegrees k := by
    unfold squareDegrees
    split_ifs <;> decide
  have active (k : ℕ) : k ∈ [8,10] ↔ 1 ≤ k ∧ k < 17 ∧ 1 < squareDegrees k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, squareDegrees]
    split_ifs <;> omega
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h := Smaller.family_exact (n := 1496) pos (by decide) active (by decide)
    (by decide) (by decide) (by rw [prod]; decide) (ZMod 17) (by rw [ZMod.card])
    (by rw [ZMod.card, prod])
  rw [prod] at h
  exact h

open Lean
run_cmd do
  for name in [
      ``Stars.Smaller.Loss.nonneg, ``Stars.Smaller.Loss.cond, ``Stars.Smaller.Loss.grow,
      ``Stars.Smaller.cond_witness, ``Stars.Smaller.Loss.average, ``Stars.Smaller.residual,
      ``Stars.Smaller.closed_cost, ``Stars.Smaller.closed_block, ``Stars.Smaller.closed_lower,
      ``Stars.Smaller.suffix_bound, ``Stars.Smaller.suffix_step, ``Stars.Smaller.suffix_chain,
      ``Stars.Smaller.product_mono, ``Stars.Smaller.obstruction_loss,
      ``Stars.Smaller.relation_upper, ``Stars.Smaller.two_upper, ``Stars.Smaller.rate_dominates,
      ``Stars.Smaller.rate_le, ``Stars.Smaller.rate_long_iff, ``Stars.Smaller.rate_long,
      ``Stars.Smaller.rate_square, ``Stars.Smaller.first_upper, ``Stars.Smaller.two_volumes,
      ``Stars.Smaller.long_upper, ``Stars.Smaller.family_upper,
      ``Stars.Smaller.suffix_maximum_lower, ``Stars.Smaller.suffix_field_lower,
      ``Stars.Smaller.suffix_stars_of_upper, ``Stars.Smaller.family_exact,
      ``Stars.Smaller.family_bounds, ``Stars.Smaller.family_stars, ``Stars.Smaller.long_exact,
      ``Stars.Smaller.long_bounds, ``Stars.Smaller.long_stars] do
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
LEAN

lean -j1 -M5000 -DwarningAsError=true --stdin <<'LEAN'
import StarFourTransfer
open Stars Finset

-- The combinatorial conclusion is independent of the ambient alphabet.
example {V : Type*} [Fintype V] [DecidableEq V] {F G : Finset V → Prop}
    (h : FourTail.System F G) (large : 8 ≤ Fintype.card V) :
    Fintype.card V ≤ 9 ∧ (∀ x, ¬ F {x}) ∧ ∃ x y z, FourTail.Transversal F G x y z :=
  FourTail.structure_theorem h large

example {r n a : ℕ} {d : ℕ → ℕ} {R : Finset (Fin r → Fin n)}
    (tail : a+4 = r) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [a,a+1] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) (obs : Obstructing R d)
    (big : max (n^a * (d a * d (a+1))^4) (n^(a+1) * d (a+1)^3) < R.card) :
    FourTail.System (FourTail.Rich R (d a * d (a+1))) (FourTail.Rich R (d (a+1))) :=
  FourTail.rich_system tail pos active obs big

example {r n : ℕ} (d : ℕ → ℕ) (lo : 8 ≤ r) (hi : r ≤ 9)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i)
    (fst : 1 < d (r-4)) (snd : 1 < d (r-3))
    (fit : d (r-4) * d (r-3) ≤ n) :
    ∃ R : Finset (Fin r → Fin n), Obstructing R d ∧
      R.card = n^(r-3) * (d (r-4) * d (r-3)) * (min (d (r-4)) (d (r-3)))^2 :=
  FourLower.grouped_relation d lo hi pos fst snd fit

section
variable (r n a b : ℕ) (d : ℕ → ℕ)
    (large : 8 ≤ r) (tail : a+4 = r) (pos : ∀ i ∈ Ico 1 r, 0 < d i)
include large tail pos

example (ab : a < b) (active : ∀ i, i ∈ [a,b] ↔ 1 ≤ i ∧ i < r ∧ 1 < d i)
    (fit : d a * d b ≤ n) :
    let K := max (n^a * (d a * d b)^4) (n^b * d b^(r-b))
    let extra := n^(r-3) * (d a * d b) * (min (d a) (d b))^2
    let M := if b = a+1 ∧ r ≤ 9 then max K extra else K
    M ≤ (2*r)^b * relationMaximum r n d ∧ relationMaximum r n d ≤ M :=
  FourTail.formula_bounds large tail pos ab active fit

example (ab : a < b) (active : ∀ i, i ∈ [a,b] ↔ 1 ≤ i ∧ i < r ∧ 1 < d i)
    (fit : d a * d b ≤ n) (room : r ≤ n) :
    let u := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    let v := (2*r)^r * (4*r.factorial)^r.factorial
    let K := max (n^a * (d a * d b)^4) (n^b * d b^(r-b))
    let extra := n^(r-3) * (d a * d b) * (min (d a) (d b))^2
    let M := if b = a+1 ∧ r ≤ 9 then max K extra else K
    M ≤ (2*r)^b * (v * starMaximum r n d) ∧ starMaximum r n d ≤ u * M :=
  FourTail.formula_stars large tail pos ab active fit room

example (small : r ≤ 9)
    (active : ∀ i, i ∈ [a,a+1] ↔ 1 ≤ i ∧ i < r ∧ 1 < d i)
    (fit : d a * d (a+1) ≤ n)
    (wins : max (n^a * (d a * d (a+1))^4) (n^(a+1) * d (a+1)^(r-(a+1))) ≤
      n^(r-3) * (d a * d (a+1)) * (min (d a) (d (a+1)))^2) :
    relationMaximum r n d = n^(r-3) * (d a * d (a+1)) * (min (d a) (d (a+1)))^2 :=
  FourTail.grouped_exact large small tail pos active fit wins
end

-- At both ranks the extra term doubles the larger suffix bound.
def fourDegrees (a i : ℕ) : ℕ := if i = a ∨ i = a+1 then 2 else 1

private theorem fourPos (r a : ℕ) (i : ℕ) (_ : i ∈ Ico 1 r) : 0 < fourDegrees a i := by
  unfold fourDegrees
  split <;> decide

private theorem fourActive {r a : ℕ} (lo : 1 ≤ a) (hi : a+1 < r) (i : ℕ) :
    i ∈ [a,a+1] ↔ 1 ≤ i ∧ i < r ∧ 1 < fourDegrees a i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, fourDegrees]
  split <;> omega

example : relationMaximum 8 64 (fourDegrees 4) = 2^34 := by
  have h := FourTail.grouped_exact (n := 64) (by decide) (by decide) (by decide)
    (fourPos 8 4) (fourActive (by decide) (by decide)) (by decide) (by decide)
  exact h.trans (by decide)

example : relationMaximum 9 64 (fourDegrees 5) = 2^40 := by
  have h := FourTail.grouped_exact (n := 64) (by decide) (by decide) (by decide)
    (fourPos 9 5) (fourActive (by decide) (by decide)) (by decide) (by decide)
  exact h.trans (by decide)

open Lean
run_cmd do
  for name in [
      ``Stars.FourTail.System.linear, ``Stars.FourTail.System.triple_closed, ``Stars.FourTail.System.block,
      ``Stars.FourTail.Block.inside, ``Stars.FourTail.Block.apart, ``Stars.FourTail.Block.no_single,
      ``Stars.FourTail.Block.no_pair, ``Stars.FourTail.Block.no_triple, ``Stars.FourTail.no_singleton,
      ``Stars.FourTail.two_blocks, ``Stars.FourTail.case_one, ``Stars.FourTail.case_two,
      ``Stars.FourTail.structure_theorem, ``Stars.FourTail.Rich.union, ``Stars.FourTail.prefix_count,
      ``Stars.FourTail.rich_piece, ``Stars.FourTail.rich_cost, ``Stars.FourTail.rich_system,
      ``Stars.FourLower.linked_relation, ``Stars.FourLower.Linked.single, ``Stars.FourLower.Linked.complete,
      ``Stars.FourLower.Linked.obstructing, ``Stars.FourLower.grouped_relation, ``Stars.FourLower.grouped_lower,
      ``Stars.FourTail.Charge.mono, ``Stars.FourTail.Charge.count, ``Stars.FourTail.Charge.step,
      ``Stars.FourTail.charge_one, ``Stars.FourTail.charge_pair, ``Stars.FourTail.charge_triple,
      ``Stars.FourTail.Transversal.charge, ``Stars.FourTail.Transversal.count,
      ``Stars.FourTail.two_products, ``Stars.FourTail.classification,
      ``Stars.FourTail.adjacent_of_classification,
      ``Stars.FourTail.adjacent_upper, ``Stars.FourTail.gap_upper, ``Stars.FourTail.formula_upper,
      ``Stars.FourTail.suffixes_lower, ``Stars.FourTail.grouped_lower, ``Stars.FourTail.formula_lower,
      ``Stars.FourTail.grouped_exact, ``Stars.FourTail.formula_bounds, ``Stars.FourTail.formula_stars] do
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
LEAN

lean -j1 -M5000 -DwarningAsError=true --stdin <<'LEAN'
import StarNestedLower

open Finset
namespace Stars

section
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

-- Rows are complements in I. Require the extra index to be outside Y.
example (I : Finset V) (X : Finset ι) (C : ι → Finset V) (d : ℕ)
    (shift : 2 ≤ d) (many : I.card + d ≤ X.card)
    (fail : ¬ ∃ Y ⊆ X, Y.Nonempty ∧ (I \ Y.biUnion C).card + d = Y.card ∧
      ∃ e ∈ X \ Y, Disjoint (I \ Y.biUnion C) (C e)) :
    X.card = I.card + d ∧ ∀ i ∈ X, Disjoint I (C i) :=
  extra_row_rigidity shift many fail

example (Ω : Finset V) (b c : ℕ) (size : Ω.card = b + c) (lt : b < c)
    (Good : Finset V → Prop) (empty : Good ∅)
    (join : ∀ {S T}, Good S → Good T → Good (S ∪ T))
    (pieces : ∀ P ⊆ Ω, P.card = b → ∃ T ⊆ P, T.Nonempty ∧ Good T) :
    ∃ S ⊆ Ω, S.card = c ∧ Good S ∧ ∃ y ∈ Ω \ S, Good (insert y S) :=
  select_nested Ω b c size lt Good empty join pieces
end

section
variable {r n a b : ℕ} {d : ℕ → ℕ}
  (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : b = a+1)
  (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
  (rank : 2*b < r)
include pos ab active rank

example (R : Finset (Fin r → Fin n)) (obs : Obstructing R d) :
    R.card ≤ max (n^(r-b-1) * (d a * d b)^(b+1))
      (n^(r-b) * (d a * d b)^(b-1) * d a) :=
  Nested.obstruction_bound pos ab active rank obs

example : relationMaximum r n d ≤ max (n^(r-b-1) * (d a * d b)^(b+1))
    (n^(r-b) * (d a * d b)^(b-1) * d a) :=
  Nested.relation_upper n pos ab active rank

example (fit : d a * d b ≤ n) :
    relationMaximum r n d = max (n^(r-b-1) * (d a * d b)^(b+1))
      (n^(r-b) * (d a * d b)^(b-1) * d a) :=
  Nested.relation_exact pos ab active rank fit

example (fit : d a * d b ≤ n) (room : r ≤ n) :
    let u := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    let v := (2*r)^r * (4*r.factorial)^r.factorial
    let M := max (n^(r-b-1) * (d a * d b)^(b+1)) (n^(r-b) * (d a * d b)^(b-1) * d a)
    starMaximum r n d ≤ u * M ∧ M ≤ v * starMaximum r n d :=
  Nested.star_bounds room pos ab active rank fit
end

-- Test the new endpoint 2b + 1 with different winners and a tie.
def nestedDegrees (k : ℕ) : ℕ := if k = 4 then 2 else if k = 5 then 3 else 1

example : relationMaximum 11 12 nestedDegrees = 11609505792 ∧
    relationMaximum 11 18 nestedDegrees = 88159684608 ∧
    relationMaximum 11 30 nestedDegrees = 1889568000000 := by
  have pos (k : ℕ) (_ : k ∈ Ico 1 11) : 0 < nestedDegrees k := by
    unfold nestedDegrees
    split_ifs <;> decide
  have active (k : ℕ) : k ∈ [4,5] ↔ 1 ≤ k ∧ k < 11 ∧ 1 < nestedDegrees k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, nestedDegrees]
    split_ifs <;> omega
  have eq (n : ℕ) (fit : 6 ≤ n) : relationMaximum 11 n nestedDegrees =
      max (n^5 * 6^6) (n^6 * 6^4 * 2) :=
    Nested.relation_exact pos (by decide) active (by decide) fit
  rw [eq 12 (by decide), eq 18 (by decide), eq 30 (by decide)]
  decide +kernel

end Stars

open Lean
run_cmd do
  for name in [
      ``Stars.extra_row_shift_one, ``Stars.extra_row_rigidity, ``Stars.extra_row,
      ``Stars.select_nested, ``Stars.Nested.safe_union, ``Stars.Nested.safe_piece,
      ``Stars.Nested.replacement, ``Stars.Nested.obstruction_bound,
      ``Stars.Nested.relation_upper, ``Stars.Nested.star_upper,
      ``Stars.Nested.relation_exact, ``Stars.Nested.star_bounds] do
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
LEAN
lean -j1 -M5000 -DwarningAsError=true --stdin <<'LEAN'
import StarGreedySharp
open Finset Stars Stars.Extras

namespace RowCheck

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

def common (I : Finset V) (P : Finset ι) (R : ι → Finset V) :=
  I.filter fun x => ∀ i ∈ P, x ∈ R i

omit [DecidableEq ι] in
private theorem agrees (I : Finset V) (P : Finset ι) (R : ι → Finset V) :
    I \ (P.biUnion fun i => I \ R i) = common I P R := by
  ext x
  by_cases hx : x ∈ I
  · simp [common, hx]
  · simp [common, hx]

example (I : Finset V) (X : Finset ι) (R : ι → Finset V)
    {q d : ℕ} (hq : 1 ≤ q) (hd : 2*q+1 ≤ d) (many : I.card+d+q ≤ X.card) :
    ∃ P ⊆ X, P.Nonempty ∧ (common I P R).card + d = P.card ∧
    ∃ E ⊆ X, Disjoint E P ∧ E.card = q ∧ ∀ e ∈ E, common I P R ⊆ R e := by
  obtain ⟨P,ps,ne,size,E,es,ec,ok⟩ := Extras.sharp_rows I X (fun i => I \ R i) hq hd many
  rw [agrees] at size
  refine ⟨P,ps,ne,size,E,es.trans sdiff_subset,disjoint_left.mpr ?_,ec,?_⟩
  · exact fun _ he => (mem_sdiff.mp (es he)).2
  intro e he x hx
  have sep := ok e he
  rw [agrees] at sep
  by_contra bad
  exact disjoint_left.mp sep hx (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,bad⟩)

example (I : Finset V) (X : Finset ι) (R : ι → Finset V)
    {q d : ℕ} (hq : 1 ≤ q) (hd : q+1 ≤ d) (many : I.card+d+q ≤ X.card) :
    ∃ P ⊆ X, P.Nonempty ∧ (common I P R).card + d = P.card ∧
    ∃ Q ⊆ X, P ⊂ Q ∧ (common I Q R).card + (d+q) = Q.card := by
  obtain ⟨P,ps,ne,size,Q,qs,pq,big⟩ := Extras.sharp_nested I X (fun i => I \ R i) hq hd many
  rw [agrees] at size big
  refine ⟨P,ps,ne,size,Q,qs,⟨pq,?_⟩,big⟩
  intro back
  have same := Finset.Subset.antisymm pq back
  subst Q
  omega

example (I : Finset V) (X : Finset ι) (R : ι → Finset V)
    {q d : ℕ} (hq : 1 ≤ q) (hd : 35*q+57 ≤ 19*d) (many : I.card+d+q ≤ X.card) :
    ∃ P ⊆ X, P.Nonempty ∧ (common I P R).card + d = P.card ∧
    ∃ E ⊆ X, Disjoint E P ∧ E.card = q ∧ ∀ e ∈ E, common I P R ⊆ R e := by
  obtain ⟨P,ps,ne,size,E,es,ec,ok⟩ := Extras.improved_rows I X (fun i => I \ R i) hq (Or.inr hd) many
  rw [agrees] at size
  refine ⟨P,ps,ne,size,E,es.trans sdiff_subset,disjoint_left.mpr ?_,ec,?_⟩
  · exact fun _ he => (mem_sdiff.mp (es he)).2
  intro e he x hx
  have sep := ok e he
  rw [agrees] at sep
  by_contra bad
  exact disjoint_left.mp sep hx (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,bad⟩)


example (I : Finset V) (X : Finset ι) (C : ι → Finset V)
    (many : I.card+38+19 ≤ X.card) : ExtraRows I X C 19 38 :=
  improved_rows I X C (by decide) (Or.inr (by decide)) many

example (I : Finset V) (X : Finset ι) (C : ι → Finset V)
    {q d : ℕ} (hq : 1 ≤ q) (hd : 35*q+57 ≤ 19*d) (many : I.card+d+q ≤ X.card+1)
    (fail : ¬ ExtraRows I X C q d) : X.card+1 = I.card+d+q ∧ ∀ i ∈ X, Disjoint I (C i) :=
  improved_rigidity hq (Or.inr hd) many fail

end RowCheck

section
variable {r n a b : ℕ} {d : ℕ → ℕ}
  (rank : 2*b < r) (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
  (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
include rank pos ab active

example :
    let t := min (a+1) (b-a)
    relationMaximum r n d ≤ max (n^(r-b-1) * (d a*d b)^(b+1))
      (n^(r-a-1) * (d a*d b)^(a+1-t) * d a^t) :=
  all_gaps_upper n rank pos ab active

example (fit : d a*d b ≤ n) :
    let t := min (a+1) (b-a)
    let G := max (n^(r-b-1) * (d a*d b)^(b+1))
      (n^(r-a-1) * (d a*d b)^(a+1-t) * d a^t)
    relationMaximum r n d ≤ G ∧
      G ≤ (a+1).choose (min (a+1) (b-a)) * relationMaximum r n d :=
  all_gaps_relation rank pos ab active fit

example (fit : d a*d b ≤ n) (room : r ≤ n) :
    let t := min (a+1) (b-a)
    let G := max (n^(r-b-1) * (d a*d b)^(b+1))
      (n^(r-a-1) * (d a*d b)^(a+1-t) * d a^t)
    let u := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    let v := (2*r)^r * (4*r.factorial)^r.factorial
    starMaximum r n d ≤ u * G ∧
      G ≤ (a+1).choose (min (a+1) (b-a)) * (v * starMaximum r n d) :=
  all_gaps_stars rank pos ab active fit room

example (fit : d a*d b ≤ n) (wide : a ≤ b-a) :
    let t := min (a+1) (b-a)
    relationMaximum r n d = max (n^(r-b-1) * (d a*d b)^(b+1))
      (n^(r-a-1) * (d a*d b)^(a+1-t) * d a^t) :=
  exact_wide pos ab active fit rank wide

example (fit : d a*d b ≤ n) (K : Type*) [Field K] [Fintype K]
    (enough : a+1 ≤ d b) (eq : Fintype.card K = d b) :
    let t := min (a+1) (b-a)
    relationMaximum r n d = max (n^(r-b-1) * (d a*d b)^(b+1))
      (n^(r-a-1) * (d a*d b)^(a+1-t) * d a^t) :=
  exact_field pos ab active fit rank K enough eq
end

-- Gap three at the first rank strictly above twice the final split.
def greedyDegrees (k : ℕ) : ℕ := if k = 7 then 2 else if k = 10 then 8 else 1

example : relationMaximum 21 100 greedyDegrees = 100^10 * 16^11 := by
  have pos (k : ℕ) (_ : k ∈ Ico 1 21) : 0 < greedyDegrees k := by
    unfold greedyDegrees
    split_ifs <;> decide
  have active (k : ℕ) : k ∈ [7,10] ↔ 1 ≤ k ∧ k < 21 ∧ 1 < greedyDegrees k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, greedyDegrees]
    split_ifs <;> omega
  exact all_gaps_exact (n := 100) (by decide) pos (by decide) active (by decide) (by decide)

open Lean
run_cmd do
  for name in [
      ``Stars.Extras.one, ``Stars.Extras.restrict_row,
      ``Stars.Extras.restrict_column, ``Stars.Extras.full_bound,
      ``Stars.Extras.meet, ``Stars.Extras.heavy,
      ``Stars.Extras.shift_one, ``Stars.Extras.cheap_step,
      ``Stars.Extras.two_costs, ``Stars.Extras.forced_costs,
      ``Stars.Extras.forced_set, ``Stars.Extras.forced_union,
      ``Stars.Extras.representatives, ``Stars.Extras.interpolate,
      ``Stars.Extras.largest_free, ``Stars.Extras.marked_lower,
      ``Stars.Extras.alphabet_lower, ``Stars.Extras.code_lower,
      ``Stars.Extras.field_lower, ``Stars.Extras.packing_code,
      ``Stars.Extras.packing_lower, ``Stars.Extras.Sharp.choose_miss,
      ``Stars.Extras.Sharp.miss_le, ``Stars.Extras.Sharp.column_bounds,
      ``Stars.Extras.Sharp.one_omission, ``Stars.Extras.Sharp.column_ratio,
      ``Stars.Extras.Sharp.row_ratio, ``Stars.Extras.Sharp.heavy_bound,
      ``Stars.Extras.Sharp.failure_path, ``Stars.Extras.Sharp.transfer,
      ``Stars.Extras.Sharp.grow, ``Stars.Extras.Sharp.nested,
      ``Stars.Extras.Sharp.nested_of_extra, ``Stars.Extras.Sharp.column_restore,
      ``Stars.Extras.Sharp.nested_rules, ``Stars.Extras.Sharp.nested_base,
      ``Stars.Extras.Sharp.nested_equal, ``Stars.Extras.Sharp.nested_strict,
      ``Stars.Extras.sharp_nested_rigidity, ``Stars.Extras.sharp_nested,
      ``Stars.Extras.Sharp.wide_input, ``Stars.Extras.Sharp.products,
      ``Stars.Extras.Sharp.Gain.weaken, ``Stars.Extras.Sharp.single,
      ``Stars.Extras.Sharp.positive_num, ``Stars.Extras.Sharp.march,
      ``Stars.Extras.Sharp.seed, ``Stars.Extras.Sharp.cost,
      ``Stars.Extras.Sharp.table, ``Stars.Extras.Sharp.finish,
      ``Stars.Extras.Sharp.finite, ``Stars.Extras.Sharp.large,
      ``Stars.Extras.improved_rigidity, ``Stars.Extras.sharp_rigidity,
      ``Stars.Extras.improved_rows, ``Stars.Extras.sharp_rows,
      ``Stars.Extras.common_steps, ``Stars.Extras.cover_rows,
      ``Stars.Extras.covered_union, ``Stars.Extras.forced_window,
      ``Stars.Extras.nested_impossible, ``Stars.Extras.cheap_limit,
      ``Stars.Extras.zero_extra, ``Stars.Extras.greedy_rows_of_positive,
      ``Stars.Extras.nested_members, ``Stars.Extras.covering_member,
      ``Stars.Extras.greedy_obstruction, ``Stars.Extras.greedy_upper,
      ``Stars.Extras.all_gaps_rows, ``Stars.Extras.all_gaps_nested,
      ``Stars.Extras.all_gaps_upper, ``Stars.Extras.all_gaps_relation,
      ``Stars.Extras.all_gaps_stars, ``Stars.Extras.all_gaps_exact,
      ``Stars.Extras.exact_field, ``Stars.Extras.exact_wide] do
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
LEAN
lean -j1 -M2500 -DwarningAsError=true --stdin <<'LEAN'
import StarFirstAnyTransfer
open Finset Stars Stars.FirstAny

section
variable {r n b c : ℕ} {d : ℕ → ℕ}
  (size : r = b+c) (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
  (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
  (fit : d 1 * d b ≤ n)
include pos ab active fit
include size

example :
    let s := min (b+1) (r-1)
    let D := d 1 * d b
    let H := max (max (n^(r-s) * D^s)
      (if b = 2 then n^(r-2) * d 1 * D else n^(r-2) * d 1^2))
      (max (n^b * d b^c) (if c = b ∧ Odd b then n^b * D * d b^(b-1) else 0))
    relationMaximum r n d ≤ H ∧
      2^b * H ≤ 3^b * r.choose c * relationMaximum r n d :=
  first_pair_relation size pos ab active fit

example (room : r ≤ n) :
    let u := r^r * (2 * (r*r*((r*r+1)*(2*r.factorial)))^r.factorial)
    let v := (2*r)^r * (4*r.factorial)^r.factorial
    let H := formula r n b c (d 1) (d b)
    starMaximum r n d ≤ u * H ∧
      2^b * H ≤ 3^b * r.choose c * (v * starMaximum r n d) :=
  first_pair_stars size pos ab active fit room

example (dvd : d b ∣ n) :
    formula r n b c (d 1) (d b) ≤ r.choose c * relationMaximum r n d :=
  divisible_lower size pos ab active fit dvd

example (two : 2 ≤ c)
    (big : n^b * d b^c ≤ max (max (prefixValue r n b (d 1) (d b))
      (markedPair r n b (d 1) (d b))) (paired n b c (d 1) (d b))) :
    relationMaximum r n d = formula r n b c (d 1) (d b) :=
  first_pair_exact size two pos ab active fit (.inl big)

example (two : 2 ≤ c) (K : Type*) [Field K] [Fintype K]
    (enough : r ≤ Fintype.card K) (eq : n = Fintype.card K * d b) :
    relationMaximum r n d = formula r n b c (d 1) (d b) :=
  first_pair_field size two pos ab active fit K enough eq

omit size
example (rank : r = b+1) :
    formula r n b 1 (d 1) (d b) ≤ 2 * relationMaximum r n d :=
  endpoint_lower rank pos ab active fit

example (rank : r = b+1) (dvd : d 1 * d b ∣ n) :
    relationMaximum r n d = formula r n b 1 (d 1) (d b) :=
  first_pair_endpoint rank pos ab active fit (.inl dvd)

end

private def pairedFive (k : ℕ) := if k = 1 then 2 else if k = 5 then 2^25 else 1

-- The odd-middle term exceeds the other three.
example : relationMaximum 10 (2^31) pairedFive = 2^281 := by
  have pos : ∀ k ∈ Ico 1 10, 0 < pairedFive k := by
    intro k _
    unfold pairedFive
    split_ifs <;> decide
  have active : ∀ k, k ∈ [1,5] ↔ 1 ≤ k ∧ k < 10 ∧ 1 < pairedFive k := by
    intro k
    simp only [List.mem_cons,List.not_mem_nil,or_false,pairedFive]
    split_ifs <;> omega
  rw [first_pair_exact (c := 5) (n := 2^31) (by decide) (by decide) pos (by decide)
    active (by decide) (.inl (by decide +kernel))]
  decide +kernel

private def finalFour (k : ℕ) := if k = 1 then 2 else if k = 4 then 3 else 1

-- Neither degree divides 13. The cyclic sum still attains the last term.
example : relationMaximum 5 13 finalFour = 85683 := by
  have pos : ∀ k ∈ Ico 1 5, 0 < finalFour k := by
    intro k _
    unfold finalFour
    split_ifs <;> decide
  have active : ∀ k, k ∈ [1,4] ↔ 1 ≤ k ∧ k < 5 ∧ 1 < finalFour k := by
    intro k
    simp only [List.mem_cons,List.not_mem_nil,or_false,finalFour]
    split_ifs <;> omega
  rw [first_pair_endpoint (n := 13) (by decide) pos (by decide) active (by decide)
    (.inr (by decide))]
  decide

open Lean
run_cmd do
  for name in [
      ``Stars.Nested.cyclic, ``Stars.FirstAny.mem_K,
      ``Stars.FirstAny.arrow_out, ``Stars.FirstAny.avoid_in_set,
      ``Stars.FirstAny.first_facts, ``Stars.select_singletons,
      ``Stars.FirstAny.reach_bound, ``Stars.FirstAny.target_bound,
      ``Stars.FirstAny.no_two_steps, ``Stars.FirstAny.support_product,
      ``Stars.FirstAny.mixed_bound, ``Stars.FirstAny.arrow_free_bound,
      ``Stars.FirstAny.mixed_compare, ``Stars.FirstAny.late_bound,
      ``Stars.FirstAny.mates_exist, ``Stars.FirstAny.Mates.diff,
      ``Stars.FirstAny.Mates.untouched, ``Stars.FirstAny.Mates.transversal,
      ``Stars.FirstAny.Mates.closed, ``Stars.FirstAny.Mates.free,
      ``Stars.FirstAny.Mates.safe_pair, ``Stars.FirstAny.Mates.padding,
      ``Stars.FirstAny.middle_bound, ``Stars.FirstAny.obstruction_bound,
      ``Stars.FirstAny.odd_lower, ``Stars.FirstAny.pair_lower,
      ``Stars.FirstAny.paired_lower, ``Stars.FirstAny.prefix_lower,
      ``Stars.FirstAny.two_relation_bound, ``Stars.FirstAny.last_formula,
      ``Stars.FirstAny.last_bounds, ``Stars.FirstAny.formula_upper,
      ``Stars.FirstAny.final_suffix, ``Stars.FirstAny.first_blocks,
      ``Stars.FirstAny.endpoint_terms, ``Stars.FirstAny.endpoint_lower,
      ``Stars.FirstAny.packed_suffix, ``Stars.FirstAny.scaled_lower,
      ``Stars.FirstAny.uniform_lower, ``Stars.FirstAny.divisible_lower,
      ``Stars.FirstAny.first_pair_relation, ``Stars.FirstAny.first_pair_stars,
      ``Stars.FirstAny.first_pair_exact, ``Stars.FirstAny.first_pair_field,
      ``Stars.FirstAny.first_pair_endpoint] do
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
LEAN
leanchecker -v "${modules[@]}"
