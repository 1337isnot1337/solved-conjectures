-- Adapted from @bhiaibogf's proof for solved-conjectures #1254.
-- https://prove2.me/submissions/c0cfdc98-44ef-4a5b-864d-d7d0abe99602
-- Apache-2.0. See lean/LICENSE-formalpedia.
-- Port to Lean 4.35 with explicit imports and a separate namespace.

import Mathlib.Tactic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace LCMWitness

open scoped BigOperators Function

def certificatePrimes (b : ℕ) : List ℕ :=
  (List.range (b + 1)).filter (fun p => decide p.Prime)

lemma certificatePrimes_nodup (b : ℕ) : (certificatePrimes b).Nodup :=
  List.nodup_range.filter _

lemma certificatePrimes_mem {p b : ℕ} : p ∈ certificatePrimes b ↔ p ∈ b.primesLE := by
  simp [certificatePrimes, Nat.mem_primesLE]

def markIndices (flags : ByteArray) (indices : List ℕ) : ByteArray :=
  indices.foldl (fun flags i => flags.set! i 0) flags

lemma markIndices_size (flags : ByteArray) (indices : List ℕ) :
    (markIndices flags indices).size = flags.size := by
  induction indices generalizing flags with
  | nil => rfl
  | cons i indices ih =>
    change (markIndices (flags.set! i 0) indices).size = _
    rw [ih, ByteArray.size_set!]

lemma markIndices_get (flags : ByteArray) (indices : List ℕ) (k : ℕ) (hk : k < flags.size) :
    (markIndices flags indices)[k]! = if k ∈ indices then 0 else flags[k]! := by
  induction indices generalizing flags with
  | nil => simp [markIndices]
  | cons i indices ih =>
    have hk0 : k < (flags.set! i 0).size := by simpa using hk
    change (markIndices (flags.set! i 0) indices)[k]! = _
    rw [ih _ hk0]
    by_cases hi : i = k
    · subst i
      simp [ByteArray.getElem!_set!_self _ _ _ hk]
    · by_cases hmem : k ∈ indices <;> simp [List.mem_cons, Ne.symm hi, hi, hmem]

lemma fold_range {α : Type} (n : ℕ) (g : α → ℕ → α) (a : α) :
    (List.range n).foldl g a = n.fold (fun i _ acc => g acc i) a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, Nat.fold_succ, ih]; rfl

def makeFlags (n : ℕ) : ByteArray :=
  n.fold (fun _ _ flags => flags.push 1) (ByteArray.emptyWithCapacity n)

lemma makeFlags_data (n : ℕ) : (makeFlags n).data = Array.replicate n 1 := by
  have h (cap k : ℕ) :
      (k.fold (fun _ _ (flags : ByteArray) => flags.push 1) (ByteArray.emptyWithCapacity cap)).data =
        Array.replicate k 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.fold_succ, ByteArray.data_push, ih, Array.replicate_succ]
  exact h n n

lemma makeFlags_size (n : ℕ) : (makeFlags n).size = n := by
  rw [← ByteArray.size_data, makeFlags_data, Array.size_replicate]

lemma makeFlags_get (n k : ℕ) (h : k < n) : (makeFlags n)[k]! = 1 := by
  rw [getElem!_pos _ _ (by simpa only [makeFlags_size] using h)]
  change (makeFlags n).data[k]'(by simpa only [ByteArray.size_data, makeFlags_size] using h) = 1
  simp [makeFlags_data]

def oddCompositeCount (B d : ℕ) : ℕ := (B / d + 2 - d) / 2

def oddCompositeIndex (d j : ℕ) : ℕ := d * d / 2 + d * j

lemma oddCompositeIndex_eq {d j : ℕ} :
    oddCompositeIndex d j = (d * (d + 2 * j)) / 2 := by
  unfold oddCompositeIndex
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
  omega

def oddCompositeIndices (B d : ℕ) : List ℕ :=
  (List.range (oddCompositeCount B d)).map (oddCompositeIndex d)

lemma oddCompositeIndices_mem {B d p : ℕ} (hd : 0 < d) (hdo : d % 2 = 1)
    (hpo : p % 2 = 1) (hpB : p ≤ B) :
    p / 2 ∈ oddCompositeIndices B d ↔ d * d ≤ p ∧ d ∣ p := by
  simp only [oddCompositeIndices, List.mem_map, List.mem_range, oddCompositeIndex_eq]
  constructor
  · rintro ⟨j, _, hj⟩
    have hodd : d * (d + 2 * j) % 2 = 1 := Nat.odd_mul_odd hdo (by omega)
    have heq : d * (d + 2 * j) = p := by omega
    rw [← heq]
    exact ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), dvd_mul_right _ _⟩
  · rintro ⟨hle, ⟨v, rfl⟩⟩
    have hleft : d ≤ v := Nat.le_of_mul_le_mul_left hle hd
    have hright : v ≤ B / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hpB)
    rw [Nat.mul_mod, hdo, Nat.one_mul, Nat.mod_mod] at hpo
    have heven : v = d + 2 * ((v - d) / 2) := by omega
    refine ⟨(v - d) / 2, ?_, ?_⟩
    · unfold oddCompositeCount
      omega
    · rw [← heven]

def markOddMultiples (B : ℕ) (flags : ByteArray) (d : ℕ) : ByteArray :=
  (oddCompositeCount B d).fold (fun j _ acc => acc.set! (oddCompositeIndex d j) 0) flags

lemma markOddMultiples_eq (B : ℕ) (flags : ByteArray) (d : ℕ) :
    markOddMultiples B flags d = markIndices flags (oddCompositeIndices B d) := by
  rw [markIndices, oddCompositeIndices, List.foldl_map, fold_range]
  rfl

def oddSieveMark (B : ℕ) (flags : ByteArray) (trial : List ℕ) : ByteArray :=
  trial.foldl (markOddMultiples B) flags

lemma oddSieveMark_get (B : ℕ) (flags : ByteArray) (trial : List ℕ) {k : ℕ}
    (hk : k < flags.size) :
    (oddSieveMark B flags trial)[k]! =
      if ∃ d ∈ trial, k ∈ oddCompositeIndices B d then 0 else flags[k]! := by
  induction trial generalizing flags with
  | nil => simp [oddSieveMark]
  | cons d trial ih =>
    change (oddSieveMark B (markOddMultiples B flags d) trial)[k]! = _
    rw [markOddMultiples_eq, ih _ (by simpa [markIndices_size] using hk), markIndices_get _ _ _ hk]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    by_cases h : k ∈ oddCompositeIndices B d <;> simp [h]

def collectOddFlags (flags : ByteArray) (n : ℕ) : List ℕ :=
  (n.fold (fun i _ acc =>
    if 1 ≤ i ∧ flags[i]! = 1 then (2 * i + 1) :: acc else acc) ([] : List ℕ)).reverse

lemma collectOddFlags_eq (flags : ByteArray) (n : ℕ) :
    collectOddFlags flags n =
      ((List.range n).filter (fun i => decide (1 ≤ i ∧ flags[i]! = 1))).map (fun i => 2 * i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold collectOddFlags at ih ⊢
    rw [Nat.fold_succ, List.range_succ, List.filter_append, List.map_append]
    by_cases h : 1 ≤ n ∧ flags[n]! = 1
    · simp [h, ih]
    · simp [h, ih]

def oddTrial (B : ℕ) : List ℕ :=
  (certificatePrimes B.sqrt).filter fun p => p % 2 = 1

lemma oddTrial_mem {d B : ℕ} : d ∈ oddTrial B ↔ d ≤ B.sqrt ∧ d.Prime ∧ d % 2 = 1 := by
  simp [oddTrial, certificatePrimes_mem, Nat.mem_primesLE, and_assoc]

def sievedPrimes (B : ℕ) : List ℕ :=
  if B < 2 then []
  else
    let n := (B + 1) / 2
    let flags := oddSieveMark B (makeFlags n) (oddTrial B)
    2 :: collectOddFlags flags n

lemma certPrime_pairwise (B : ℕ) : (certificatePrimes B).Pairwise (· < ·) :=
  (List.pairwise_lt_range (n := B + 1)).filter _

lemma collectOddFlags_pairwise (flags : ByteArray) (n : ℕ) :
    (collectOddFlags flags n).Pairwise (· < ·) := by
  rw [collectOddFlags_eq, List.pairwise_map]
  exact ((List.pairwise_lt_range (n := n)).filter _).imp (fun {a b} h => by omega)

lemma sievedPrimes_eq (B : ℕ) : sievedPrimes B = certificatePrimes B := by
  refine List.Pairwise.eq_of_mem_iff ?_ (certPrime_pairwise B) ?_
  · unfold sievedPrimes
    split
    · simp
    · rw [List.pairwise_cons]
      refine ⟨?_, collectOddFlags_pairwise _ _⟩
      simp only [collectOddFlags_eq, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      rintro _ ⟨i, ⟨_, hi, _⟩, rfl⟩
      omega
  · intro p
    rw [certificatePrimes_mem, Nat.mem_primesLE]
    by_cases hB : B < 2
    · simp only [sievedPrimes, ite_eq_left hB, List.not_mem_nil, false_iff]
      exact fun h => by have := h.2.two_le; omega
    · simp only [sievedPrimes, ite_eq_right hB, List.mem_cons, collectOddFlags_eq,
        List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro (rfl | ⟨i, ⟨hi, hpos, hf⟩, rfl⟩)
        · exact ⟨by omega, Nat.prime_two⟩
        · have hpB : 2 * i + 1 ≤ B := by omega
          have hpo : (2 * i + 1) % 2 = 1 := by omega
          refine ⟨hpB, ?_⟩
          by_contra hc
          let d := (2 * i + 1).minFac
          have hpr : d.Prime := Nat.minFac_prime (by omega)
          have hdvd : d ∣ 2 * i + 1 := Nat.minFac_dvd _
          have hdtwo : d ≠ 2 := by
            intro he
            rw [he, Nat.dvd_iff_mod_eq_zero] at hdvd
            omega
          have hdo : d % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two hdtwo)
          have hsq : d * d ≤ 2 * i + 1 :=
            (Nat.le_div_iff_mul_le hpr.pos).mp (Nat.minFac_le_div (by omega) hc)
          have hmem : d ∈ oddTrial B := oddTrial_mem.mpr ⟨Nat.le_sqrt.mpr (hsq.trans hpB), hpr, hdo⟩
          have hind := (oddCompositeIndices_mem hpr.pos hdo hpo hpB).mpr ⟨hsq, hdvd⟩
          rw [show (2 * i + 1) / 2 = i by omega] at hind
          rw [oddSieveMark_get _ _ _ (by simpa only [makeFlags_size] using hi),
            ite_eq_left ⟨d, hmem, hind⟩] at hf
          exact (by decide : ¬(0 : UInt8) = 1) hf
      · rintro ⟨hpB, hp⟩
        by_cases htwo : p = 2
        · exact Or.inl htwo
        · have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two htwo)
          let i := p / 2
          have he : 2 * i + 1 = p := by dsimp [i]; omega
          have hi : i < (B + 1) / 2 := by omega
          refine Or.inr ⟨i, ⟨hi, by have := hp.two_le; omega, ?_⟩, he⟩
          rw [oddSieveMark_get _ _ _ (by simpa only [makeFlags_size] using hi),
            ite_eq_right ?_, makeFlags_get _ _ hi]
          rintro ⟨d, hd, hidx⟩
          obtain ⟨_, hdprime, hdo⟩ := oddTrial_mem.mp hd
          obtain ⟨hsq, hdvd⟩ := (oddCompositeIndices_mem hdprime.pos hdo hpo hpB).mp hidx
          have heq := (Nat.prime_dvd_prime_iff_eq hdprime hp).mp hdvd
          subst d
          have hmul := Nat.mul_le_mul_right p hp.two_le
          have := hp.two_le
          omega

/-! The following residue sieve is adapted from Ethan Yang, erdos-1095-lean,
    Erdos1095/Sieve. Copyright 2026 Ethan Yang under Apache-2.0.
    Imports are consolidated for the platform, and the code is ported to Lean 4.33.1. -/

/-!
# Finite Bonferroni inequalities

This module proves the odd lower truncation needed by the finite sieve for
Erdős 1095.  The result is deliberately stated for an arbitrary finite
universe and an arbitrary finite family of predicates.  In particular, no
probability space and no independence assumption are hidden in the theorem.
-/

open scoped BigOperators

namespace Erdos1095.Sieve

open Finset

lemma sum_range_choose_eq_sum_range_of_le {m J : ℕ} (h : m ≤ J) :
    (∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * m.choose j)) =
      ∑ j ∈ range (m + 1), ((-1 : ℤ) ^ j * m.choose j) := by
  rw [← sum_subset (range_mono (Nat.add_le_add_right h 1))]
  intro j hjJ hjm
  rw [mem_range] at hjJ
  rw [mem_range, Nat.not_lt] at hjm
  simp [Nat.choose_eq_zero_of_lt hjm]

/-- The pointwise numerical form of the odd Bonferroni inequality.

For a point lying in exactly `m` events, the left side is its contribution to
the inclusion--exclusion sum truncated after degree `J`. -/
lemma alternating_choose_sum_le_indicator_zero {m J : ℕ} (hJ : Odd J) :
    (∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * m.choose j)) ≤
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    rw [show (∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * Nat.choose 0 j)) = 1 by
      rw [sum_eq_single 0]
      · simp
      · intro j hj hj0
        have : 0 < j := Nat.pos_of_ne_zero hj0
        simp [Nat.choose_eq_zero_of_lt this]
      · simp]
    simp
  rw [ite_eq_right hm]
  by_cases hmJ : m ≤ J
  · rw [sum_range_choose_eq_sum_range_of_le hmJ,
      Int.alternating_sum_range_choose_of_ne hm]
  · have hJm : J < m := Nat.lt_of_not_ge hmJ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Int.alternating_sum_range_choose_eq_choose]
    rw [Odd.neg_one_pow hJ]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)

/-- The pointwise numerical form of the even Bonferroni inequality. -/
lemma indicator_zero_le_alternating_choose_sum {m J : ℕ} (hJ : Even J) :
    (if m = 0 then 1 else 0) ≤
      ∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * m.choose j) := by
  by_cases hm : m = 0
  · subst m
    rw [show (∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * Nat.choose 0 j)) = 1 by
      rw [sum_eq_single 0]
      · simp
      · intro j hj hj0
        have : 0 < j := Nat.pos_of_ne_zero hj0
        simp [Nat.choose_eq_zero_of_lt this]
      · simp]
    simp
  rw [ite_eq_right hm]
  by_cases hmJ : m ≤ J
  · rw [sum_range_choose_eq_sum_range_of_le hmJ,
      Int.alternating_sum_range_choose_of_ne hm]
  · have hJm : J < m := Nat.lt_of_not_ge hmJ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Int.alternating_sum_range_choose_eq_choose]
    rw [Even.neg_one_pow hJ]
    exact Int.natCast_nonneg _

/-- The indices of events which contain `x`. -/
def hitIndices {iota alpha : Type*} [DecidableEq iota]
    (indices : Finset iota) (event : iota → alpha → Prop)
    [DecidableRel event] (x : alpha) : Finset iota :=
  indices.filter fun i ↦ event i x

@[simp] lemma mem_hitIndices {iota alpha : Type*} [DecidableEq iota]
    (indices : Finset iota) (event : iota → alpha → Prop)
    [DecidableRel event]
    {i : iota} {x : alpha} :
    i ∈ hitIndices indices event x ↔ i ∈ indices ∧ event i x := by
  simp [hitIndices]

/-- Number of points of `universe` lying in every event indexed by `S`.
For `S = ∅`, this is the cardinality of the whole universe. -/
def intersectionCount {iota alpha : Type*} [DecidableEq alpha]
    (U : Finset alpha) (event : iota → alpha → Prop)
    [DecidableRel event] (S : Finset iota) : ℕ :=
  #(U.filter fun x ↦ ∀ i ∈ S, event i x)

/-- Number of points of `universe` avoiding every indexed event. -/
def avoidanceCount {iota alpha : Type*} [DecidableEq alpha]
    (U : Finset alpha) (indices : Finset iota)
    (event : iota → alpha → Prop)
    [DecidableRel event] : ℕ :=
  #(U.filter fun x ↦ ∀ i ∈ indices, ¬ event i x)

lemma truncated_subsets_at_point {iota alpha : Type*} [DecidableEq iota]
    (indices : Finset iota) (event : iota → alpha → Prop)
    [DecidableRel event]
    (x : alpha) (J : ℕ) :
    (∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0) =
      ∑ j ∈ range (J + 1), (-1 : ℤ) ^ j * (hitIndices indices event x).card.choose j := by
  classical
  let h := hitIndices indices event x
  calc
    (∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0) =
        ∑ S ∈ (indices.powerset.filter fun S ↦ #S ≤ J).filter
          (fun S ↦ ∀ i ∈ S, event i x), (-1 : ℤ) ^ #S := by
            simp only [sum_filter]
    _ = ∑ S ∈ h.powerset.filter fun S ↦ #S ≤ J, (-1 : ℤ) ^ #S := by
      congr 1
      ext S
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨hSind, hcard⟩, hall⟩
        refine ⟨?hSh, hcard⟩
        intro i hi
        exact (mem_hitIndices indices event).2 ⟨hSind hi, hall i hi⟩
      · rintro ⟨hSh, hcard⟩
        have hSind : S ⊆ indices := fun i hi ↦ ((mem_hitIndices indices event).1 (hSh hi)).1
        have hall : ∀ i ∈ S, event i x :=
          fun i hi ↦ ((mem_hitIndices indices event).1 (hSh hi)).2
        exact ⟨⟨hSind, hcard⟩, hall⟩
    _ = ∑ j ∈ range (J + 1), (-1 : ℤ) ^ j * h.card.choose j := by
      calc
        (∑ S ∈ h.powerset.filter fun S ↦ #S ≤ J, (-1 : ℤ) ^ #S) =
            ∑ j ∈ range (J + 1),
              ∑ S ∈ h.powersetCard j, (-1 : ℤ) ^ #S := by
                rw [← sum_biUnion]
                · apply sum_congr
                  · ext S
                    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range,
                      Nat.lt_succ_iff, mem_powersetCard]
                    constructor
                    · rintro ⟨hSh, hcard⟩
                      exact ⟨#S, hcard, hSh, rfl⟩
                    · rintro ⟨j, hj, hSh, hcard⟩
                      exact ⟨hSh, hcard ▸ hj⟩
                  · intro S hS
                    rfl
                · intro j hj j' hj' hjne
                  apply disjoint_left.2
                  intro S hS hS'
                  have hc := (mem_powersetCard.1 hS).2
                  have hc' := (mem_powersetCard.1 hS').2
                  omega
        _ = _ := by
          apply sum_congr rfl
          intro j hj
          calc
            (∑ S ∈ h.powersetCard j, (-1 : ℤ) ^ #S) =
                ∑ _S ∈ h.powersetCard j, (-1 : ℤ) ^ j := by
                  apply sum_congr rfl
                  intro S hS
                  rw [(mem_powersetCard.1 hS).2]
            _ = (-1 : ℤ) ^ j * h.card.choose j := by
              rw [sum_const, nsmul_eq_mul, card_powersetCard]
              ring

/-- Odd Bonferroni lower bound for a finite family of predicates.

This is the exact combinatorial statement used by the sieve: the casted
avoidance count dominates the alternating sum of intersection counts through
an odd degree. -/
theorem odd_bonferroni_lower {iota alpha : Type*} [DecidableEq iota]
    [DecidableEq alpha] (U : Finset alpha) (indices : Finset iota)
    (event : iota → alpha → Prop)
    [DecidableRel event]
    {J : ℕ} (hJ : Odd J) :
    (∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℤ) ^ #S * intersectionCount U event S) ≤
      avoidanceCount U indices event := by
  classical
  calc
    (∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℤ) ^ #S * (intersectionCount U event S : ℤ)) =
        ∑ x ∈ U, ∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
          if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0 := by
            calc
              _ = ∑ S ∈ indices.powerset.filter (fun S ↦ #S ≤ J), ∑ x ∈ U,
                  if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0 := by
                    apply sum_congr rfl
                    intro S hS
                    simp only [intersectionCount, card_eq_sum_ones, Nat.cast_sum, mul_sum,
                      sum_filter]
                    apply sum_congr rfl
                    intro x hx
                    split_ifs <;> simp
              _ = _ := by
                rw [sum_comm]
    _ ≤ ∑ x ∈ U, if ∀ i ∈ indices, ¬ event i x then (1 : ℤ) else 0 := by
      apply sum_le_sum
      intro x hxU
      rw [truncated_subsets_at_point indices event x J]
      refine (alternating_choose_sum_le_indicator_zero
        (m := (hitIndices indices event x).card) hJ).trans_eq ?_
      by_cases hh : (hitIndices indices event x).card = 0
      · rw [ite_eq_left hh]
        have hnone : ∀ i ∈ indices, ¬ event i x := by
          intro i hi hei
          have hi' : i ∈ hitIndices indices event x :=
            (mem_hitIndices indices event).2 ⟨hi, hei⟩
          rw [card_eq_zero.mp hh] at hi'
          simp at hi'
        rw [ite_eq_left hnone]
      · rw [ite_eq_right hh]
        have hsome : ¬ (∀ i ∈ indices, ¬ event i x) := by
          intro hnone
          apply hh
          exact Nat.eq_zero_of_not_pos fun hpos ↦ by
            obtain ⟨i, hi⟩ := card_pos.mp hpos
            exact (hnone i ((mem_hitIndices indices event).1 hi).1)
              ((mem_hitIndices indices event).1 hi).2
        rw [ite_eq_right hsome]
    _ = (avoidanceCount U indices event : ℤ) := by
      simp only [avoidanceCount, card_eq_sum_ones, Nat.cast_sum, sum_filter]
      apply sum_congr rfl
      intro x hx
      split_ifs <;> simp

/-- Even Bonferroni upper bound for a finite family of predicates. -/
theorem even_bonferroni_upper {iota alpha : Type*} [DecidableEq iota]
    [DecidableEq alpha] (U : Finset alpha) (indices : Finset iota)
    (event : iota → alpha → Prop)
    [DecidableRel event]
    {J : ℕ} (hJ : Even J) :
    avoidanceCount U indices event ≤
      ∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℤ) ^ #S * intersectionCount U event S := by
  classical
  calc
    (avoidanceCount U indices event : ℤ) =
        ∑ x ∈ U, if ∀ i ∈ indices, ¬ event i x then (1 : ℤ) else 0 := by
      simp only [avoidanceCount, card_eq_sum_ones, Nat.cast_sum, sum_filter]
      apply sum_congr rfl
      intro x hx
      split_ifs <;> simp
    _ ≤ ∑ x ∈ U, ∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
          if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0 := by
      apply sum_le_sum
      intro x hxU
      rw [truncated_subsets_at_point indices event x J]
      calc
        (if ∀ i ∈ indices, ¬ event i x then (1 : ℤ) else 0) =
            if (hitIndices indices event x).card = 0 then 1 else 0 := by
          by_cases hh : (hitIndices indices event x).card = 0
          · rw [ite_eq_left hh]
            have hnone : ∀ i ∈ indices, ¬ event i x := by
              intro i hi hei
              have hi' : i ∈ hitIndices indices event x :=
                (mem_hitIndices indices event).2 ⟨hi, hei⟩
              rw [card_eq_zero.mp hh] at hi'
              simp at hi'
            rw [ite_eq_left hnone]
          · rw [ite_eq_right hh]
            have hsome : ¬ (∀ i ∈ indices, ¬ event i x) := by
              intro hnone
              apply hh
              exact Nat.eq_zero_of_not_pos fun hpos ↦ by
                obtain ⟨i, hi⟩ := card_pos.mp hpos
                exact (hnone i ((mem_hitIndices indices event).1 hi).1)
                  ((mem_hitIndices indices event).1 hi).2
            rw [ite_eq_right hsome]
        _ ≤ _ := indicator_zero_le_alternating_choose_sum
          (m := (hitIndices indices event x).card) hJ
    _ = ∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℤ) ^ #S * (intersectionCount U event S : ℤ) := by
      calc
        _ = ∑ S ∈ indices.powerset.filter (fun S ↦ #S ≤ J), ∑ x ∈ U,
            if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0 := by
              rw [sum_comm]
        _ = _ := by
          apply sum_congr rfl
          intro S hS
          simp only [intersectionCount, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
          apply sum_congr rfl
          intro x hx
          split_ifs <;> simp

end Erdos1095.Sieve


/-!
# Pairwise-coprime residue systems

This module packages the exact finite Chinese-remainder calculation used by
the sieve.  Forbidden residues are stored as `Fin (q i)`, so canonicality is
part of their type.  This representation is convenient for the later
prime-indexed systems (whose moduli are `p` or `p ^ 2`) and prevents hidden
assumptions about representatives.

The central contract is `card_combinedResidues`: for a finite set `S` of
pairwise-coprime positive moduli, the simultaneous forbidden conditions give
exactly the product of the individual forbidden-set cardinalities modulo the
product modulus.
-/

open scoped BigOperators Function

namespace Erdos1095.Sieve

open Finset

/-- A finite-sieve residue system.  Pairwise coprimality is global; all
theorems may then restrict it to an arbitrary finite set of indices. -/
structure ResidueSystem (iota : Type*) where
  modulus : iota → ℕ
  modulus_pos : ∀ i, 0 < modulus i
  forbidden : (i : iota) → Finset (Fin (modulus i))
  pairwise_coprime : Pairwise (Nat.Coprime on modulus)

namespace ResidueSystem

variable {iota : Type*} [DecidableEq iota] (sys : ResidueSystem iota)

/-- Product modulus attached to a finite set of sieve conditions. -/
def combinedModulus (S : Finset iota) : ℕ := ∏ i ∈ S, sys.modulus i

/-- Product of the forbidden-set cardinalities on `S`. -/
def forbiddenProduct (S : Finset iota) : ℕ := ∏ i ∈ S, #(sys.forbidden i)

/-- All choices of one forbidden residue at every index in `S`. -/
def forbiddenAssignments (S : Finset iota) :
    Finset (∀ i, i ∈ S → Fin (sys.modulus i)) :=
  S.pi sys.forbidden

omit [DecidableEq iota] in
lemma moduli_ne_zero (S : Finset iota) :
    ∀ i ∈ S, sys.modulus i ≠ 0 :=
  fun i _ ↦ (sys.modulus_pos i).ne'

omit [DecidableEq iota] in
lemma moduli_pairwise (S : Finset iota) :
    Set.Pairwise (S : Set iota) (Nat.Coprime on sys.modulus) := by
  intro i hi j hj hij
  exact sys.pairwise_coprime hij

/-- The canonical simultaneous representative supplied by the Chinese
remainder theorem.  The assignment is only defined on `S`; it is extended by
zero outside `S` solely to match Mathlib's CRT interface. -/
noncomputable def crtValue (S : Finset iota)
    (a : ∀ i, i ∈ S → Fin (sys.modulus i)) : ℕ := by
  classical
  let values : iota → ℕ := fun i ↦ if hi : i ∈ S then (a i hi : ℕ) else 0
  exact (Nat.chineseRemainderOfFinset values sys.modulus S
    (sys.moduli_ne_zero S) (sys.moduli_pairwise S) : ℕ)

lemma crtValue_modEq (S : Finset iota)
    (a : ∀ i, i ∈ S → Fin (sys.modulus i)) {i : iota} (hi : i ∈ S) :
    sys.crtValue S a ≡ (a i hi : ℕ) [MOD sys.modulus i] := by
  classical
  unfold crtValue
  simpa [hi] using
    (Nat.chineseRemainderOfFinset
      (fun i ↦ if hi : i ∈ S then (a i hi : ℕ) else 0)
      sys.modulus S (sys.moduli_ne_zero S) (sys.moduli_pairwise S)).property i hi

lemma crtValue_lt (S : Finset iota)
    (a : ∀ i, i ∈ S → Fin (sys.modulus i)) :
    sys.crtValue S a < sys.combinedModulus S := by
  classical
  unfold crtValue combinedModulus
  exact Nat.chineseRemainderOfFinset_lt_prod
    (fun i ↦ if hi : i ∈ S then (a i hi : ℕ) else 0)
    sys.modulus (sys.moduli_ne_zero S) (sys.moduli_pairwise S)

omit [DecidableEq iota] in
lemma combinedModulus_pos (S : Finset iota) : 0 < sys.combinedModulus S := by
  classical
  simp only [combinedModulus]
  exact Finset.prod_pos fun i _ ↦ sys.modulus_pos i

/-- Componentwise congruence implies congruence modulo the product. -/
lemma modEq_combined (S : Finset iota) {a b : ℕ}
    (h : ∀ i ∈ S, a ≡ b [MOD sys.modulus i]) :
    a ≡ b [MOD sys.combinedModulus S] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [combinedModulus, Nat.modEq_one]
  | @insert i S hi ih =>
      rw [combinedModulus, prod_insert hi]
      apply (Nat.modEq_and_modEq_iff_modEq_mul ?_).mp
      · exact ⟨h i (mem_insert_self i S), ih fun j hj ↦ h j (mem_insert_of_mem hj)⟩
      · rw [Nat.coprime_prod_right_iff]
        intro j hj
        exact sys.pairwise_coprime (ne_of_mem_of_not_mem hj hi).symm

lemma crtValue_injective (S : Finset iota) :
    Function.Injective (sys.crtValue S) := by
  classical
  intro a b hab
  funext i hi
  apply Fin.ext
  have ha := (sys.crtValue_modEq S a hi).symm
  have hb := sys.crtValue_modEq S b hi
  rw [hab] at ha
  exact (ha.trans hb).eq_of_lt_of_lt (a i hi).isLt (b i hi).isLt

/-- The simultaneous forbidden residue classes, represented canonically
modulo `combinedModulus S`. -/
noncomputable def combinedResidues (S : Finset iota) : Finset ℕ :=
  (sys.forbiddenAssignments S).image (sys.crtValue S)

lemma card_forbiddenAssignments (S : Finset iota) :
    #(sys.forbiddenAssignments S) = sys.forbiddenProduct S := by
  classical
  simp [forbiddenAssignments, forbiddenProduct]

/-- Exact CRT cardinality: simultaneous forbidden choices neither collide nor
disappear modulo the product modulus. -/
lemma card_combinedResidues (S : Finset iota) :
    #(sys.combinedResidues S) = sys.forbiddenProduct S := by
  classical
  rw [combinedResidues, card_image_of_injective _ (sys.crtValue_injective S),
    sys.card_forbiddenAssignments S]

lemma combinedResidues_lt {S : Finset iota} {r : ℕ}
    (hr : r ∈ sys.combinedResidues S) : r < sys.combinedModulus S := by
  classical
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
  exact sys.crtValue_lt S a

/-- `t` hits every forbidden condition indexed by `S`. -/
def Hits (S : Finset iota) (t : ℕ) : Prop :=
  ∀ i ∈ S, (⟨t % sys.modulus i, Nat.mod_lt _ (sys.modulus_pos i)⟩ :
    Fin (sys.modulus i)) ∈ sys.forbidden i

noncomputable instance instDecidableHits (S : Finset iota) (t : ℕ) : Decidable (sys.Hits S t) :=
  Classical.propDecidable _

lemma crtValue_mem_combinedResidues {S : Finset iota}
    {a : ∀ i, i ∈ S → Fin (sys.modulus i)}
    (ha : a ∈ sys.forbiddenAssignments S) :
    sys.crtValue S a ∈ sys.combinedResidues S := by
  classical
  exact mem_image.mpr ⟨a, ha, rfl⟩

lemma hits_crtValue {S : Finset iota}
    {a : ∀ i, i ∈ S → Fin (sys.modulus i)}
    (ha : a ∈ sys.forbiddenAssignments S) :
    sys.Hits S (sys.crtValue S a) := by
  classical
  intro i hi
  have hmod : sys.crtValue S a % sys.modulus i = (a i hi : ℕ) := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (a i hi).isLt] using
      sys.crtValue_modEq S a hi
  change a ∈ S.pi sys.forbidden at ha
  rw [Finset.mem_pi] at ha
  simpa only [Fin.mk.injEq, hmod] using ha i hi

/-- Below the product modulus, membership in `combinedResidues` is equivalent
to satisfying all the component forbidden conditions. -/
lemma mem_combinedResidues_iff {S : Finset iota} {r : ℕ}
    (hr : r < sys.combinedModulus S) :
    r ∈ sys.combinedResidues S ↔ sys.Hits S r := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact sys.hits_crtValue ha
  · intro hhit
    let a : ∀ i, i ∈ S → Fin (sys.modulus i) :=
      fun i _ ↦ ⟨r % sys.modulus i, Nat.mod_lt _ (sys.modulus_pos i)⟩
    have ha : a ∈ sys.forbiddenAssignments S := by
      rw [forbiddenAssignments, mem_pi]
      intro i hi
      exact hhit i hi
    have hmod : r ≡ sys.crtValue S a [MOD sys.combinedModulus S] := by
      apply sys.modEq_combined S
      intro i hi
      exact (Nat.mod_modEq r (sys.modulus i)).symm.trans
        (sys.crtValue_modEq S a hi).symm
    have heq : r = sys.crtValue S a :=
      hmod.eq_of_lt_of_lt hr (sys.crtValue_lt S a)
    rw [heq]
    exact sys.crtValue_mem_combinedResidues ha

/-- Simultaneous hits depend only on the residue modulo the combined modulus. -/
lemma hits_iff_mod_mem_combinedResidues (S : Finset iota) (t : ℕ) :
    sys.Hits S t ↔ t % sys.combinedModulus S ∈ sys.combinedResidues S := by
  classical
  have hQ := sys.combinedModulus_pos S
  rw [sys.mem_combinedResidues_iff (Nat.mod_lt _ hQ)]
  constructor
  · intro h i hi
    have hdiv : sys.modulus i ∣ sys.combinedModulus S := by
      exact Finset.dvd_prod_of_mem sys.modulus hi
    have hm : t % sys.combinedModulus S ≡ t [MOD sys.modulus i] :=
      (Nat.mod_modEq t (sys.combinedModulus S)).of_dvd hdiv
    have hm' : (t % sys.combinedModulus S) % sys.modulus i = t % sys.modulus i := hm
    convert h i hi using 1
    apply Fin.ext
    exact hm'
  · intro h i hi
    have hdiv : sys.modulus i ∣ sys.combinedModulus S := by
      exact Finset.dvd_prod_of_mem sys.modulus hi
    have hm : t % sys.combinedModulus S ≡ t [MOD sys.modulus i] :=
      (Nat.mod_modEq t (sys.combinedModulus S)).of_dvd hdiv
    have hm' : (t % sys.combinedModulus S) % sys.modulus i = t % sys.modulus i := hm
    convert h i hi using 1
    apply Fin.ext
    exact hm'.symm

end ResidueSystem

section IntervalCounts

open Finset

/-- The number of representatives in `1, ..., T` belonging to one residue
class modulo `q`. -/
def intervalResidueCount (q r T : ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 T | t ≡ r [MOD q]}

/-- Every single residue class in an interval of length `T` has discrepancy
at most one from `T / q`.  The representative `r` need not be canonical. -/
lemma intervalResidueCount_discrepancy (q r T : ℕ) (hq : 0 < q) :
    |(intervalResidueCount q r T : ℝ) - (T : ℝ) / q| ≤ 1 := by
  let a : ℚ := ((T : ℚ) - r) / q
  let b : ℚ := ((0 : ℚ) - r) / q
  have hba : b ≤ a := by
    dsimp [a, b]
    apply (div_le_div_iff_of_pos_right (by exact_mod_cast hq)).2
    have hT : (0 : ℚ) ≤ T := by positivity
    linarith
  have hfloor : ⌊b⌋ ≤ ⌊a⌋ := Int.floor_mono hba
  have hcard := Nat.Ioc_filter_modEq_card 0 T hq r
  have hIcc : Finset.Icc 1 T = Finset.Ioc 0 T := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  have hcard' : (intervalResidueCount q r T : ℤ) = ⌊a⌋ - ⌊b⌋ := by
    rw [intervalResidueCount, hIcc]
    change (↑(#({x ∈ Finset.Ioc 0 T | x ≡ r [MOD q]})) : ℤ) =
      max (⌊a⌋ - ⌊b⌋) 0 at hcard
    simpa only [max_eq_left (sub_nonneg.mpr hfloor)] using hcard
  have hlen : a - b = (T : ℚ) / q := by
    dsimp [a, b]
    field_simp
    ring
  have hloQ : (-1 : ℚ) ≤ ((intervalResidueCount q r T : ℤ) : ℚ) - (T : ℚ) / q := by
    rw [hcard', Int.cast_sub, ← hlen]
    have ha : a - 1 < (⌊a⌋ : ℚ) := Int.sub_one_lt_floor a
    have hb : (⌊b⌋ : ℚ) ≤ b := Int.floor_le b
    linarith
  have hhiQ : (((intervalResidueCount q r T : ℤ) : ℚ) - (T : ℚ) / q) ≤ 1 := by
    rw [hcard', Int.cast_sub, ← hlen]
    have ha : (⌊a⌋ : ℚ) ≤ a := Int.floor_le a
    have hb : b - 1 < (⌊b⌋ : ℚ) := Int.sub_one_lt_floor b
    linarith
  rw [abs_le]
  constructor
  · have hloR : ((-1 : ℚ) : ℝ) ≤
        (((((intervalResidueCount q r T : ℤ) : ℚ) - (T : ℚ) / q) : ℚ) : ℝ) :=
      Rat.cast_le.2 hloQ
    norm_num at hloR
    simpa using hloR
  · have hhiR :
        (((((intervalResidueCount q r T : ℤ) : ℚ) - (T : ℚ) / q) : ℚ) : ℝ) ≤
          ((1 : ℚ) : ℝ) := Rat.cast_le.2 hhiQ
    norm_num at hhiR
    simpa using hhiR

/-- Number of members of `1, ..., T` whose canonical residue lies in `R`. -/
def intervalResidueSetCount (q T : ℕ) (R : Finset ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 T | t % q ∈ R}

lemma intervalResidueSet_eq_biUnion (q T : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < q) :
    {t ∈ Finset.Icc 1 T | t % q ∈ R} =
      R.biUnion fun r ↦ {t ∈ Finset.Icc 1 T | t ≡ r [MOD q]} := by
  classical
  ext t
  simp only [mem_filter, mem_Icc, mem_biUnion]
  constructor
  · rintro ⟨ht, hmem⟩
    exact ⟨t % q, hmem, ht, (Nat.mod_modEq t q).symm⟩
  · rintro ⟨r, hr, ht, hmod⟩
    refine ⟨ht, ?_⟩
    have heq : t % q = r := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hR r hr)] using hmod
    rwa [heq]

lemma intervalResidueClasses_pairwise (q T : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < q) :
    (R : Set ℕ).PairwiseDisjoint
      (fun r ↦ {t ∈ Finset.Icc 1 T | t ≡ r [MOD q]}) := by
  classical
  intro r hr s hs hrs
  change Disjoint {t ∈ Finset.Icc 1 T | t ≡ r [MOD q]}
    {t ∈ Finset.Icc 1 T | t ≡ s [MOD q]}
  rw [disjoint_left]
  intro t htr hts
  simp only [mem_filter] at htr hts
  have hrsMod : r ≡ s [MOD q] := htr.2.symm.trans hts.2
  exact hrs (hrsMod.eq_of_lt_of_lt (hR r hr) (hR s hs))

/-- A union of `b` canonical residue classes has discrepancy at most `b`
over the interval `1, ..., T`. -/
lemma intervalResidueSetCount_discrepancy (q T : ℕ) (R : Finset ℕ)
    (hq : 0 < q) (hR : ∀ r ∈ R, r < q) :
    |(intervalResidueSetCount q T R : ℝ) - (T : ℝ) * #R / q| ≤ #R := by
  classical
  have hcount : intervalResidueSetCount q T R =
      ∑ r ∈ R, intervalResidueCount q r T := by
    rw [intervalResidueSetCount, intervalResidueSet_eq_biUnion q T R hR,
      card_biUnion (intervalResidueClasses_pairwise q T R hR)]
    rfl
  rw [hcount, Nat.cast_sum]
  calc
    |(∑ r ∈ R, (intervalResidueCount q r T : ℝ)) - (T : ℝ) * #R / q| =
        |∑ r ∈ R, ((intervalResidueCount q r T : ℝ) - (T : ℝ) / q)| := by
          congr 1
          rw [sum_sub_distrib]
          simp only [sum_const, nsmul_eq_mul]
          ring
    _ ≤ ∑ r ∈ R, |(intervalResidueCount q r T : ℝ) - (T : ℝ) / q| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := by
      exact sum_le_sum fun r _ ↦ intervalResidueCount_discrepancy q r T hq
    _ = (#R : ℝ) := by simp

end IntervalCounts

namespace ResidueSystem

variable {iota : Type*} [DecidableEq iota] (sys : ResidueSystem iota)

/-- Number of `t` in `1, ..., T` hitting every condition indexed by `S`. -/
noncomputable def simultaneousCount (S : Finset iota) (T : ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 T | sys.Hits S t}

lemma simultaneousCount_eq_residueCount (S : Finset iota) (T : ℕ) :
    sys.simultaneousCount S T =
      intervalResidueSetCount (sys.combinedModulus S) T (sys.combinedResidues S) := by
  classical
  apply congrArg Finset.card
  ext t
  simp only [mem_filter, mem_Icc]
  exact and_congr_right fun _ ↦ sys.hits_iff_mod_mem_combinedResidues S t

/-- Exact CRT plus interval counting: the simultaneous-hit count differs from
`T * (number of combined residues) / (product modulus)` by at most the number
of combined residues. -/
lemma simultaneousCount_discrepancy (S : Finset iota) (T : ℕ) :
    |(sys.simultaneousCount S T : ℝ) -
        (T : ℝ) * sys.forbiddenProduct S / sys.combinedModulus S| ≤
      sys.forbiddenProduct S := by
  classical
  rw [sys.simultaneousCount_eq_residueCount S T, ← sys.card_combinedResidues S]
  exact intervalResidueSetCount_discrepancy (sys.combinedModulus S) T
    (sys.combinedResidues S) (sys.combinedModulus_pos S)
    (fun r hr ↦ sys.combinedResidues_lt hr)

end ResidueSystem

end Erdos1095.Sieve


/-!
# The unconditional finite sieve

This module assembles the combinatorial Bonferroni inequality and the exact
CRT count into the finite sieve used in the proof of Erdős 1095.  Its public
quantities mirror the manuscript:

* `density sys i = b_i / q_i`;
* `totalDensity sys I = λ`;
* `avoidanceProduct sys I = ∏ (1 - δ_i)`;
* `elementaryDensity sys I j = e_j(δ)`;
* `sieveError sys I J = E_J`.

All theorems are finite and unconditional.  In particular, the module assumes
neither a sieve theorem nor a probabilistic independence result.
-/

open scoped BigOperators

namespace Erdos1095.Sieve

open Finset

namespace ResidueSystem

variable {iota : Type*} [DecidableEq iota] (sys : ResidueSystem iota)

/-- Forbidden density `b_i / q_i`. -/
noncomputable def density (i : iota) : ℝ :=
  #(sys.forbidden i) / sys.modulus i

/-- Total forbidden density on the active index set. -/
noncomputable def totalDensity (I : Finset iota) : ℝ :=
  ∑ i ∈ I, sys.density i

/-- Product of the complementary densities. -/
noncomputable def avoidanceProduct (I : Finset iota) : ℝ :=
  ∏ i ∈ I, (1 - sys.density i)

/-- The `j`th elementary symmetric function of the active densities. -/
noncomputable def elementaryDensity (I : Finset iota) (j : ℕ) : ℝ :=
  ∑ S ∈ I.powersetCard j, ∏ i ∈ S, sys.density i

/-- Odd/even inclusion--exclusion truncation through degree `J`. -/
noncomputable def densityTruncation (I : Finset iota) (J : ℕ) : ℝ :=
  ∑ S ∈ I.powerset.filter fun S ↦ #S ≤ J,
    (-1 : ℝ) ^ #S * ∏ i ∈ S, sys.density i

/-- Sum of the CRT discrepancy weights through degree `J`. -/
def sieveError (I : Finset iota) (J : ℕ) : ℕ :=
  ∑ S ∈ I.powerset.filter fun S ↦ #S ≤ J, sys.forbiddenProduct S

/-- Number of multipliers `1 ≤ t ≤ T` which avoid every active forbidden
set. -/
noncomputable def survivorCount (I : Finset iota) (T : ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 T | ∀ i ∈ I, ¬ sys.Hits {i} t}

omit [DecidableEq iota] in
lemma density_nonneg (i : iota) : 0 ≤ sys.density i := by
  unfold density
  positivity

omit [DecidableEq iota] in
lemma card_forbidden_le_modulus (i : iota) : #(sys.forbidden i) ≤ sys.modulus i := by
  calc
    #(sys.forbidden i) ≤ #(Finset.univ : Finset (Fin (sys.modulus i))) :=
      Finset.card_le_card (subset_univ _)
    _ = sys.modulus i := by simp

omit [DecidableEq iota] in
lemma density_le_one (i : iota) : sys.density i ≤ 1 := by
  unfold density
  have hq : (0 : ℝ) < sys.modulus i := by exact_mod_cast sys.modulus_pos i
  rw [div_le_one hq]
  exact_mod_cast sys.card_forbidden_le_modulus i

omit [DecidableEq iota] in
lemma one_sub_density_nonneg (i : iota) : 0 ≤ 1 - sys.density i :=
  sub_nonneg.mpr (sys.density_le_one i)

omit [DecidableEq iota] in
lemma totalDensity_nonneg (I : Finset iota) : 0 ≤ sys.totalDensity I := by
  exact sum_nonneg fun i _ ↦ sys.density_nonneg i

lemma totalDensity_insert {i : iota} {I : Finset iota} (hi : i ∉ I) :
    sys.totalDensity (insert i I) = sys.density i + sys.totalDensity I := by
  simp [totalDensity, hi]

omit [DecidableEq iota] in
lemma densityProduct_eq (S : Finset iota) :
    (∏ i ∈ S, sys.density i) =
      (sys.forbiddenProduct S : ℝ) / sys.combinedModulus S := by
  classical
  simp only [density, forbiddenProduct, combinedModulus, prod_div_distrib]
  push_cast
  rfl

lemma densityTruncation_eq_elementary (I : Finset iota) (J : ℕ) :
    sys.densityTruncation I J =
      ∑ j ∈ Finset.range (J + 1), (-1 : ℝ) ^ j * sys.elementaryDensity I j := by
  classical
  unfold densityTruncation elementaryDensity
  calc
    (∑ S ∈ I.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℝ) ^ #S * ∏ i ∈ S, sys.density i) =
        ∑ j ∈ Finset.range (J + 1),
          ∑ S ∈ I.powersetCard j,
            (-1 : ℝ) ^ #S * ∏ i ∈ S, sys.density i := by
              rw [← sum_biUnion]
              · apply sum_congr
                · ext S
                  simp only [mem_filter, mem_powerset, mem_biUnion, mem_range,
                    Nat.lt_succ_iff, mem_powersetCard]
                  constructor
                  · rintro ⟨hSI, hcard⟩
                    exact ⟨#S, hcard, hSI, rfl⟩
                  · rintro ⟨j, hj, hSI, hcard⟩
                    exact ⟨hSI, hcard ▸ hj⟩
                · intro S hS
                  rfl
              · intro j hj j' hj' hjne
                exact disjoint_left.2 fun S hS hS' ↦ hjne
                  ((mem_powersetCard.1 hS).2.symm.trans (mem_powersetCard.1 hS').2)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      rw [(mem_powersetCard.1 hS).2]

omit [DecidableEq iota] in
@[simp] lemma elementaryDensity_zero (I : Finset iota) :
    sys.elementaryDensity I 0 = 1 := by
  simp [elementaryDensity]

lemma elementaryDensity_succ_insert {i : iota} {I : Finset iota} (hi : i ∉ I) (j : ℕ) :
    sys.elementaryDensity (insert i I) (j + 1) =
      sys.elementaryDensity I (j + 1) +
        sys.density i * sys.elementaryDensity I j := by
  classical
  unfold elementaryDensity
  rw [powersetCard_succ_insert hi j]
  have hdisj : Disjoint (I.powersetCard (j + 1))
      ((I.powersetCard j).image (insert i)) := by
    apply disjoint_left.2
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA'
    exact hi ((mem_powersetCard.mp hA).1 (mem_insert_self i B))
  rw [sum_union hdisj]
  have hinj : Set.InjOn (insert i) (↑(I.powersetCard j) : Set (Finset iota)) := by
    intro A hA B hB hAB
    have hiA : i ∉ A := fun hii ↦ hi ((mem_powersetCard.mp hA).1 hii)
    have hiB : i ∉ B := fun hii ↦ hi ((mem_powersetCard.mp hB).1 hii)
    have := congrArg (fun S : Finset iota ↦ S.erase i) hAB
    simpa [hiA, hiB] using this
  rw [sum_image hinj, mul_sum]
  apply congrArg (sys.elementaryDensity I (j + 1) + ·)
  apply sum_congr rfl
  intro S hS
  have hiS : i ∉ S := fun hii ↦ hi ((mem_powersetCard.mp hS).1 hii)
  rw [prod_insert hiS]

@[simp] lemma densityTruncation_zero (I : Finset iota) :
    sys.densityTruncation I 0 = 1 := by
  rw [sys.densityTruncation_eq_elementary]
  simp

lemma densityTruncation_succ_insert {i : iota} {I : Finset iota} (hi : i ∉ I) (J : ℕ) :
    sys.densityTruncation (insert i I) (J + 1) =
      sys.densityTruncation I (J + 1) - sys.density i * sys.densityTruncation I J := by
  classical
  let left : Finset (Finset iota) := I.powerset.filter fun S ↦ #S ≤ J + 1
  let right : Finset (Finset iota) :=
    (I.powerset.filter fun S ↦ #S ≤ J).image (insert i)
  have himage :
      (I.powerset.image (insert i)).filter (fun S ↦ #S ≤ J + 1) = right := by
    ext A
    simp only [right, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨B, hBI, rfl⟩, hcard⟩
      have hiB : i ∉ B := fun hii ↦ hi ((mem_powerset.mp hBI) hii)
      refine ⟨B, ⟨hBI, ?_⟩, rfl⟩
      simpa [card_insert_of_notMem hiB] using hcard
    · rintro ⟨B, ⟨hBI, hcard⟩, rfl⟩
      have hiB : i ∉ B := fun hii ↦ hi ((mem_powerset.mp hBI) hii)
      exact ⟨⟨B, hBI, rfl⟩, by simpa [card_insert_of_notMem hiB] using hcard⟩
  have hdisj : Disjoint left right := by
    apply disjoint_left.2
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA'
    exact hi ((mem_powerset.mp (mem_filter.mp hA).1) (mem_insert_self i B))
  have hinj : Set.InjOn (insert i)
      (↑(I.powerset.filter fun S ↦ #S ≤ J) : Set (Finset iota)) := by
    intro A hA B hB hAB
    have hiA : i ∉ A := fun hii ↦ hi ((mem_powerset.mp (mem_filter.mp hA).1) hii)
    have hiB : i ∉ B := fun hii ↦ hi ((mem_powerset.mp (mem_filter.mp hB).1) hii)
    have := congrArg (fun S : Finset iota ↦ S.erase i) hAB
    simpa [hiA, hiB] using this
  unfold densityTruncation
  rw [powerset_insert, filter_union, himage, sum_union hdisj, sum_image hinj]
  congr 1
  calc
    (∑ S ∈ I.powerset.filter (fun S ↦ #S ≤ J),
        (-1 : ℝ) ^ #(insert i S) * ∏ a ∈ insert i S, sys.density a) =
        ∑ S ∈ I.powerset.filter (fun S ↦ #S ≤ J),
          -(sys.density i * ((-1 : ℝ) ^ #S * ∏ a ∈ S, sys.density a)) := by
      apply sum_congr rfl
      intro S hS
      have hiS : i ∉ S := fun hii ↦ hi ((mem_powerset.mp (mem_filter.mp hS).1) hii)
      rw [card_insert_of_notMem hiS, prod_insert hiS, pow_succ]
      ring
    _ = -(sys.density i *
        ∑ S ∈ I.powerset.filter (fun S ↦ #S ≤ J),
          (-1 : ℝ) ^ #S * ∏ a ∈ S, sys.density a) := by
      rw [mul_sum, ← sum_neg_distrib]

lemma avoidanceProduct_insert {i : iota} {I : Finset iota} (hi : i ∉ I) :
    sys.avoidanceProduct (insert i I) =
      (1 - sys.density i) * sys.avoidanceProduct I := by
  simp [avoidanceProduct, hi]

omit [DecidableEq iota] in
@[simp] lemma avoidanceProduct_empty : sys.avoidanceProduct ∅ = 1 := by
  simp [avoidanceProduct]

omit [DecidableEq iota] in
@[simp] lemma densityTruncation_empty (J : ℕ) : sys.densityTruncation ∅ J = 1 := by
  unfold densityTruncation
  rw [powerset_empty]
  have hfilter : ({∅} : Finset (Finset iota)).filter (fun S ↦ #S ≤ J) = {∅} := by
    ext S
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Nat.zero_le J⟩⟩
  rw [hfilter]
  simp

omit [DecidableEq iota] in
@[simp] lemma elementaryDensity_empty_succ (J : ℕ) :
    sys.elementaryDensity ∅ (J + 1) = 0 := by
  unfold elementaryDensity
  rw [powersetCard_eq_empty.mpr]
  · simp
  · simp

omit [DecidableEq iota] in
lemma avoidanceProduct_nonneg (I : Finset iota) : 0 ≤ sys.avoidanceProduct I := by
  unfold avoidanceProduct
  exact Finset.prod_nonneg fun i _ ↦ sys.one_sub_density_nonneg i

omit [DecidableEq iota] in
lemma avoidanceProduct_le_one (I : Finset iota) : sys.avoidanceProduct I ≤ 1 := by
  unfold avoidanceProduct
  apply Finset.prod_le_one₀
  · exact fun i _ ↦ sys.one_sub_density_nonneg i
  · intro i hi
    linarith [sys.density_nonneg i]

/-- Signed error between the complementary product and its truncation.  The
sign makes this nonnegative for both parities of `J`. -/
noncomputable def bonferroniRemainder (I : Finset iota) (J : ℕ) : ℝ :=
  (-1 : ℝ) ^ (J + 1) *
    (sys.avoidanceProduct I - sys.densityTruncation I J)

lemma bonferroniRemainder_zero_insert {i : iota} {I : Finset iota} (hi : i ∉ I) :
    sys.bonferroniRemainder (insert i I) 0 =
      sys.bonferroniRemainder I 0 + sys.density i * sys.avoidanceProduct I := by
  rw [bonferroniRemainder, bonferroniRemainder, sys.avoidanceProduct_insert hi]
  simp only [sys.densityTruncation_zero]
  ring

lemma bonferroniRemainder_succ_insert {i : iota} {I : Finset iota} (hi : i ∉ I)
    (J : ℕ) :
    sys.bonferroniRemainder (insert i I) (J + 1) =
      sys.bonferroniRemainder I (J + 1) +
        sys.density i * sys.bonferroniRemainder I J := by
  rw [bonferroniRemainder, bonferroniRemainder, bonferroniRemainder,
    sys.avoidanceProduct_insert hi, sys.densityTruncation_succ_insert hi]
  simp only [pow_succ]
  ring

/-- Algebraic Bonferroni remainder: for every degree, the signed gap between
the product and its truncation lies between zero and the next elementary
symmetric function. -/
lemma bonferroniRemainder_bounds (I : Finset iota) (J : ℕ) :
    0 ≤ sys.bonferroniRemainder I J ∧
      sys.bonferroniRemainder I J ≤ sys.elementaryDensity I (J + 1) := by
  classical
  induction I using Finset.induction_on generalizing J with
  | empty =>
      simp [bonferroniRemainder]
  | @insert i I hi ih =>
      cases J with
      | zero =>
          rw [sys.bonferroniRemainder_zero_insert hi,
            sys.elementaryDensity_succ_insert hi 0]
          have hrem := ih 0
          have hx := sys.density_nonneg i
          have hp0 := sys.avoidanceProduct_nonneg I
          have hp1 := sys.avoidanceProduct_le_one I
          constructor
          · exact add_nonneg hrem.1 (mul_nonneg hx hp0)
          · calc
              sys.bonferroniRemainder I 0 + sys.density i * sys.avoidanceProduct I ≤
                  sys.elementaryDensity I 1 + sys.density i := by
                    exact add_le_add (by simpa using hrem.2)
                      (by simpa using mul_le_mul_of_nonneg_left hp1 hx)
              _ = sys.elementaryDensity I 1 +
                  sys.density i * sys.elementaryDensity I 0 := by simp
      | succ J =>
          rw [sys.bonferroniRemainder_succ_insert hi J,
            sys.elementaryDensity_succ_insert hi (J + 1)]
          have hnext := ih (J + 1)
          have hprev := ih J
          have hx := sys.density_nonneg i
          exact ⟨add_nonneg hnext.1 (mul_nonneg hx hprev.1),
            add_le_add hnext.2 (mul_le_mul_of_nonneg_left hprev.2 hx)⟩

/-- Odd truncations lie below the product, with gap at most `e_(J+1)`. -/
lemma odd_densityTruncation_bounds (I : Finset iota) {J : ℕ} (hJ : Odd J) :
    sys.avoidanceProduct I - sys.elementaryDensity I (J + 1) ≤
        sys.densityTruncation I J ∧
      sys.densityTruncation I J ≤ sys.avoidanceProduct I := by
  have hrem := sys.bonferroniRemainder_bounds I J
  have hsign : (-1 : ℝ) ^ (J + 1) = 1 := by
    rw [Even.neg_one_pow hJ.add_one]
  rw [bonferroniRemainder, hsign, one_mul] at hrem
  constructor <;> linarith

/-- Factorial form of the standard elementary-symmetric bound. -/
lemma factorial_mul_elementaryDensity_le_pow_totalDensity (I : Finset iota) (m : ℕ) :
    (m.factorial : ℝ) * sys.elementaryDensity I m ≤ sys.totalDensity I ^ m := by
  classical
  induction I using Finset.induction_on generalizing m with
  | empty =>
      cases m with
      | zero => simp [totalDensity]
      | succ m => simp [totalDensity]
  | @insert i I hi ih =>
      cases m with
      | zero => simp
      | succ m =>
          rw [sys.elementaryDensity_succ_insert hi m, sys.totalDensity_insert hi]
          have hnext := ih (m + 1)
          have hprev := ih m
          have hx := sys.density_nonneg i
          have hlam := sys.totalDensity_nonneg I
          calc
            ((m + 1).factorial : ℝ) *
                (sys.elementaryDensity I (m + 1) +
                  sys.density i * sys.elementaryDensity I m) =
                ((m + 1).factorial : ℝ) * sys.elementaryDensity I (m + 1) +
                  ((m + 1 : ℕ) : ℝ) * sys.density i *
                    ((m.factorial : ℕ) : ℝ) * sys.elementaryDensity I m := by
                      rw [Nat.factorial_succ]
                      push_cast
                      ring
            _ ≤ sys.totalDensity I ^ (m + 1) +
                ((m + 1 : ℕ) : ℝ) * sys.density i * sys.totalDensity I ^ m := by
              apply add_le_add hnext
              have hcoef : 0 ≤ ((m + 1 : ℕ) : ℝ) * sys.density i :=
                mul_nonneg (by positivity) hx
              calc
                ((m + 1 : ℕ) : ℝ) * sys.density i *
                    ((m.factorial : ℕ) : ℝ) * sys.elementaryDensity I m =
                    (((m + 1 : ℕ) : ℝ) * sys.density i) *
                      ((m.factorial : ℕ) : ℝ) * sys.elementaryDensity I m := by ring
                _ ≤ (((m + 1 : ℕ) : ℝ) * sys.density i) *
                    sys.totalDensity I ^ m := by
                      simpa only [mul_assoc] using
                        mul_le_mul_of_nonneg_left hprev hcoef
                _ = ((m + 1 : ℕ) : ℝ) * sys.density i *
                    sys.totalDensity I ^ m := by ring
            _ ≤ (sys.totalDensity I + sys.density i) ^ (m + 1) := by
              have hbern := pow_add_mul_le_add_pow (a := sys.totalDensity I)
                (b := sys.density i) hlam (by positivity) (m + 1)
              simpa [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using hbern
            _ = (sys.density i + sys.totalDensity I) ^ (m + 1) := by
              rw [add_comm]

/-- `e_m(δ) ≤ λ^m / m!`. -/
lemma elementaryDensity_le_pow_div_factorial (I : Finset iota) (m : ℕ) :
    sys.elementaryDensity I m ≤ sys.totalDensity I ^ m / m.factorial := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < m.factorial)]
  simpa [mul_comm] using sys.factorial_mul_elementaryDensity_le_pow_totalDensity I m

lemma sieveError_eq_sum_degrees (I : Finset iota) (J : ℕ) :
    sys.sieveError I J =
      ∑ j ∈ Finset.range (J + 1),
        ∑ S ∈ I.powersetCard j, sys.forbiddenProduct S := by
  classical
  unfold sieveError
  rw [← sum_biUnion]
  · apply sum_congr
    · ext S
      simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, Nat.lt_succ_iff,
        mem_powersetCard]
      constructor
      · rintro ⟨hSI, hcard⟩
        exact ⟨#S, hcard, hSI, rfl⟩
      · rintro ⟨j, hj, hSI, hcard⟩
        exact ⟨hSI, hcard ▸ hj⟩
    · intro S hS
      rfl
  · intro j hj j' hj' hjne
    exact disjoint_left.2 fun S hS hS' ↦ hjne
      ((mem_powersetCard.1 hS).2.symm.trans (mem_powersetCard.1 hS').2)

omit [DecidableEq iota] in
lemma forbiddenProduct_le_pow {I S : Finset iota} {k : ℕ} (hSI : S ⊆ I)
    (hcard : ∀ i ∈ I, #(sys.forbidden i) ≤ k ^ 2) :
    sys.forbiddenProduct S ≤ k ^ (2 * #S) := by
  classical
  unfold forbiddenProduct
  calc
    (∏ i ∈ S, #(sys.forbidden i)) ≤ ∏ _i ∈ S, k ^ 2 := by
      gcongr with i hi
      exact hcard i (hSI hi)
    _ = (k ^ 2) ^ #S := by simp
    _ = k ^ (2 * #S) := by rw [pow_mul]

omit [DecidableEq iota] in
lemma degreeSieveError_le {I : Finset iota} {k j : ℕ} (hIk : #I ≤ k)
    (hcard : ∀ i ∈ I, #(sys.forbidden i) ≤ k ^ 2) :
    (∑ S ∈ I.powersetCard j, sys.forbiddenProduct S) ≤ k ^ (3 * j) := by
  classical
  calc
    (∑ S ∈ I.powersetCard j, sys.forbiddenProduct S) ≤
        ∑ _S ∈ I.powersetCard j, k ^ (2 * j) := by
      apply sum_le_sum
      intro S hS
      have hm := mem_powersetCard.mp hS
      simpa [hm.2] using sys.forbiddenProduct_le_pow hm.1 hcard
    _ = #(I.powersetCard j) * k ^ (2 * j) := by simp
    _ ≤ k ^ j * k ^ (2 * j) := by
      gcongr
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hIk j)
    _ = k ^ (3 * j) := by rw [← pow_add]; congr 1; omega

/-- Coarse specialization `E_J ≤ (J+1) k^(3J)` from the manuscript. -/
lemma sieveError_le_coarse {I : Finset iota} {k J : ℕ} (hk : 2 ≤ k)
    (hIk : #I ≤ k) (hcard : ∀ i ∈ I, #(sys.forbidden i) ≤ k ^ 2) :
    sys.sieveError I J ≤ (J + 1) * k ^ (3 * J) := by
  rw [sys.sieveError_eq_sum_degrees]
  calc
    (∑ j ∈ range (J + 1), ∑ S ∈ I.powersetCard j, sys.forbiddenProduct S) ≤
        ∑ _j ∈ range (J + 1), k ^ (3 * J) := by
      apply sum_le_sum
      intro j hj
      have hjJ : j ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hj)
      exact (sys.degreeSieveError_le hIk hcard).trans
        (pow_le_pow_right' (Nat.one_le_iff_ne_zero.mpr (by omega)) (Nat.mul_le_mul_left 3 hjJ))
    _ = (J + 1) * k ^ (3 * J) := by simp

omit [DecidableEq iota] in
lemma hits_singleton_iff (i : iota) (t : ℕ) :
    sys.Hits {i} t ↔
      (⟨t % sys.modulus i, Nat.mod_lt _ (sys.modulus_pos i)⟩ :
        Fin (sys.modulus i)) ∈ sys.forbidden i := by
  simp [Hits]

omit [DecidableEq iota] in
lemma hits_iff_forall_singleton (S : Finset iota) (t : ℕ) :
    sys.Hits S t ↔ ∀ i ∈ S, sys.Hits {i} t := by
  simp only [Hits, mem_singleton, forall_eq]

omit [DecidableEq iota] in
lemma intersectionCount_eq_simultaneous (S : Finset iota) (T : ℕ) :
    intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S =
      sys.simultaneousCount S T := by
  classical
  unfold intersectionCount simultaneousCount
  congr 1
  ext t
  simp only [mem_filter, mem_Icc]
  exact and_congr_right fun _ ↦ (sys.hits_iff_forall_singleton S t).symm

omit [DecidableEq iota] in
lemma avoidanceCount_eq_survivorCount (I : Finset iota) (T : ℕ) :
    avoidanceCount (Finset.Icc 1 T) I (fun i t ↦ sys.Hits {i} t) =
      sys.survivorCount I T := by
  rfl

/-- The elementary logarithmic estimate used in the product lower bound. -/
lemma neg_two_mul_le_log_one_sub {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  apply le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
  have hid : 1 - (1 - x)⁻¹ = -x / (1 - x) := by
    field_simp [hpos.ne']
    ring
  rw [hid]
  apply (le_div_iff₀ hpos).2
  nlinarith

omit [DecidableEq iota] in
/-- If every forbidden density is at most one half, the complementary product
is at least `exp (-2 λ)`. -/
lemma exp_neg_two_totalDensity_le_avoidanceProduct (I : Finset iota)
    (hhalf : ∀ i ∈ I, sys.density i ≤ 1 / 2) :
    Real.exp (-2 * sys.totalDensity I) ≤ sys.avoidanceProduct I := by
  classical
  have hfactor : ∀ i ∈ I, 0 < 1 - sys.density i := by
    intro i hi
    have := hhalf i hi
    linarith
  have hlog : -2 * sys.totalDensity I ≤
      ∑ i ∈ I, Real.log (1 - sys.density i) := by
    rw [totalDensity, mul_sum]
    exact sum_le_sum fun i hi ↦
      neg_two_mul_le_log_one_sub (sys.density_nonneg i) (hhalf i hi)
  rw [← Real.log_prod (fun i hi ↦ (hfactor i hi).ne'), ← avoidanceProduct] at hlog
  exact (Real.exp_le_exp.mpr hlog).trans_eq
    (Real.exp_log (Finset.prod_pos hfactor))

/-- Bonferroni plus the exact CRT discrepancies, before estimating the
elementary-symmetric tail. -/
lemma densityTruncation_sub_error_le_survivorCount (I : Finset iota)
    (T J : ℕ) (hJ : Odd J) :
    (T : ℝ) * sys.densityTruncation I J - sys.sieveError I J ≤
      sys.survivorCount I T := by
  classical
  let trunc : Finset (Finset iota) := I.powerset.filter fun S ↦ #S ≤ J
  have hbonfZ := odd_bonferroni_lower (Finset.Icc 1 T) I
    (fun i t ↦ sys.Hits {i} t) hJ
  rw [sys.avoidanceCount_eq_survivorCount I T] at hbonfZ
  have hbonfR :
      (∑ S ∈ trunc, (-1 : ℝ) ^ #S *
        (intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ)) ≤
        (sys.survivorCount I T : ℝ) := by
    dsimp [trunc]
    exact_mod_cast hbonfZ
  calc
    (T : ℝ) * sys.densityTruncation I J - sys.sieveError I J =
        ∑ S ∈ trunc, ((-1 : ℝ) ^ #S * (T : ℝ) *
          (∏ i ∈ S, sys.density i) - sys.forbiddenProduct S) := by
            simp only [densityTruncation, sieveError, trunc, Nat.cast_sum, mul_sum,
              sum_sub_distrib]
            ring_nf
    _ ≤ ∑ S ∈ trunc, (-1 : ℝ) ^ #S *
        (intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) := by
      apply sum_le_sum
      intro S hS
      have hd := sys.simultaneousCount_discrepancy S T
      rw [← sys.intersectionCount_eq_simultaneous S T] at hd
      have hd' :
          |(intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) -
              (T : ℝ) * ∏ i ∈ S, sys.density i| ≤ sys.forbiddenProduct S := by
        calc
          |(intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) -
              (T : ℝ) * ∏ i ∈ S, sys.density i| =
              |(intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) -
                (T : ℝ) * sys.forbiddenProduct S / sys.combinedModulus S| := by
                  rw [sys.densityProduct_eq S, mul_div_assoc]
          _ ≤ sys.forbiddenProduct S := hd
      have habs :
          |(-1 : ℝ) ^ #S *
            ((intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) -
              (T : ℝ) * ∏ i ∈ S, sys.density i)| ≤ sys.forbiddenProduct S := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hd'
      have hlower := (abs_le.mp habs).1
      nlinarith
    _ ≤ (sys.survivorCount I T : ℝ) := hbonfR

/-- Lemma 1 in reusable finite-index form. -/
theorem finiteSieve_lower (I : Finset iota) (T : ℕ) {J : ℕ} (hJ : Odd J) :
    (T : ℝ) * (sys.avoidanceProduct I -
        sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J ≤
      sys.survivorCount I T := by
  have hodd := sys.odd_densityTruncation_bounds I hJ
  have he := sys.elementaryDensity_le_pow_div_factorial I (J + 1)
  have htrunc : sys.avoidanceProduct I -
      sys.totalDensity I ^ (J + 1) / (J + 1).factorial ≤
        sys.densityTruncation I J := by
    linarith
  calc
    (T : ℝ) * (sys.avoidanceProduct I -
        sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J ≤
        (T : ℝ) * sys.densityTruncation I J - sys.sieveError I J := by
          gcongr
    _ ≤ (sys.survivorCount I T : ℝ) :=
      sys.densityTruncation_sub_error_le_survivorCount I T J hJ

/-- Convenient specialization using `P ≥ exp (-2λ)`. -/
theorem finiteSieve_exp_lower (I : Finset iota) (T : ℕ) {J : ℕ} (hJ : Odd J)
    (hhalf : ∀ i ∈ I, sys.density i ≤ 1 / 2) :
    (T : ℝ) * (Real.exp (-2 * sys.totalDensity I) -
        sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J ≤
      sys.survivorCount I T := by
  calc
    (T : ℝ) * (Real.exp (-2 * sys.totalDensity I) -
        sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J ≤
        (T : ℝ) * (sys.avoidanceProduct I -
          sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J := by
            gcongr
            exact sys.exp_neg_two_totalDensity_le_avoidanceProduct I hhalf
    _ ≤ (sys.survivorCount I T : ℝ) := sys.finiteSieve_lower I T hJ

end ResidueSystem

end Erdos1095.Sieve

end LCMWitness
