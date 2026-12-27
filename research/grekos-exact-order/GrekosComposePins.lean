import GrekosComposeReadings
import Mathlib.Data.Finset.Powerset

/-!
# Pins sufficient to preserve a signed refutation

A fixed word window needs the monomial positions for its subsets of
size at most k. A failed test may additionally use the target digits
on one short carry window. Agreement there preserves the refutation
under arbitrary changes of the other target digits.
-/

namespace GrekosCompose
open Finset GrekosVerify

variable {ι : Type*} {k n : ℕ} (D : Model ι k n)

/-- Change only the corrected target digits, keeping the tops and
the entire candidate class fixed. -/
def retarget (v : ℕ → ℤ) : Model ι k n := {D with e := v}

/-- Largest joint word restriction needed in any of the three cases
of GrekosVerify.Refuted. -/
def bitCap (a b : ℕ) := max (2*k-1) (D.H.card + k.factorial * budget D a b)

/-- For fixed k and width this is polynomial in the bit budget. -/
def pinCap (a b : ℕ) :=
  (∑ t ∈ range (k+1), (bitCap D a b).choose t) + (D.width+1)

private def positions (place : Finset ι → ℕ) (S : Finset ι) :=
  ((range (k+1)).biUnion fun t => (S.powersetCard t).image place).filter (· < D.L)

variable {D} {place : Finset ι → ℕ} {v : ℕ → ℤ} {S : Finset ι} {a b : ℕ}

private theorem position_bound (small : S.card ≤ bitCap D a b) :
    (positions D place S).card ≤ ∑ t ∈ range (k+1), (bitCap D a b).choose t := by
  refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
  refine sum_le_sum fun t _ => card_image_le.trans ?_
  rw [card_powersetCard]
  exact Nat.choose_le_choose t small

private theorem measured_back {U : Multiset (S → Bool)} (d : Displays D place)
    (same : ∀ j ∈ positions D place S, v j = D.e j)
    (read : Measured (table (retarget D v) place) k S U) :
    Measured (table D place) k S U := by
  intro T sub size
  refine (read T sub size).trans ?_
  by_cases ne : T.Nonempty
  · have mem : place T ∈ positions D place S :=
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨T.card, mem_range_succ_iff.mpr size,
        mem_image.mpr ⟨T, mem_powersetCard.mpr ⟨sub, rfl⟩, rfl⟩⟩, d.within T ne size⟩
    have eq : counts (retarget D v) (place T) = counts D (place T) := by
      ext t
      unfold counts
      rw [mem_filter, mem_filter]
      dsimp only [retarget, offset]
      rw [same _ mem]
    rw [table, table, eq]
  simp only [table, ite_eq_right ne]

private theorem solution_agrees (bd : Bounds D) (d : Displays D place)
    (target : ∀ j < D.L, |v j| ≤ 2*D.Q)
    (same : ∀ j ∈ positions D place S, v j = D.e j)
    {x : Fin k → ι → Bool} (good : ∀ r, Good D r (x r)) (eq : Equation (retarget D v) x) :
    Measured (table D place) k S (bag (bits S ∘ x)) := by
  have bd' : Bounds (retarget D v) :=
    ⟨bd.few, bd.large, target, bd.live, bd.known, bd.often⟩
  have d' : Displays (retarget D v) place := ⟨d.room, d.within, d.live, d.known⟩
  exact measured_back d same (measured_bits (forced_table bd' d' good eq) S)

variable [DecidableEq ι]

private def used (D : Model ι k n) : (tests D).Index → Finset ℕ
  | .inl _ => ∅
  | .inr s => Ico s.i s.stop

private theorem used_bound (j : (tests D).Index) :
    used D j ⊆ range D.L ∧ (used D j).card ≤ D.width+1 := by
  rcases j with c | s
  · exact ⟨empty_subset _, Nat.zero_le _⟩
  · constructor
    · exact fun _ mem => mem_range.mpr ((mem_Ico.mp mem).2.trans_le s.within)
    · change (Ico s.i s.stop).card ≤ D.width+1
      rw [Nat.card_Ico]
      have := s.short
      omega

private theorem forced_pass (bd : Bounds (retarget D v)) (laws : Probes D a b)
    {x : Fin k → ι → Bool} (good : ∀ r, Good D r (x r)) (eq : Equation (retarget D v) x)
    (j : (tests D).Index) (same : ∀ t ∈ used D j, v t = D.e t) :
    ∀ q, (tests D).pass j q (bits ((tests D).need j q) ∘ x) := by
  rcases j with c | s
  · exact fun _ r => (good r).2 c
  apply (probe_iff s laws good).mp
  have ok := (equation_iff bd good).mp eq s
  exact GrekosGuard.window_mono ok (fun _ _ _ => Set.Subset.rfl)
    (fun t lo hi => same t (mem_Ico.mpr ⟨lo, hi⟩))

omit [DecidableEq ι] in
/-- Absence can be certified by pinning polynomially many target
positions for fixed k. The original refutation excludes every bounded
retargeting that agrees on those positions. -/
theorem pinning (bd : Bounds D) (d : Displays D place) (laws : Probes D a b)
    (absent : ¬ Solution D) :
    ∃ P ⊆ range D.L, P.card ≤ pinCap D a b ∧
      ∀ v : ℕ → ℤ, (∀ j < D.L, |v j| ≤ 2*D.Q) →
        (∀ j ∈ P, v j = D.e j) → ¬ Solution (retarget D v) := by
  classical
  suffices support : ∃ (S : Finset ι) (W : Finset ℕ), S.card ≤ bitCap D a b ∧
      W ⊆ range D.L ∧ W.card ≤ D.width+1 ∧
      ∀ v : ℕ → ℤ, (∀ j < D.L, |v j| ≤ 2*D.Q) →
        (∀ j ∈ positions D place S, v j = D.e j) → (∀ j ∈ W, v j = D.e j) →
          ¬ Solution (retarget D v) by
    obtain ⟨S, W, small, sub, len, keep⟩ := support
    refine ⟨positions D place S ∪ W, union_subset ?_ sub,
      (card_union_le _ _).trans (Nat.add_le_add (position_bound small) len), ?_⟩
    · exact fun _ mem => mem_range.mpr (mem_filter.mp mem).2
    · exact fun v target same => keep v target
        (fun j hj => same j (mem_union_left _ hj)) (fun j hj => same j (mem_union_right _ hj))
  rcases (absent_iff bd d laws).mp absent with
    ⟨S, size, bad⟩ | bad | ⟨j, q, S, inside, size, sub, bad⟩
  · refine ⟨S, ∅, size.trans (le_max_left _ _), empty_subset _, Nat.zero_le _, ?_⟩
    rintro v target same _ ⟨x, good, eq⟩
    exact bad ⟨_, solution_agrees bd d target same good eq⟩
  · have size : D.H.card ≤ bitCap D a b :=
      (Nat.le_add_right _ _).trans (le_max_right _ _)
    refine ⟨D.H, ∅, size, empty_subset _, Nat.zero_le _, ?_⟩
    rintro v target same _ ⟨x, good, eq⟩
    have hdr : bits D.H ∘ x = D.header := funext fun r => (good r).1
    exact bad (hdr ▸ solution_agrees bd d target same good eq)
  · refine ⟨S, used D j, size.trans (le_max_right _ _), (used_bound j).1, (used_bound j).2, ?_⟩
    rintro v target same agree ⟨x, good, eq⟩
    have bd' : Bounds (retarget D v) :=
      ⟨bd.few, bd.large, target, bd.live, bd.known, bd.often⟩
    obtain ⟨σ, fail⟩ := bad _ (solution_agrees bd d target same good eq)
      (funext fun r => (good r).1)
    exact fail (forced_pass bd' laws good eq j agree (q σ))

end GrekosCompose
