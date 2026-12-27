import GrekosScheduleSample
import Mathlib.Data.Nat.Find

/-!
# Special digits between reset blocks

A full block has B resets followed by one special digit. The labels for
those digits are guards or ordered monomial readings. We count ordered
indices with repetitions, and place all labels before the identifier
tests are applied.
-/

namespace GrekosSchedule
open Finset

variable {R C : Type*} {width : R → ℕ} {versioned : R → Bool}
  {b m w B L : ℕ} {occ : Finset (Occurrence R b)}

/-- For a candidate shorter than every row, the first missing slot can
be fixed across all readings, before the identifiers are supplied. -/
theorem least_missing [DecidableEq R] (labels : Finset (R × ℕ))
    (short : ∀ r, labels.card < width r) :
    ∃ take : (r : R) → Fin (width r),
      ∀ r, (r, (take r).val) ∉ labels ∧ ∀ i < (take r).val, (r,i) ∈ labels := by
  have ex (r : R) : ∃ i : ℕ, i < width r ∧ (r,i) ∉ labels := by
    have size : (labels.image Prod.snd).card < (range (width r)).card := by
      rw [card_range]
      exact card_image_le.trans_lt (short r)
    obtain ⟨i, hi, absent⟩ := exists_mem_notMem_of_card_lt_card size
    exact ⟨i, mem_range.mp hi, fun h => absent (mem_image_of_mem Prod.snd h)⟩
  refine ⟨fun r => ⟨Nat.find (ex r), (Nat.find_spec (ex r)).1⟩, fun r =>
    ⟨(Nat.find_spec (ex r)).2, ?_⟩⟩
  intro i hi
  exact by_contra fun h => Nat.find_min (ex r) hi ⟨hi.trans (Nat.find_spec (ex r)).1, h⟩

/-- On rows disjoint from the incomplete occurrences, a second tuple
can be avoided by constant choices at every sampled value. -/
theorem coarse_guard [DecidableEq R] (few : occ.card ≤ 2*m)
    (miss : Incomplete versioned width occ) (labels : Finset (R × ℕ))
    (short : ∀ r, labels.card < width r) (apart : ∀ a ∈ occ, a.1 ∉ labels.image Prod.fst) :
    ∃ g : Guard m b width, (∀ a ∈ occ, choice versioned g a ≠ a.2.2) ∧
      ∀ r ∈ labels.image Prod.fst, ∃ i : Fin (width r), (r,i.val) ∉ labels ∧ ∀ s, g.2 r s = i := by
  obtain ⟨take, avoid⟩ := least_missing labels short
  let fixed (r : R) := if r ∈ labels.image Prod.fst then some (take r) else none
  have compat : Compatible fixed occ := by
    rintro _ _ h a ha rfl
    simp [fixed, apart a ha] at h
  obtain ⟨g, respects, good⟩ := guard_avoids few miss compat
  exact ⟨g, good, fun r hr => ⟨take r, (avoid r).1, respects r _ (ite_eq_left hr)⟩⟩

/-- A degree index k names degree k+1. A repeated bit index is allowed. -/
abbrev Reading (w : ℕ) (degree : C → ℕ) :=
  Σ c, Σ k : Fin (degree c), (Fin (k.val+1) → Fin w)

theorem reading_card [Fintype C] (w : ℕ) (degree : C → ℕ) :
    Fintype.card (Reading w degree) = ∑ c, ∑ k : Fin (degree c), w^(k.val+1) := by
  simp only [Reading, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]

/-- The final position of each full block may carry one label. -/
def Runs {α : Type*} (B L : ℕ) (s : ℕ → α) : Prop :=
  ∀ a, ∃ j < L, j % (B+1) = B ∧ s j = a

private theorem capacity {α : Type*} [Fintype α] (defaultLabel : α) :
    (∃ s : ℕ → α, Runs B L s) ↔ Fintype.card α * (B+1) ≤ L := by
  constructor
  · rintro ⟨s, run⟩
    choose pos lt special eq using run
    have div (a : α) : pos a / (B+1) < L / (B+1) := by
      apply (Nat.le_div_iff_mul_le (Nat.succ_pos B)).mpr
      rw [Nat.succ_mul, Nat.mul_comm (pos a / (B+1))]
      change (B+1)*(pos a/(B+1)) + (B+1) ≤ L
      have decomp := Nat.mod_add_div (pos a) (B+1)
      have := lt a
      rw [special] at decomp
      omega
    let idx (a : α) : Fin (L / (B+1)) := ⟨_, div a⟩
    have inj : Function.Injective idx := by
      intro a b same
      have q : pos a / (B+1) = pos b / (B+1) := congrArg Fin.val same
      have h := Nat.mod_add_div (pos a) (B+1)
      have g := Nat.mod_add_div (pos b) (B+1)
      rw [q, special] at h
      rw [special] at g
      exact (eq a).symm.trans ((congrArg s (h.symm.trans g)).trans (eq b))
    have card := Fintype.card_le_of_injective idx inj
    rw [Fintype.card_fin] at card
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos B)).mp card
  intro room
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card α ≤ Fintype.card (Fin (Fintype.card α)) by rw [Fintype.card_fin])
  let pos (a : α) := (idx a).val * (B+1) + B
  have inj : Function.Injective pos := by
    intro a b eq
    exact idx.injective (Fin.ext (Nat.eq_of_mul_eq_mul_right
      (Nat.succ_pos _) (Nat.add_right_cancel eq)))
  refine ⟨Function.extend pos id (fun _ => defaultLabel), ?_⟩
  intro a
  refine ⟨pos a, ?_, ?_, inj.extend_apply _ _ a⟩
  · have bound := (Nat.mul_le_mul_right (B+1) (idx a).isLt).trans room
    rw [Nat.succ_mul] at bound
    unfold pos
    omega
  · unfold pos
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]

/-- Exact space for the entire list, including the reset positions that
precede each special digit. -/
theorem schedule_iff [Fintype R] [DecidableEq R] [Fintype C] (degree : C → ℕ)
    (positive : ∀ r, 0 < width r) :
    (∃ s : ℕ → Guard m b width ⊕ Reading w degree, Runs B L s) ↔
      ((b+1)^(budget m) * (∏ r, (width r)^(2^(budget m))) +
        (∑ c, ∑ k : Fin (degree c), w^(k.val+1))) * (B+1) ≤ L := by
  let g : Guard m b width := (fun _ => none, fun r _ => ⟨0, positive r⟩)
  rw [capacity (Sum.inl g), Fintype.card_sum, guard_card, reading_card]

/-- The same schedule works for every incomplete list of at most 2m
occurrences. Duplicates are ignored only in the selection test. -/
theorem scheduled_guard [DecidableEq R] {degree : C → ℕ}
    {s : ℕ → Guard m b width ⊕ Reading w degree} (run : Runs B L s)
    {fixed : (r : R) → Option (Fin (width r))}
    (xs : List (Occurrence R b)) (few : xs.length ≤ 2*m)
    (miss : Incomplete versioned width xs.toFinset) (compat : Compatible fixed xs.toFinset) :
    ∃ j < L, j % (B+1) = B ∧ ∃ g, s j = Sum.inl g ∧
      (∀ r i, fixed r = some i → ∀ key, g.2 r key = i) ∧
      ∀ a ∈ xs, choice versioned g a ≠ a.2.2 := by
  obtain ⟨g, prescribed, avoid⟩ := guard_avoids ((List.toFinset_card_le xs).trans few) miss compat
  obtain ⟨j, small, special, eq⟩ := run (Sum.inl g)
  exact ⟨j, small, special, g, eq, prescribed, fun a ha => avoid a (List.mem_toFinset.mpr ha)⟩

/-- All ordered readings of degrees one through the number of
versioned occurrences in the candidate are present. -/
theorem scheduled_reading {degree : C → ℕ} {s : ℕ → Guard m b width ⊕ Reading w degree}
    (run : Runs B L s) (c : C) (k : Fin (degree c)) (indices : Fin (k.val+1) → Fin w) :
    ∃ j < L, j % (B+1) = B ∧ s j = Sum.inr ⟨c, k, indices⟩ :=
  run (Sum.inr ⟨c, k, indices⟩)

end GrekosSchedule
