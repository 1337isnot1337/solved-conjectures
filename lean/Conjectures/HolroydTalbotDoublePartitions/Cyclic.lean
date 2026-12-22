import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Cyclic orders

Windows of a cyclic order that belong to an intersecting up-set, the comparison of trace sizes
under a decreasing weight, and the equality analysis leading to a full star.
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset

section Windows

variable {s : ℕ} [NeZero s]

/-- The cyclic window of length `t` starting at `i`. -/
def win (i : ZMod s) (t : ℕ) : Finset (ZMod s) := (range t).image fun j : ℕ => i + (j : ZMod s)

theorem mem_win {i x : ZMod s} {t : ℕ} : x ∈ win i t ↔ ∃ j < t, i + (j : ZMod s) = x := by
  simp [win]

theorem natCast_inj_of_lt {a b : ℕ} (ha : a < s) (hb : b < s) (h : (a : ZMod s) = b) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

theorem card_win (i : ZMod s) {t : ℕ} (ht : t ≤ s) : (win i t).card = t := by
  unfold win
  rw [card_image_of_injOn, card_range]
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  exact natCast_inj_of_lt (ha.trans_le ht) (hb.trans_le ht) (add_left_cancel hab)

theorem win_disjoint (i : ZMod s) {t t' : ℕ} (h : t + t' ≤ s) :
    Disjoint (win i t) (win (i + t) t') := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨a, ha, rfl⟩ := mem_win.1 hx
  obtain ⟨b, hb, h2⟩ := mem_win.1 hx'
  have h3 : ((t + b : ℕ) : ZMod s) = (a : ℕ) := by
    push_cast
    exact add_left_cancel ((add_assoc i (t : ZMod s) b).symm.trans h2)
  have := natCast_inj_of_lt (by omega) (by omega) h3
  omega

theorem win_mono (i : ZMod s) {t t' : ℕ} (h : t ≤ t') : win i t ⊆ win i t' :=
  image_subset_image (range_subset_range.2 h)

theorem win_succ_shift (i : ZMod s) (t : ℕ) : win i t ⊆ win (i - 1) (t + 1) := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_win.1 hx
  exact mem_win.2 ⟨j + 1, by omega, by push_cast; ring⟩

theorem win_succ_left (i : ZMod s) (t : ℕ) : win i (t + 1) = insert i (win (i + 1) t) := by
  ext x
  rw [mem_insert, mem_win, mem_win]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases j with _ | j
    · left; simp
    · right; exact ⟨j, by omega, by push_cast; ring⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨j + 1, by omega, by push_cast; ring⟩

theorem win_succ_right (i : ZMod s) (t : ℕ) : win i (t + 1) = insert (i + t) (win i t) := by
  unfold win
  rw [range_add_one, image_insert]

/-- Closed under subtraction of one means everything. -/
theorem eq_univ_of_sub_one {H : Finset (ZMod s)} (hne : H.Nonempty)
    (h : ∀ i ∈ H, i - 1 ∈ H) : H = univ := by
  obtain ⟨i, hi⟩ := hne
  have h1 : ∀ n : ℕ, i - n ∈ H := by
    intro n
    induction n with
    | zero => simpa using hi
    | succ n ih => have := h _ ih; push_cast; rwa [← sub_sub]
  refine eq_univ_of_forall fun x => ?_
  have := h1 (i - x).val
  rw [ZMod.natCast_zmod_val] at this
  simpa using this

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
/-- Starting points of the windows of length `t` in the family. -/
noncomputable def starts (A : Finset α → Prop) (σ : ZMod s ≃ α) (t : ℕ) : Finset (ZMod s) :=
  univ.filter fun i => A ((win i t).map σ.toEmbedding)

theorem mem_starts {A : Finset α → Prop} {σ : ZMod s ≃ α} {t : ℕ} {i : ZMod s} :
    i ∈ starts A σ t ↔ A ((win i t).map σ.toEmbedding) := by simp [starts]

theorem card_starts_le (A : Finset α → Prop) (σ : ZMod s ≃ α) (t : ℕ) :
    (starts A σ t).card ≤ s := by
  have := card_le_univ (starts A σ t); rwa [ZMod.card] at this

variable {A : Finset α → Prop} (hA : ∀ T T', A T → A T' → (T ∩ T').Nonempty)
  (hup : ∀ T T', A T → T ⊆ T' → A T')

include hA in
theorem not_both_disjoint {P Q : Finset (ZMod s)} (σ : ZMod s ≃ α) (h : Disjoint P Q)
    (h1 : A (P.map σ.toEmbedding)) (h2 : A (Q.map σ.toEmbedding)) : False := by
  have := hA _ _ h1 h2
  rw [← map_inter, disjoint_iff_inter_eq_empty.1 h] at this
  simp at this

include hA in
theorem starts_zero (σ : ZMod s ≃ α) : starts A σ 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi => ?_
  have h := mem_starts.1 hi
  exact not_both_disjoint hA σ (P := win i 0) (Q := win i 0) (by simp [win]) h h

include hA in
theorem starts_compl (σ : ZMod s ≃ α) {t : ℕ} (ht : t ≤ s) :
    (starts A σ t).card + (starts A σ (s - t)).card ≤ s := by
  let e : ZMod s ↪ ZMod s := ⟨fun i => i - (t : ZMod s), fun a b h => sub_left_injective h⟩
  have hd : Disjoint (starts A σ t) ((starts A σ (s - t)).map e) := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi'
    refine not_both_disjoint hA σ (win_disjoint (j - (t : ZMod s)) (t := t) (t' := s - t) (by omega))
      (mem_starts.1 hi) ?_
    rw [sub_add_cancel]; exact mem_starts.1 hj
  have := card_le_univ (starts A σ t ∪ (starts A σ (s - t)).map e)
  rwa [card_union_of_disjoint hd, card_map, ZMod.card] at this

include hup in
theorem starts_succ (σ : ZMod s ≃ α) (t : ℕ) (h0 : 0 < (starts A σ t).card) :
    min s ((starts A σ t).card + 1) ≤ (starts A σ (t + 1)).card := by
  have h1 : starts A σ t ⊆ starts A σ (t + 1) := fun i hi =>
    mem_starts.2 (hup _ _ (mem_starts.1 hi) (map_subset_map.2 (win_mono i (by omega))))
  have h2 : ∀ i ∈ starts A σ t, i - 1 ∈ starts A σ (t + 1) := fun i hi =>
    mem_starts.2 (hup _ _ (mem_starts.1 hi) (map_subset_map.2 (win_succ_shift i t)))
  by_cases h : ∀ i ∈ starts A σ t, i - 1 ∈ starts A σ t
  · have h3 := eq_univ_of_sub_one (card_pos.1 h0) h
    have h4 := card_le_card h1
    rw [h3, card_univ, ZMod.card] at h4
    exact (min_le_left _ _).trans h4
  · push Not at h
    obtain ⟨i, hi, hi'⟩ := h
    refine (min_le_right _ _).trans ?_
    rw [← card_insert_of_notMem hi']
    refine card_le_card (insert_subset (h2 i hi) h1)

/-- Folding the possible starts of windows meeting a fixed window. -/
def fold (i : ZMod s) (t : ℕ) (b : ZMod s) : ℕ :=
  if (b - i).val < t then (b - i).val else (b - i).val + t - s

include hA in
theorem fold_mem (σ : ZMod s ≃ α) {t : ℕ} (hs : 2 * t ≤ s) {i : ZMod s}
    (hi : i ∈ starts A σ t) {b : ZMod s} (hb : b ∈ starts A σ t) :
    fold i t b < t ∧ ((b - i).val < t ∨ s < (b - i).val + t) := by
  have hv := ZMod.val_lt (b - i)
  have hbi : b = i + ((b - i).val : ZMod s) := by rw [ZMod.natCast_zmod_val]; ring
  have h2 : (b - i).val < t ∨ s < (b - i).val + t := by
    by_contra hcon
    push Not at hcon
    refine not_both_disjoint hA σ (P := win i t) (Q := win b t) ?_ (mem_starts.1 hi)
      (mem_starts.1 hb)
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := mem_win.1 hx
    obtain ⟨c, hc, h2⟩ := mem_win.1 hx'
    rw [hbi, add_assoc] at h2
    have h3 : (((b - i).val + c : ℕ) : ZMod s) = (a : ℕ) := by
      push_cast; exact add_left_cancel h2
    have := natCast_inj_of_lt (by omega) (by omega) h3
    omega
  refine ⟨?_, h2⟩
  unfold fold
  split_ifs <;> omega

include hA in
theorem fold_injOn (σ : ZMod s ≃ α) {t : ℕ} (hs : 2 * t ≤ s) {i : ZMod s}
    (hi : i ∈ starts A σ t) : Set.InjOn (fold i t) (starts A σ t : Set (ZMod s)) := by
  have key : ∀ b ∈ starts A σ t, ∀ b' ∈ starts A σ t, (b - i).val < t →
      ¬ (b' - i).val < t → (b - i).val ≠ (b' - i).val + t - s := by
    intro b hb b' hb' h1 h2 h
    have hb2 := (fold_mem hA σ hs hi hb').2
    have hv := ZMod.val_lt (b' - i)
    refine not_both_disjoint hA σ (win_disjoint b' (t := t) (t' := t) (by omega))
      (mem_starts.1 hb') ?_
    have h3 : b' + (t : ZMod s) = b := by
      have e1 : b = i + ((b - i).val : ZMod s) := by rw [ZMod.natCast_zmod_val]; ring
      have e2 : b' = i + ((b' - i).val : ZMod s) := by rw [ZMod.natCast_zmod_val]; ring
      have e3 : (b' - i).val + t = (b - i).val + s := by omega
      have e4 := congrArg (Nat.cast : ℕ → ZMod s) e3
      push_cast [ZMod.natCast_self] at e4
      rw [e1, e2, add_assoc]
      push_cast [ZMod.natCast_zmod_val] at e4 ⊢
      rw [e4, add_zero]
    rw [h3]; exact mem_starts.1 hb
  intro b hb b' hb' h
  have hb1 := (fold_mem hA σ hs hi hb).2
  have hb1' := (fold_mem hA σ hs hi hb').2
  have hv := ZMod.val_lt (b - i)
  have hv' := ZMod.val_lt (b' - i)
  have : (b - i).val = (b' - i).val := by
    unfold fold at h
    split_ifs at h with h1 h2 h2
    · exact h
    · exact absurd h (key b hb b' hb' h1 h2)
    · exact absurd h.symm (key b' hb' b hb h2 h1)
    · omega
  have := ZMod.val_injective s this
  exact sub_left_injective this

include hA in
theorem card_starts_le_of_two_mul (σ : ZMod s ≃ α) {t : ℕ} (hs : 2 * t ≤ s) :
    (starts A σ t).card ≤ t := by
  rcases (starts A σ t).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [h]
  · rw [← card_image_of_injOn (fold_injOn hA σ hs hi)]
    refine (card_le_card (t := range t) ?_).trans (card_range t).le
    intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (fold_mem hA σ hs hi hb).1

include hA in
/-- In a cyclic order with the maximal number of windows, a window whose predecessor is missing
is followed by the window sharing just its last point. -/
theorem last_start (σ : ZMod s ≃ α) {t : ℕ} (hs : 2 * t ≤ s) (ht : 0 < t)
    (hc : (starts A σ t).card = t) {i : ZMod s}
    (hi : i ∈ starts A σ t) (hi' : i - 1 ∉ starts A σ t) :
    i + ((t - 1 : ℕ) : ZMod s) ∈ starts A σ t := by
  have himg : (starts A σ t).image (fold i t) = range t := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (fold_mem hA σ hs hi hb).1
    · rw [card_image_of_injOn (fold_injOn hA σ hs hi), hc, card_range]
  have h1 : t - 1 ∈ (starts A σ t).image (fold i t) := by
    rw [himg]; exact mem_range.2 (by omega)
  obtain ⟨b, hb, hbt⟩ := mem_image.1 h1
  have e1 : b = i + ((b - i).val : ZMod s) := by rw [ZMod.natCast_zmod_val]; ring
  have hv := ZMod.val_lt (b - i)
  have h2 := (fold_mem hA σ hs hi hb).2
  unfold fold at hbt
  split_ifs at hbt with h
  · rw [hbt] at e1; rwa [← e1]
  · exfalso
    apply hi'
    have e3 : (b - i).val + 1 = s := by omega
    have e4 := congrArg (Nat.cast : ℕ → ZMod s) e3
    push_cast [ZMod.natCast_self, ZMod.natCast_zmod_val] at e4
    have : i - 1 = b := by linear_combination -e4
    rwa [this]

end Windows

end HolroydTalbotDoublePartitions
