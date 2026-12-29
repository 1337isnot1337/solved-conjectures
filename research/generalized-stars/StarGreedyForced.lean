import StarGreedyDefs

/-!
# Forced steps for every safe suffix

Adapt the forced-set argument in StarExtraMax to one maximum free set
and an arbitrary safe suffix. The family of one-point extensions need
not have a prescribed size.
-/

namespace Stars.Extras
open Finset Stars.Nested

variable {r n a b : ℕ} {d : ℕ → ℕ} {R : Finset (Fin r → Fin n)}
    {I U Y : Finset (Fin r)}

/-- A relation exceeding both target terms has a narrow split gap.
At each safe suffix, the maximum free set meets its complement in at
least the gap, while the number of extensions is strictly smaller. -/
theorem forced_window (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (obs : Obstructing R d) (large : target r n a b (d a) (d b) < R.card)
    (free : ∀ T ⊆ I, T.Nonempty → ¬ safe R (d a * d b) T)
    (maximal : ∀ S : Finset (Fin r), I.card < S.card →
      ∃ T ⊆ S, T.Nonempty ∧ safe R (d a * d b) T)
    (size : U.card = r-b) (good : safe R (d a * d b) U) (inside : Y ⊆ Uᶜ)
    (grow : ∀ y ∈ Y, safe R (d a * d b) (insert y U)) :
    b-a ≤ a ∧ b-a ≤ (I ∩ Uᶜ).card ∧ Y.card < b-a := by
  obtain ⟨_, br, split⟩ := (active b).mp (by simp)
  have ad : d a ≤ d a * d b := Nat.le_mul_of_pos_right _ split.le
  have uz : Uᶜ.card = b := by rw [card_compl, Fintype.card_fin, size]; omega
  have force := forced_costs pos ab active obs uz good grow
  have short : Y.card < b-a := by
    by_contra! long
    obtain ⟨W, wy, count⟩ := exists_subset_card_eq long
    obtain ⟨x, hx, away, _⟩ := force (Uᶜ \ W) sdiff_subset
      (by rw [card_sdiff_of_subset (wy.trans inside)]; omega)
    obtain ⟨xu, out⟩ := mem_sdiff.mp hx
    exact out (mem_sdiff.mpr ⟨xu, fun xw => away (wy xw)⟩)
  obtain ⟨T, sub, ts, localFree⟩ :=
    forced_set (show Uᶜ.card = a+(b-a) by omega) force
  have narrow : b-a ≤ a := by
    by_contra! wide
    have direct : R.card ≤ n^(r-T.card) * d a^T.card := by
      by_contra! big
      obtain ⟨W, wt, ne, live⟩ := Nested.safe_piece big
      obtain ⟨x, hx, cost⟩ := localFree _ wt ne
      have seen : Uᶜ \ W ⊆ Wᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
      exact (live x hx).not_ge ((peak_mono R seen _).trans cost)
    apply large.not_ge
    refine direct.trans (le_trans ?_ (le_max_right _ _))
    simp only [ts, min_eq_left (show a+1 ≤ b-a from wide),
      Nat.sub_self, pow_zero, mul_one, Nat.sub_sub]
    exact le_rfl
  refine ⟨narrow, ?_, short⟩
  have le : ((I \ Uᶜ) ∪ T).card ≤ I.card := by
    by_contra! big
    obtain ⟨W, inc, ne, live⟩ := maximal _ big
    exact forced_union sub ad localFree free W inc ne live
  have sep : Disjoint (I \ Uᶜ) T :=
    disjoint_left.mpr fun _ hw ht => (mem_sdiff.mp hw).2 (sub ht)
  rw [card_union_of_disjoint sep, ts] at le
  have := card_sdiff_add_card_inter I Uᶜ
  omega

/-- Nested safe suffixes of the two complementary sizes would force
a cheap target in the larger suffix, contradicting its safety. -/
theorem nested_impossible (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (obs : Obstructing R d) {U V : Finset (Fin r)} (sub : U ⊆ V)
    (small : U.card = r-b) (big : V.card = r-a)
    (safeU : safe R (d a * d b) U) (safeV : safe R (d a * d b) V) : False := by
  obtain ⟨_, br, split⟩ := (active b).mp (by simp)
  have size : Uᶜ.card = b := by rw [card_compl, Fintype.card_fin, small]; omega
  have force := forced_costs (Y := ∅) pos ab active obs size safeU (by simp)
  have inside : Vᶜ ⊆ Uᶜ := fun _ h => mem_compl.mpr fun hu => mem_compl.mp h (sub hu)
  obtain ⟨x, hx, _, cheap⟩ := force Vᶜ inside (by rw [card_compl, Fintype.card_fin, big]; omega)
  have xv : x ∈ V := by simpa using (mem_sdiff.mp hx).2
  exact (safeV x xv).not_ge (cheap.trans (Nat.le_mul_of_pos_right _ split.le))

end Stars.Extras
