import MetricLinesCover

/-! Explicit lower estimate for all finite metrics in the stated band. -/
noncomputable section
open Finset
open scoped Classical
namespace MetricLines

/-- Least integer with kth power at least n, with a uniform upper bound. -/
theorem choose_scale {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k) :
    ∃ r : ℕ, 0 < r ∧ n ≤ r^k ∧ r^k ≤ 2^k * n := by
  have h : ∃ x : ℕ, n ≤ x^k := ⟨n, Nat.le_self_pow hk.ne' n⟩
  let r := Nat.find h
  have lower : n ≤ r^k := Nat.find_spec h
  have pos : 0 < r := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_pow hk.ne'] at lower
    omega
  refine ⟨r, pos, lower, ?_⟩
  by_cases h₁ : r = 1
  · rw [h₁, one_pow]
    exact Nat.one_le_pow _ _ (by decide : 0 < 2) |>.trans (Nat.le_mul_of_pos_right _ hn)
  have pre : (r-1)^k < n := lt_of_not_ge (Nat.find_min h (m := r-1) (by change r-1 < r; omega))
  calc
    r^k ≤ (2 * (r-1))^k := Nat.pow_le_pow_left (by omega) _
    _ = 2^k * (r-1)^k := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ pre.le

variable {X : Type*} [MetricSpace X] [Fintype X]

/-- After losing at most 18 r³ vertices, compare the two counts of retained pairs. -/
theorem lower_scale (b : Band X) {r : ℕ} (hr : 0 < r) (hl : #(lines X) ≤ r^4) :
    Fintype.card X ≤ 56 * r^3 := by
  obtain ⟨W, hw, small, deg⟩ := b.prepare hr hl
  let A := keep W fun u => #(keep W (b.Rare W u)) ≤ r
  have sub : A ⊆ W := keep_sub ..
  have ha : #W ≤ #A + 2 * r^3 := prune hr ((b.rare_bound W).trans (by nlinarith))
  let R := fun u a => ¬b.Pass W r u a
  have reject : #(pairs A A R) ≤ #A * (18 * r^3) := by
    apply row_bound
    exact fun u hu => Band.rejected sub small deg hr hu (mem_keep.mp hu).2
  have back : #(pairs A A fun u a => R a u) ≤ #A * (18 * r^3) := by
    rw [← transpose A A R]
    exact reject
  have total : #(A ×ˢ A) ≤ #(pairs A A (b.Good W r)) +
      #(pairs A A R ∪ pairs A A (fun u a => R a u)) := by
    apply split_card
    intro p hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    by_cases f : b.Pass W r p.1 p.2
    · by_cases g : b.Pass W r p.2 p.1
      · exact .inl (mem_pairs.mpr ⟨hu, hv, f, g⟩)
      · exact .inr (mem_union.mpr (.inr (mem_pairs.mpr ⟨hu, hv, g⟩)))
    · exact .inr (mem_union.mpr (.inl (mem_pairs.mpr ⟨hu, hv, f⟩)))
  rw [card_product] at total
  have cardA : #A ≤ 38 * r^3 := by
    have g := (b.good_bound sub hr).trans (Nat.mul_le_mul_right _ hl)
    have k := total.trans (Nat.add_le_add g ((card_union_le ..).trans (Nat.add_le_add reject back)))
    by_contra! he
    have pos : 0 < r^6 := Nat.pow_pos hr
    nlinarith only [pos, k, Nat.mul_le_mul_right (#A) he.le, Nat.mul_le_mul_right (r^3) he.le]
  omega

/-- The lower half of the sharp order, with powers cleared. No hypothesis
on the existence of a universal line or on the number of distinct distances. -/
theorem lower (hn : 2 ≤ Fintype.card X) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ u v : X, u ≠ v → δ ≤ dist u v ∧ dist u v ≤ 2 * δ) :
    (Fintype.card X)^4 ≤ 448^4 * (#(lines X))^3 := by
  let b : Band X := ⟨δ, hd, fun {u v} huv => by simpa only [two_mul] using h u v huv⟩
  have nt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have one : 1 ≤ #(lines X) := Finset.card_pos.mpr ⟨_, line_mem hxy⟩
  obtain ⟨r, hr, lo, hi⟩ := choose_scale one (by decide : 0 < 4)
  calc
    _ ≤ (56 * r^3)^4 := Nat.pow_le_pow_left (lower_scale b hr lo) 4
    _ = 56^4 * (r^4)^3 := by ring
    _ ≤ 56^4 * (2^4 * #(lines X))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
    _ = _ := by ring

end MetricLines
