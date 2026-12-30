import Conjectures.AmenableNonElementaryGroup.Reiter

/-!
# Reiter's condition with integral weights

`HasInvMean.exists_nat` and `hasInvMean_of_nat`: the existence of an invariant mean is equivalent to a
condition about finitely supported functions with values in `ℕ`.  So on a countable set it is a countable
condition.
-/

namespace AmenableNonElementaryGroup

open Finset

/-- Half of the distance `‖gφ - φ‖₁`. -/
def defect {G X : Type*} [SMul G X] (φ : X →₀ ℕ) (g : G) : ℕ :=
  ∑ x ∈ φ.support, (φ x - φ (g • x))

variable {G X : Type*} [Group G] [MulAction G X]

theorem exists_nat_of_real {w : X →₀ ℝ} (hw : IsProb w) (n : ℕ) :
    ∃ φ : X →₀ ℕ, φ ≠ 0 ∧ (∀ x y, w x = w y → φ x = φ y) ∧ ∀ g : G,
      n1 (w.mapDomain (g • ·) - w) ≤ 1 / (2 * ((n : ℝ) + 1)) →
        (n + 1) * defect φ g ≤ ∑ x ∈ φ.support, φ x := by
  classical
  let s := w.support
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ((n : ℝ) + 2) * s.card)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  let φ : X →₀ ℕ := w.mapRange (fun a : ℝ => ⌊(N : ℝ) * a⌋₊) (by simp)
  have hφ : ∀ x, φ x = ⌊(N : ℝ) * w x⌋₊ := fun x => rfl
  have hle : ∀ x, (φ x : ℝ) ≤ N * w x := fun x =>
    Nat.floor_le (mul_nonneg hN0.le (hw.nonneg x))
  have hlt : ∀ x, (N : ℝ) * w x < φ x + 1 := fun x => Nat.lt_floor_add_one _
  have hφs : φ.support ⊆ s := Finsupp.support_mapRange
  have hw1 : ∑ x ∈ s, w x = 1 := by simpa [pair, Finsupp.sum] using hw.sum
  have htot : (N : ℝ) - s.card ≤ ∑ x ∈ φ.support, (φ x : ℝ) := by
    have h1 : ∑ x ∈ φ.support, (φ x : ℝ) = ∑ x ∈ s, (φ x : ℝ) :=
      sum_subset hφs fun x _ hx => by simpa using hx
    rw [h1]
    have h2 : ∑ x ∈ s, ((N : ℝ) * w x - 1) ≤ ∑ x ∈ s, (φ x : ℝ) :=
      sum_le_sum fun x _ => by linarith [hlt x]
    rw [sum_sub_distrib, ← mul_sum, hw1] at h2
    simpa using h2
  refine ⟨φ, fun h => ?_, fun x y h => by rw [hφ, hφ, h], fun g hg => ?_⟩
  · rw [h] at htot
    simp only [Finsupp.support_zero, sum_empty] at htot
    have : (0 : ℝ) ≤ s.card := by positivity
    nlinarith
  · have h1 : ∑ x ∈ s, |w x - w (g • x)| ≤ n1 (w.mapDomain (g • ·) - w) := by
      have h2 : ∀ x, (w.mapDomain (g • ·) - w) (g • x) = w x - w (g • x) := fun x => by
        rw [Finsupp.sub_apply, Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
      rw [n1_eq (s := (w.mapDomain (g • ·) - w).support ∪ s.image (g • ·)) subset_union_left]
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg subset_union_right
        fun _ _ _ => abs_nonneg _)
      rw [sum_image (MulAction.injective g).injOn]
      exact sum_congr rfl fun x _ => by rw [h2]
    have h2 : (defect φ g : ℝ) ≤ N * (1 / (2 * ((n : ℝ) + 1))) + s.card := by
      have h3 : ∀ x, ((φ x - φ (g • x) : ℕ) : ℝ) ≤ N * |w x - w (g • x)| + 1 := by
        intro x
        rcases le_total (φ x) (φ (g • x)) with h | h
        · rw [Nat.sub_eq_zero_of_le h]
          have := mul_nonneg hN0.le (abs_nonneg (w x - w (g • x)))
          push_cast; linarith
        · rw [Nat.cast_sub h]
          have := mul_le_mul_of_nonneg_left (le_abs_self (w x - w (g • x))) hN0.le
          linarith [hle x, hlt (g • x)]
      rw [defect, Nat.cast_sum]
      calc ∑ x ∈ φ.support, ((φ x - φ (g • x) : ℕ) : ℝ)
          ≤ ∑ x ∈ s, ((φ x - φ (g • x) : ℕ) : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hφs fun _ _ _ => Nat.cast_nonneg _
        _ ≤ ∑ x ∈ s, ((N : ℝ) * |w x - w (g • x)| + 1) := sum_le_sum fun x _ => h3 x
        _ = N * ∑ x ∈ s, |w x - w (g • x)| + s.card := by
            rw [sum_add_distrib, ← mul_sum]; simp
        _ ≤ _ := by gcongr; exact h1.trans hg
    have h4 : (((n + 1) * defect φ g : ℕ) : ℝ) ≤ ((∑ x ∈ φ.support, φ x : ℕ) : ℝ) := by
      push_cast
      refine le_trans ?_ htot
      calc ((n : ℝ) + 1) * defect φ g
          ≤ ((n : ℝ) + 1) * (N * (1 / (2 * ((n : ℝ) + 1))) + s.card) := by gcongr
        _ = N / 2 + (n + 1) * s.card := by field_simp
        _ ≤ _ := by nlinarith
    exact_mod_cast h4

theorem exists_real_of_nat {φ : X →₀ ℕ} (hφ : φ ≠ 0) : ∃ w : X →₀ ℝ, IsProb w ∧ ∀ (g : G) (n : ℕ),
    (n + 1) * defect φ g ≤ ∑ x ∈ φ.support, φ x →
      n1 (w.mapDomain (g • ·) - w) ≤ 2 / ((n : ℝ) + 1) := by
  classical
  let t : ℝ := ∑ x ∈ φ.support, (φ x : ℝ)
  have ht : 0 < t := by
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 hφ
    exact sum_pos (fun x hx => by
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hx); exact_mod_cast this) ⟨x, hx⟩
  let u : X →₀ ℝ := φ.mapRange (fun a : ℕ => (a : ℝ)) (by simp)
  have hu : ∀ x, u x = φ x := fun x => rfl
  have hus : u.support ⊆ φ.support := Finsupp.support_mapRange
  have hu1 : pair u (fun _ => 1) = t := by
    rw [pair, Finsupp.sum_of_support_subset _ hus _ (by simp)]
    simp [hu, t]
  refine ⟨t⁻¹ • u, ⟨fun x => ?_, ?_⟩, fun g n h => ?_⟩
  · rw [Finsupp.smul_apply, hu]; positivity
  · rw [pair, Finsupp.sum_smul_index (by simp)]
    simp only [mul_one]
    rw [← Finsupp.mul_sum]
    have : u.sum (fun _ a => a) = t := by simpa [pair] using hu1
    rw [this, inv_mul_cancel₀ ht.ne']
  · let v := u.mapDomain (g • ·) - u
    have hv : ∀ x, v (g • x) = φ x - φ (g • x) := fun x => by
      rw [Finsupp.sub_apply, Finsupp.mapDomain_apply_of_injective (MulAction.injective g), hu, hu]
    have h0 : (t⁻¹ • u).mapDomain (g • ·) - t⁻¹ • u = t⁻¹ • v := by
      rw [Finsupp.mapDomain_smul, ← smul_sub]
    let T := v.support ∪ φ.support.image (g • ·)
    have h1 : ∑ y ∈ T, v y = 0 := by
      have h2 : pair v (fun _ => 1) = 0 := by
        rw [pair_sub, pair_mapDomain, sub_self]
      rwa [pair, Finsupp.sum_of_support_subset _ (subset_union_left : v.support ⊆ T) _ (by simp),
        sum_congr rfl fun x _ => mul_one _] at h2
    have h2 : ∑ y ∈ T, max (v y) 0 = defect φ g := by
      have h3 : ∑ y ∈ φ.support.image (g • ·), max (v y) 0 = defect φ g := by
        rw [sum_image (MulAction.injective g).injOn, defect, Nat.cast_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [hv]
        rcases le_total (φ x) (φ (g • x)) with h | h
        · rw [Nat.sub_eq_zero_of_le h, max_eq_right (by simpa using h)]; simp
        · rw [Nat.cast_sub h, max_eq_left (by simpa using h)]
      rw [← h3]
      refine (sum_subset subset_union_right fun y _ hy => ?_).symm
      obtain ⟨x, rfl⟩ := MulAction.surjective g y
      have h4 : φ x = 0 := by
        by_contra h5
        exact hy (mem_image_of_mem _ (Finsupp.mem_support_iff.2 h5))
      rw [hv, h4]
      exact max_eq_right (by simp)
    have h3 : n1 v = 2 * defect φ g := by
      have h4 : n1 v = ∑ y ∈ T, (2 * max (v y) 0 - v y) := by
        rw [n1_eq (subset_union_left : v.support ⊆ T)]
        refine sum_congr rfl fun y _ => ?_
        rcases le_total (v y) 0 with h | h
        · rw [abs_of_nonpos h, max_eq_right h]; ring
        · rw [abs_of_nonneg h, max_eq_left h]; ring
      rw [h4, sum_sub_distrib, h1, ← mul_sum, h2, sub_zero]
    rw [h0, n1_smul, abs_of_pos (inv_pos.2 ht), h3]
    have h4 : ((n : ℝ) + 1) * defect φ g ≤ t := by
      have : (((n + 1) * defect φ g : ℕ) : ℝ) ≤ ((∑ x ∈ φ.support, φ x : ℕ) : ℝ) := by
        exact_mod_cast h
      simpa [t] using this
    rw [inv_mul_le_iff₀ ht, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith

/-- An invariant mean gives almost invariant functions with values in `ℕ`, which can be chosen to be
invariant under a commensurated subgroup `S` with finite orbits. -/
theorem HasInvMean.exists_nat (h : HasInvMean G X) {S : Subgroup G} (hS : FinOrb S X)
    (hc : Commensurated S) (n : ℕ) (F : Finset G) : ∃ φ : X →₀ ℕ, φ ≠ 0 ∧
      (∀ s ∈ S, ∀ x, φ (s • x) = φ x) ∧
        ∀ g ∈ F, (n + 1) * defect φ g ≤ ∑ x ∈ φ.support, φ x := by
  obtain ⟨w, hw, hws, hwF⟩ := exists_almost_invariant h hS hc F
    (ε := 1 / (2 * ((n : ℝ) + 1))) (by positivity)
  obtain ⟨φ, h0, h1, h2⟩ := exists_nat_of_real (G := G) hw n
  exact ⟨φ, h0, fun s hs x => h1 _ _ (hws s hs x), fun g hg => h2 g (hwF g hg)⟩

/-- Almost invariant functions with values in `ℕ` give an invariant mean. -/
theorem hasInvMean_of_nat (h : ∀ (n : ℕ) (F : Finset G), ∃ φ : X →₀ ℕ, φ ≠ 0 ∧
    ∀ g ∈ F, (n + 1) * defect φ g ≤ ∑ x ∈ φ.support, φ x) : HasInvMean G X := by
  refine hasInvMean_of_almost_invariant fun F ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  obtain ⟨φ, h0, h2⟩ := h n F
  obtain ⟨w, hw, h3⟩ := exists_real_of_nat (G := G) h0
  refine ⟨w, hw, fun g hg => (h3 g n (h2 g hg)).trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hn
  nlinarith

end AmenableNonElementaryGroup
