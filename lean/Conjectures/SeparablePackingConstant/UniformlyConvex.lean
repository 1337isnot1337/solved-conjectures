import Conjectures.SeparablePackingConstant.Small
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Spaces with an equivalent uniformly convex norm

Section 3 of `PROOF.md` and Section 2 of `LATTICE.md`. The second norm `|·|` is a seminorm `N` with
`c * ‖x‖ ≤ N x ≤ C * ‖x‖` for some `c > 0`. The written proof scales it to `c = 1`; here the
constant `c` stays in the statements.
-/

namespace SeparablePackingConstant

open Set L1SumsPackingConstant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `N` is a norm equivalent to the given norm of `X`. -/
def IsEquivalentNorm (N : Seminorm ℝ X) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖

/-- The modulus of convexity
`Δ(s) = inf {1 - |x + y| / 2 : |x| ≤ 1, |y| ≤ 1, |x - y| ≥ s}` of a norm. -/
noncomputable def modulus (N : Seminorm ℝ X) (s : ℝ) : ℝ :=
  sInf {r | ∃ x y, N x ≤ 1 ∧ N y ≤ 1 ∧ s ≤ N (x - y) ∧ r = 1 - N (x + y) / 2}

/-- `N` is uniformly convex: its modulus of convexity is positive on `(0, 2]`. -/
def IsUniformlyConvexNorm (N : Seminorm ℝ X) : Prop := ∀ s, 0 < s → s ≤ 2 → 0 < modulus N s

theorem modulus_le {N : Seminorm ℝ X} {s : ℝ} {x y : X} (hx : N x ≤ 1) (hy : N y ≤ 1)
    (h : s ≤ N (x - y)) : modulus N s ≤ 1 - N (x + y) / 2 := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, y, hx, hy, h, rfl⟩
  rintro _ ⟨x, y, hx, hy, -, rfl⟩
  linarith [map_add_le_add N x y]

/-- The distance from `u` to `Y` in the norm `N`. -/
noncomputable def ndist (N : Seminorm ℝ X) (u : X) (Y : Submodule ℝ X) : ℝ := ⨅ y : Y, N (u - y)

/-- The quantity `h(Y)`: the supremum of the `N`-distances from `Y` to points of the unit ball. -/
noncomputable def height (N : Seminorm ℝ X) (Y : Submodule ℝ X) : ℝ :=
  sSup {r | ∃ u : X, ‖u‖ ≤ 1 ∧ r = ndist N u Y}

section dist

variable {N : Seminorm ℝ X}

theorem ndist_le (u : X) {Y : Submodule ℝ X} {y : X} (hy : y ∈ Y) : ndist N u Y ≤ N (u - y) :=
  ciInf_le (f := fun y : Y => N (u - y)) ⟨0, by rintro _ ⟨y, rfl⟩; exact apply_nonneg N _⟩ ⟨y, hy⟩

theorem le_ndist {u : X} {Y : Submodule ℝ X} {r : ℝ} (h : ∀ y ∈ Y, r ≤ N (u - y)) :
    r ≤ ndist N u Y := le_ciInf fun y => h y y.2

theorem exists_near {u : X} {Y : Submodule ℝ X} {r : ℝ} (h : ndist N u Y < r) :
    ∃ y ∈ Y, N (u - y) < r := by
  obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt h
  exact ⟨y, y.2, hy⟩

variable {C : ℝ}

theorem height_bddAbove (hC : ∀ x, N x ≤ C * ‖x‖) (hC0 : 0 ≤ C) (Y : Submodule ℝ X) :
    BddAbove {r | ∃ u : X, ‖u‖ ≤ 1 ∧ r = ndist N u Y} := by
  refine ⟨C, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have := ndist_le (N := N) u Y.zero_mem
  rw [sub_zero] at this
  exact this.trans ((hC u).trans (mul_le_of_le_one_right hC0 hu))

theorem ndist_le_height (hC : ∀ x, N x ≤ C * ‖x‖) (hC0 : 0 ≤ C) {u : X} (hu : ‖u‖ ≤ 1)
    (Y : Submodule ℝ X) : ndist N u Y ≤ height N Y :=
  le_csSup (height_bddAbove hC hC0 Y) ⟨u, hu, rfl⟩

/-- The distance is at most the length times `h(Y)`. -/
theorem ndist_le_mul (hC : ∀ x, N x ≤ C * ‖x‖) (hC0 : 0 ≤ C) {z : X} {ρ : ℝ} (hρ : 0 < ρ)
    (hz : ‖z‖ ≤ ρ) (Y : Submodule ℝ X) : ndist N z Y ≤ ρ * height N Y := by
  have h1 := ndist_le_height hC hC0 (u := ρ⁻¹ • z) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hρ, mul_one]; exact hz) Y
  refine le_of_forall_pos_lt_add fun e he => ?_
  obtain ⟨y, hy, hlt⟩ := exists_near (lt_add_of_le_of_pos h1 (show 0 < e / ρ by positivity))
  refine (ndist_le z (Y.smul_mem ρ hy)).trans_lt ?_
  have e1 : z - ρ • y = ρ • (ρ⁻¹ • z - y) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  rw [e1, map_smul_eq_mul, Real.norm_of_nonneg hρ.le]
  calc ρ * N (ρ⁻¹ • z - y) < ρ * (height N Y + e / ρ) := by gcongr
    _ = ρ * height N Y + e := by field_simp

/-- By Riesz's lemma `h(Y) ≥ c` if `Y` is not dense. -/
theorem le_height {c : ℝ} (hc : 0 < c) (hcN : ∀ x, c * ‖x‖ ≤ N x) (hC : ∀ x, N x ≤ C * ‖x‖)
    (hC0 : 0 ≤ C) {Y : Submodule ℝ X} (hY : Y.topologicalClosure ≠ ⊤) : c ≤ height N Y := by
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨b, hab, hb⟩ := exists_between ha
  obtain ⟨u, hu, h⟩ := exists_far hY (r := b / c) (by rwa [div_lt_one hc])
  refine hab.trans_le (le_trans (le_ndist fun y hy => ?_) (ndist_le_height hC hC0 hu Y))
  have := h (-y) (neg_mem hy)
  rw [div_le_iff₀ hc] at this
  rw [neg_add_eq_sub] at this
  linarith [hcN (u - y)]

end dist

/-- **Lemma 3.1.** The number `η = c * Δ₀ / 10` is the margin for the distances and `Δ₀ / 10` is
the gain. For `c = 1` this is the statement of the written proof. -/
theorem lemma_3_1 {N : Seminorm ℝ X} {c C L Δ₀ : ℝ} (hc : 0 < c)
    (hC : ∀ x, N x ≤ C * ‖x‖) (hC0 : 0 ≤ C) (hL : c ≤ L) (hΔ0 : 0 < Δ₀) (hΔ1 : Δ₀ ≤ 1)
    (hΔ : ∀ x y, N x ≤ 1 → N y ≤ 1 → 1 / 3 ≤ N (x - y) → N (x + y) / 2 ≤ 1 - Δ₀)
    {Y Y' : Submodule ℝ X} (hYY' : Y ≤ Y') (hY : height N Y ≤ L + c * Δ₀ / 10) {u v : X}
    (hvY' : v ∈ Y') (hv : L - c * Δ₀ / 10 ≤ ndist N v Y) (hu : ‖u‖ ≤ 1)
    (hu' : L - c * Δ₀ / 10 ≤ ndist N u Y') {q : X} (hq : q ∈ Y) {ς : ℝ} (hς : IsSign ς) :
    1 + Δ₀ / 10 < ‖q + (ς / 2) • v + u‖ := by
  by_contra! hz
  set z := q + (ς / 2) • v + u with hzdef
  set η := c * Δ₀ / 10 with hη
  have hη0 : 0 < η := by positivity
  have hηL : η ≤ L * (Δ₀ / 10) := by rw [hη]; nlinarith
  have hL0 : 0 < L := by linarith
  set M := (1 + Δ₀ / 10) * (L + 2 * η) with hM
  have hM0 : 0 < M := by positivity
  have hzd := ndist_le_mul hC hC0 (by positivity) hz Y
  have hud := ndist_le_height hC hC0 hu Y
  obtain ⟨y₁, hy₁, h1⟩ := exists_near (N := N) (u := u) (Y := Y) (r := M) (by rw [hM]; nlinarith)
  obtain ⟨y₂, hy₂, h2⟩ := exists_near (N := N) (u := z) (Y := Y) (r := M) (by
    refine hzd.trans_lt ?_
    rw [hM]; gcongr; linarith)
  -- the difference is long
  have hdiff : (L - η) / 2 ≤ N ((z - y₂) - (u - y₁)) := by
    have e : (z - y₂) - (u - y₁) = (ς / 2) • (v - (-(2 * ς)) • (q - y₂ + y₁)) := by
      have hs : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
      rw [hzdef, smul_sub, smul_smul, show ς / 2 * -(2 * ς) = -(ς * ς) by ring, hs]
      module
    rw [e, map_smul_eq_mul, Real.norm_eq_abs, abs_div, hς.abs, abs_two]
    have := ndist_le (N := N) v (Y.smul_mem (-(2 * ς)) (add_mem (sub_mem hq hy₂) hy₁))
    linarith
  -- the midpoint is long
  have hmid : L - η ≤ N ((z - y₂) + (u - y₁)) / 2 := by
    have e : (z - y₂) + (u - y₁) =
        (2 : ℝ) • (u - (-(1 / 2 : ℝ)) • (q + (ς / 2) • v - y₁ - y₂)) := by
      rw [hzdef]; module
    rw [e, map_smul_eq_mul, Real.norm_eq_abs, abs_two]
    have hm : q + (ς / 2) • v - y₁ - y₂ ∈ Y' := sub_mem (sub_mem (add_mem (hYY' hq)
      (Y'.smul_mem _ hvY')) (hYY' hy₁)) (hYY' hy₂)
    have := ndist_le (N := N) u (Y'.smul_mem (-(1 / 2 : ℝ)) hm)
    linarith
  -- uniform convexity
  have hsc : ∀ w, N (M⁻¹ • w) = N w / M := fun w => by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have huc := hΔ (M⁻¹ • (z - y₂)) (M⁻¹ • (u - y₁)) (by rw [hsc, div_le_one hM0]; exact h2.le)
    (by rw [hsc, div_le_one hM0]; exact h1.le) (by
      rw [← smul_sub, hsc, le_div_iff₀ hM0]
      refine le_trans ?_ hdiff
      have : M ≤ 1.1 * (1.2 * L) := by
        rw [hM]
        have a1 : 1 + Δ₀ / 10 ≤ 1.1 := by linarith
        have a2 : L + 2 * η ≤ 1.2 * L := by nlinarith
        gcongr
      nlinarith)
  rw [← smul_add, hsc, div_div, mul_comm M 2, ← div_div, div_le_iff₀ hM0] at huc
  have h3 : L - η ≤ (1 - Δ₀) * M := hmid.trans huc
  have h4 : M ≤ (1 + Δ₀ / 10) * (L * (1 + Δ₀ / 5)) := by
    rw [hM]; gcongr; linarith
  have h5 : (1 - Δ₀) * M ≤ (1 - Δ₀) * ((1 + Δ₀ / 10) * (L * (1 + Δ₀ / 5))) := by
    gcongr
  have h6 : L * (1 - Δ₀ / 10) ≤ L * ((1 - Δ₀) * ((1 + Δ₀ / 10) * (1 + Δ₀ / 5))) := by
    calc _ ≤ L - η := by linarith
      _ ≤ _ := h3.trans h5
      _ = _ := by ring
  have h7 := le_of_mul_le_mul_left h6 hL0
  nlinarith [pow_pos hΔ0 2, pow_pos hΔ0 3]

/-- **Theorem 2 and Theorem 3 (2), the explicit bound.** If an infinite-dimensional space has an
equivalent uniformly convex norm with modulus of convexity `Δ`, then
`γ*(X) ≤ 2 - Δ(1/3) / 20`. Only `Δ(1/3) > 0` is used. -/
theorem gammaStar_le_of_modulus (hX : ¬ FiniteDimensional ℝ X) {N : Seminorm ℝ X}
    (hN : IsEquivalentNorm N) (hpos : 0 < modulus N (1 / 3)) :
    gammaStar X ≤ ENNReal.ofReal (2 - modulus N (1 / 3) / 20) := by
  obtain ⟨c, C, hc, hcC⟩ := hN
  have hcN : ∀ x, c * ‖x‖ ≤ N x := fun x => (hcC x).1
  have hCN : ∀ x, N x ≤ C * ‖x‖ := fun x => (hcC x).2
  have : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hX inferInstance
  have hC0 : 0 ≤ C := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have h1 := norm_pos_iff.2 hx
    by_contra! h
    nlinarith [hcN x, hCN x]
  set Δ₀ := modulus N (1 / 3) with hΔ₀
  have hΔ : ∀ x y, N x ≤ 1 → N y ≤ 1 → 1 / 3 ≤ N (x - y) → N (x + y) / 2 ≤ 1 - Δ₀ :=
    fun x y hx hy h => by linarith [modulus_le hx hy h]
  have hΔ1 : Δ₀ ≤ 1 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have hx0 : 0 < N x := (mul_pos hc (norm_pos_iff.2 hx)).trans_le (hcN x)
    have hN1 : N ((N x)⁻¹ • x) = 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx0.ne']
    have := modulus_le (N := N) (s := 1 / 3) (x := (N x)⁻¹ • x) (y := 0) hN1.le (by simp)
      (by rw [sub_zero, hN1]; norm_num)
    rw [add_zero, hN1] at this
    linarith
  obtain ⟨ι, _, _, x, Small, hx, hbot, hstage, hcl⟩ := exists_small hX
  set L := sInf (height N '' {Y | Small Y}) with hL
  have hbdd : BddBelow (height N '' {Y | Small Y}) :=
    ⟨c, by rintro _ ⟨Y, hY, rfl⟩; exact le_height hc hcN hCN hC0 (hcl Y hY)⟩
  have hLc : c ≤ L := le_csInf ⟨_, ⊥, hbot, rfl⟩ (by
    rintro _ ⟨Y, hY, rfl⟩; exact le_height hc hcN hCN hC0 (hcl Y hY))
  have hLY : ∀ Y, Small Y → L ≤ height N Y := fun Y hY => csInf_le hbdd ⟨Y, hY, rfl⟩
  have hη : 0 < c * Δ₀ / 10 := by positivity
  obtain ⟨_, ⟨Ys, hYs, rfl⟩, hYsL⟩ := exists_lt_of_csInf_lt
    (s := height N '' {Y | Small Y}) ⟨_, ⊥, hbot, rfl⟩ (lt_add_of_pos_right _ hη)
  -- `h` decreases as the subspace grows
  have hanti : ∀ Y, Ys ≤ Y → height N Y ≤ L + c * Δ₀ / 10 := by
    intro Y hY
    refine le_trans (csSup_le ⟨_, 0, by simp, rfl⟩ ?_) hYsL.le
    rintro _ ⟨u, hu, rfl⟩
    exact (le_ndist fun y hy => ndist_le u (hY hy)).trans (ndist_le_height hCN hC0 hu Ys)
  have hηL : c * Δ₀ / 10 ≤ L / 10 := by nlinarith
  refine gammaStar_le_of_choice hx Ys (fun Y => Small Y ∧ Ys ≤ Y)
    (fun α u => ⟨hstage Ys hYs α u, le_sup_left⟩)
    (fun Y => {u | ‖u‖ ≤ 1 ∧ L - c * Δ₀ / 10 ≤ ndist N u Y}) (by positivity) (by linarith)
    ?_ (fun _ _ u hu => hu.1) ?_ ?_
  · rintro Y ⟨hY, -⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := exists_lt_of_lt_csSup (⟨_, 0, by simp, rfl⟩ :
      {r | ∃ u : X, ‖u‖ ≤ 1 ∧ r = ndist N u Y}.Nonempty)
      (show L - c * Δ₀ / 10 < height N Y by linarith [hLY Y hY])
    exact ⟨u, hu, h.le⟩
  · rintro Y ⟨hY, hYY⟩ u ⟨hu, hud⟩ q hq
    by_contra! hlt
    have h1 : ndist N u Y ≤ ndist N (q + u) Y := le_ndist fun y hy => by
      have := ndist_le (N := N) u (sub_mem hy hq)
      rwa [show u - (y - q) = q + u - y by abel] at this
    have h2 := ndist_le_mul hCN hC0 (by norm_num) hlt.le Y
    have h3 := hanti Y hYY
    linarith
  · rintro Y Y' ⟨hY, hYs1⟩ - hYY' v ⟨hv, hvd⟩ hvY' u ⟨hu, hud⟩ q hq ς hς
    have := lemma_3_1 hc hCN hC0 hLc hpos hΔ1 hΔ hYY' (hanti Y hYs1) hvY' hvd hu hud hq hς
    linarith

end SeparablePackingConstant
