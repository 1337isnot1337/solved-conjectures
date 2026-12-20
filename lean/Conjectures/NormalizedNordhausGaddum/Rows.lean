import Conjectures.NormalizedNordhausGaddum.Cut

/-!
# Simultaneous estimates for adjacency rows

The projection `Pr g` onto the orthogonal complement of `span {1, g}` (with `g` the centered
degree vector, the same for a graph and its complement) and the uniform row bound (1).
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V : Type*} [Fintype V]

/-! ### Complement identities -/

lemma dg_compl (G : SimpleGraph V) (i : V) :
    dg Gᶜ i = (Fintype.card V : ℝ) - 1 - dg G i := by
  unfold dg
  rw [SimpleGraph.degree_compl]
  have h := G.degree_lt_card_verts i
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  simp

lemma dg_le (G : SimpleGraph V) (i : V) : dg G i ≤ (Fintype.card V : ℝ) - 1 := by
  have h1 := dg_nonneg Gᶜ i
  rw [dg_compl] at h1; linarith

lemma sdeg_compl (G : SimpleGraph V) :
    sdeg Gᶜ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - sdeg G := by
  unfold sdeg
  simp_rw [dg_compl]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp; ring

lemma aq_eq (G : SimpleGraph V) (x y : V → ℝ) : aq G x y = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
  rw [SimpleGraph.dotProduct_mulVec_adjMatrix]; rfl

lemma aq_compl (G : SimpleGraph V) (x y : V → ℝ) :
    aq Gᶜ x y = (x ⬝ᵥ 1) * (y ⬝ᵥ 1) - x ⬝ᵥ y - aq G x y := by
  have rhs : (x ⬝ᵥ 1) * (y ⬝ᵥ 1) - x ⬝ᵥ y - aq G x y = ∑ i, ∑ j,
      (x i * y j - (if i = j then x i * y j else 0) - (if G.Adj i j then x i * y j else 0)) := by
    simp only [Finset.sum_sub_distrib]
    unfold aq
    simp [dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [rhs]
  unfold aq
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases ha : G.Adj i j
    · have : ¬ Gᶜ.Adj i j := by simp [SimpleGraph.compl_adj, ha]
      simp [this, hij, ha]
    · have : Gᶜ.Adj i j := by simp [SimpleGraph.compl_adj, ha, hij]
      simp [this, hij, ha]

lemma aq_add_left (G : SimpleGraph V) (x y z : V → ℝ) : aq G (x + y) z = aq G x z + aq G y z := by
  simp only [aq_eq, add_dotProduct]
lemma aq_smul_left (G : SimpleGraph V) (c : ℝ) (x z : V → ℝ) : aq G (c • x) z = c * aq G x z := by
  simp only [aq_eq, smul_dotProduct, smul_eq_mul]
lemma aq_add_right (G : SimpleGraph V) (x y z : V → ℝ) : aq G z (x + y) = aq G z x + aq G z y := by
  simp only [aq_eq, Matrix.mulVec_add, dotProduct_add]
lemma aq_smul_right (G : SimpleGraph V) (c : ℝ) (x z : V → ℝ) : aq G z (c • x) = c * aq G z x := by
  simp only [aq_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
lemma aq_sub_left (G : SimpleGraph V) (x y z : V → ℝ) : aq G (x - y) z = aq G x z - aq G y z := by
  simp only [aq_eq, sub_dotProduct]
lemma aq_sub_right (G : SimpleGraph V) (x y z : V → ℝ) : aq G z (x - y) = aq G z x - aq G z y := by
  simp only [aq_eq, Matrix.mulVec_sub, dotProduct_sub]

lemma aq_single_single (G : SimpleGraph V) (i : V) :
    aq G (Pi.single i 1) (Pi.single i 1) = 0 := by
  rw [aq_eq]
  simp [SimpleGraph.adjMatrix_apply]

/-- The row of the adjacency matrix. -/
noncomputable def rowv (G : SimpleGraph V) (i : V) : V → ℝ := fun j => if G.Adj i j then 1 else 0

lemma aq_single_right (G : SimpleGraph V) (x : V → ℝ) (i : V) :
    aq G x (Pi.single i 1) = x ⬝ᵥ rowv G i := by
  rw [aq_eq]
  simp only [dotProduct, rowv]
  apply Finset.sum_congr rfl; intro k _
  rw [Matrix.mulVec_single_one]
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm]

/-! ### The projection -/

/-- Orthogonal projection onto `span {1, g}ᗮ` (for centered `g`). -/
noncomputable def Pr (g x : V → ℝ) : V → ℝ :=
  x - ((x ⬝ᵥ 1) / (Fintype.card V : ℝ)) • (1 : V → ℝ) - ((x ⬝ᵥ g) / (g ⬝ᵥ g)) • g

section Proj

variable (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
include hg hn

omit hg hn in
lemma one_dot_one : (1 : V → ℝ) ⬝ᵥ 1 = (Fintype.card V : ℝ) := by
  simp [dotProduct]

lemma Pr_dot_one (x : V → ℝ) : Pr g x ⬝ᵥ 1 = 0 := by
  unfold Pr
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hg, one_dot_one (V := V)]
  field_simp; ring

lemma Pr_dot_g (x : V → ℝ) : Pr g x ⬝ᵥ g = 0 := by
  unfold Pr
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm 1 g, hg]
  by_cases hgg : g ⬝ᵥ g = 0
  · have : g = 0 := dotProduct_self_eq_zero.mp hgg
    subst this; simp
  · field_simp; ring

omit hg hn in
lemma Pr_dot (x y : V → ℝ) :
    Pr g x ⬝ᵥ y = x ⬝ᵥ y - (x ⬝ᵥ 1) * (y ⬝ᵥ 1) / (Fintype.card V : ℝ)
      - (x ⬝ᵥ g) * (y ⬝ᵥ g) / (g ⬝ᵥ g) := by
  unfold Pr
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm 1 y, dotProduct_comm g y]
  ring

lemma Pr_dot_Pr (x y : V → ℝ) : Pr g x ⬝ᵥ Pr g y = Pr g x ⬝ᵥ y := by
  have e : Pr g y = y - ((y ⬝ᵥ 1) / (Fintype.card V : ℝ)) • (1 : V → ℝ)
      - ((y ⬝ᵥ g) / (g ⬝ᵥ g)) • g := rfl
  rw [e]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, Pr_dot_one g hg hn, Pr_dot_g g hg hn]
  ring

omit hg hn in
lemma Pr_sub (x y : V → ℝ) : Pr g (x - y) = Pr g x - Pr g y := by
  unfold Pr
  simp only [sub_dotProduct]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit hg hn in
lemma Pr_add (x y : V → ℝ) : Pr g (x + y) = Pr g x + Pr g y := by
  unfold Pr
  simp only [add_dotProduct]
  funext k
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit hg hn in
lemma Pr_smul (c : ℝ) (x : V → ℝ) : Pr g (c • x) = c • Pr g x := by
  unfold Pr
  simp only [smul_dotProduct, smul_eq_mul]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Pr_one : Pr g (1 : V → ℝ) = 0 := by
  unfold Pr
  rw [one_dot_one (V := V), dotProduct_comm, hg]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply]
  field_simp; ring

lemma Pr_g : Pr g g = 0 := by
  unfold Pr
  rw [hg]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases hgg : g ⬝ᵥ g = 0
  · have : g = 0 := by
      have := dotProduct_self_eq_zero.mp hgg
      exact this
    simp [this]
  · field_simp; ring

lemma Pr_self_dot (x : V → ℝ) : Pr g x ⬝ᵥ Pr g x ≤ x ⬝ᵥ x := by
  rw [Pr_dot_Pr g hg hn, Pr_dot g]
  have h1 : 0 ≤ (x ⬝ᵥ 1) * (x ⬝ᵥ 1) / (Fintype.card V : ℝ) :=
    div_nonneg (mul_self_nonneg _) hn.le
  have h2 : 0 ≤ (x ⬝ᵥ g) * (x ⬝ᵥ g) / (g ⬝ᵥ g) := by
    apply div_nonneg (mul_self_nonneg _)
    simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  linarith

end Proj

lemma Pr_neg (g x : V → ℝ) : Pr (-g) x = Pr g x := by
  unfold Pr
  simp only [dotProduct_neg, neg_dotProduct, neg_neg]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  by_cases hgg : g ⬝ᵥ g = 0
  · rw [hgg]; simp
  · field_simp

/-! ### Degree data -/

/-- Centered degree vector. -/
noncomputable def gvec (G : SimpleGraph V) : V → ℝ :=
  fun i => dg G i - sdeg G / (Fintype.card V : ℝ)

lemma gvec_dot_one (G : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) :
    gvec G ⬝ᵥ 1 = 0 := by
  simp only [gvec, dotProduct, Pi.one_apply, mul_one]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold sdeg; field_simp; ring

lemma gvec_compl (G : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) :
    gvec Gᶜ = -gvec G := by
  funext i
  simp only [gvec, Pi.neg_apply, dg_compl, sdeg_compl]
  field_simp; ring

lemma dg_eq_gvec (G : SimpleGraph V) (_hn : (0:ℝ) < Fintype.card V) :
    dg G = gvec G + (sdeg G / (Fintype.card V : ℝ)) • (1 : V → ℝ) := by
  funext i; simp [gvec]

lemma Pr_dg (G : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) : Pr (gvec G) (dg G) = 0 := by
  have hg := gvec_dot_one G hn
  rw [dg_eq_gvec G hn, Pr_add _, Pr_smul _, Pr_one _ hg hn, Pr_g _ hg hn]
  simp

lemma Pr_dot_dg (G : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) (x : V → ℝ) :
    Pr (gvec G) x ⬝ᵥ dg G = 0 := by
  have hg := gvec_dot_one G hn
  rw [dg_eq_gvec G hn, dotProduct_add, dotProduct_smul, Pr_dot_one _ hg hn, Pr_dot_g _ hg hn]
  simp

/-! ### Quadratic discriminant -/

lemma disc_le {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * t ^ 2) : b ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by simpa using h 0
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exfalso
    have hc' : 0 < -c := by linarith
    set t := √((a + 1) / (-c))
    have ht : t ^ 2 = (a + 1) / (-c) := Real.sq_sqrt (by positivity)
    have h1 := h t
    have h2 := h (-t)
    have hct : c * t ^ 2 = -(a + 1) := by
      rw [ht]; have : c ≠ 0 := by linarith
      field_simp
    nlinarith
  · subst hc
    by_contra hb
    push Not at hb
    have hb0 : b ≠ 0 := by
      intro h0; rw [h0] at hb; simp at hb
    have h1 := h (-(a + 1) / (2 * b))
    have : a + 2 * b * (-(a + 1) / (2 * b)) + 0 * (-(a + 1) / (2 * b)) ^ 2 = -1 := by
      field_simp; ring
    linarith
  · have h1 := h (-b / c)
    have : a + 2 * b * (-b / c) + c * (-b / c) ^ 2 = a - b ^ 2 / c := by
      field_simp; ring
    rw [this] at h1
    have : b ^ 2 / c ≤ a := by linarith
    rw [div_le_iff₀ hc] at this
    linarith

/-! ### The row bound -/

/-- Degree-corrected form `B_θ`. -/
noncomputable def Bf (G : SimpleGraph V) (θ : ℝ) (x y : V → ℝ) : ℝ :=
  θ * (∑ k, dg G k * x k * y k) + (1 - θ) * (x ⬝ᵥ dg G) * (y ⬝ᵥ dg G) / sdeg G - aq G x y

lemma Bf_nonneg (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (hs : 0 < sdeg G) (y : V → ℝ) :
    0 ≤ Bf G (1 - lambda2 G) y y := by
  have h := adj_form_le G h2 hs y
  unfold Bf
  have e1 : y ⬝ᵥ dg G = ∑ i, dg G i * y i := by
    simp only [dotProduct]; apply Finset.sum_congr rfl; intro i _; ring
  rw [e1]
  have : (1 - (1 - lambda2 G)) * (∑ i, dg G i * y i) * (∑ i, dg G i * y i) / sdeg G =
      lambda2 G * (∑ i, dg G i * y i) ^ 2 / sdeg G := by ring
  rw [this]; linarith

lemma Bf_expand (G : SimpleGraph V) (θ : ℝ) (z e : V → ℝ) (t : ℝ) :
    Bf G θ (z + t • e) (z + t • e) =
      Bf G θ z z + 2 * Bf G θ z e * t + Bf G θ e e * t ^ 2 := by
  unfold Bf
  rw [aq_add_left, aq_add_right, aq_add_right, aq_smul_left, aq_smul_right, aq_smul_left,
    aq_smul_right, aq_comm G e z]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hs1 : ∑ k, dg G k * (z k + t * e k) * (z k + t * e k) =
      (∑ k, dg G k * z k * z k) + 2 * t * (∑ k, dg G k * z k * e k)
        + t ^ 2 * (∑ k, dg G k * e k * e k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hs1]
  ring

lemma Bf_cs (G : SimpleGraph V) (θ : ℝ) (hB : ∀ y, 0 ≤ Bf G θ y y) (z e : V → ℝ) :
    Bf G θ z e ^ 2 ≤ Bf G θ z z * Bf G θ e e := by
  apply disc_le
  intro t
  have := hB (z + t • e)
  rw [Bf_expand] at this
  linarith

/-- **Row bound (1)**, in squared form: for every vertex `i`,
`‖P a_i‖² ≤ 2 θ² d_i² + 2 L (θ d_i + d_i² / s)` with `L = 1 + (n - 1)(θ + β)`. -/
theorem row_bound (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V)
    (hs : 0 < sdeg G) (hsc : 0 < sdeg Gᶜ)
    (hθ : 0 ≤ 1 - lambda2 G) (hβ : 0 ≤ 1 - lambda2 Gᶜ) (i : V) :
    Pr (gvec G) (rowv G i) ⬝ᵥ Pr (gvec G) (rowv G i) ≤
      2 * (1 - lambda2 G) ^ 2 * dg G i ^ 2 +
      2 * (1 + ((Fintype.card V : ℝ) - 1) * ((1 - lambda2 G) + (1 - lambda2 Gᶜ))) *
        ((1 - lambda2 G) * dg G i + dg G i ^ 2 / sdeg G) := by
  set θ := 1 - lambda2 G
  set β := 1 - lambda2 Gᶜ
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : (0:ℝ) < n := by simp only [n]; exact_mod_cast (show 0 < Fintype.card V by omega)
  set g := gvec G
  have hg : g ⬝ᵥ 1 = 0 := gvec_dot_one G hn
  set di := dg G i
  set s := sdeg G
  set L := 1 + (n - 1) * (θ + β)
  set e : V → ℝ := Pi.single i 1
  set h : V → ℝ := (θ * di) • e + ((1 - θ) * di / s) • dg G - rowv G i
  set z := Pr g h
  have hB : ∀ y, 0 ≤ Bf G θ y y := Bf_nonneg G h2 hs
  have hBc : ∀ y, 0 ≤ Bf Gᶜ β y y := Bf_nonneg Gᶜ h2 hsc
  -- orthogonality of z
  have hz1 : z ⬝ᵥ 1 = 0 := Pr_dot_one g hg hn h
  have hzd : z ⬝ᵥ dg G = 0 := Pr_dot_dg G hn h
  have hzdc : z ⬝ᵥ dg Gᶜ = 0 := by
    have : dg Gᶜ = (n - 1) • (1 : V → ℝ) - dg G := by
      funext k; simp [dg_compl, n]
    rw [this, dotProduct_sub, dotProduct_smul, hz1, hzd]; simp
  -- B(z,z) ≤ L |z|²
  have hdz : ∀ (F : SimpleGraph V), (∑ k, dg F k * z k * z k) ≤ (n - 1) * (z ⬝ᵥ z) := by
    intro F
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have := dg_le F k
    have h0 : 0 ≤ z k * z k := mul_self_nonneg _
    calc dg F k * z k * z k = dg F k * (z k * z k) := by ring
      _ ≤ (n - 1) * (z k * z k) := mul_le_mul_of_nonneg_right this h0
  have hcomp := hBc z
  unfold Bf at hcomp
  rw [hzdc, aq_compl, hz1] at hcomp
  have hzz0 : 0 ≤ z ⬝ᵥ z := by
    simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  simp only [mul_zero, zero_div, add_zero, zero_sub] at hcomp
  have hBzz : Bf G θ z z ≤ L * (z ⬝ᵥ z) := by
    unfold Bf
    rw [hzd]
    simp only [mul_zero, zero_div, add_zero]
    have h1 := hdz G
    have h2' := hdz Gᶜ
    have := mul_le_mul_of_nonneg_left h1 hθ
    have := mul_le_mul_of_nonneg_left h2' hβ
    simp only [L]
    nlinarith
  -- B(z,e) = |z|²
  have hBze : Bf G θ z e = z ⬝ᵥ z := by
    have hzh : z ⬝ᵥ z = z ⬝ᵥ h := Pr_dot_Pr g hg hn h h
    rw [hzh]
    unfold Bf
    simp only [e, h, aq_single_right, dotProduct_sub, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dotProduct_single, mul_one]
    rw [hzd]
    have hsum : ∑ k, dg G k * z k * (Pi.single i (1:ℝ) : V → ℝ) k = di * z i := by
      rw [Finset.sum_eq_single i]
      · simp [di]
      · intro k _ hk; simp [hk]
      · simp
    have hdi : (Pi.single i (1:ℝ) : V → ℝ) ⬝ᵥ dg G = di := by
      rw [single_dotProduct, one_mul]
    rw [hsum, hdi]
    ring
  have hBee : Bf G θ e e ≤ θ * di + di ^ 2 / s := by
    unfold Bf
    simp only [e, aq_single_single, single_dotProduct, one_mul]
    have hsum : ∑ k, dg G k * (Pi.single i (1:ℝ) : V → ℝ) k * (Pi.single i (1:ℝ) : V → ℝ) k
        = di := by
      rw [Finset.sum_eq_single i]
      · simp [di]
      · intro k _ hk; simp [hk]
      · simp
    rw [hsum]
    have : 0 ≤ θ * di * di / s := by
      have := dg_nonneg G i
      positivity
    have e2 : (1 - θ) * di * di / s = di ^ 2 / s - θ * di * di / s := by ring
    linarith
  have hcs := Bf_cs G θ hB z e
  rw [hBze] at hcs
  have hBee0 : 0 ≤ Bf G θ e e := hB e
  have hL0 : 0 ≤ L := by
    simp only [L]
    have : (1:ℝ) ≤ n := by simp only [n]; exact_mod_cast (show 1 ≤ Fintype.card V by omega)
    nlinarith
  have hzz : z ⬝ᵥ z ≤ L * (θ * di + di ^ 2 / s) := by
    by_cases hz : z ⬝ᵥ z = 0
    · rw [hz]
      have : 0 ≤ θ * di + di ^ 2 / s := by
        have := dg_nonneg G i
        positivity
      positivity
    · have hzpos : 0 < z ⬝ᵥ z := lt_of_le_of_ne hzz0 (Ne.symm hz)
      have h3 : (z ⬝ᵥ z) ^ 2 ≤ L * (z ⬝ᵥ z) * (θ * di + di ^ 2 / s) := by
        calc (z ⬝ᵥ z) ^ 2 ≤ Bf G θ z z * Bf G θ e e := hcs
          _ ≤ (L * (z ⬝ᵥ z)) * (θ * di + di ^ 2 / s) :=
            mul_le_mul hBzz hBee hBee0 (by positivity)
      have : (z ⬝ᵥ z) * (z ⬝ᵥ z) ≤ (z ⬝ᵥ z) * (L * (θ * di + di ^ 2 / s)) := by
        nlinarith
      exact le_of_mul_le_mul_left this hzpos
  -- P a_i = θ d_i P e_i - z
  have hrow : Pr g (rowv G i) = (θ * di) • Pr g e - z := by
    have : rowv G i = (θ * di) • e + ((1 - θ) * di / s) • dg G - h := by
      simp only [h]; abel
    rw [this, Pr_sub g, Pr_add g, Pr_smul g, Pr_smul g, Pr_dg G hn]
    simp [z]
  have hee : Pr g e ⬝ᵥ Pr g e ≤ 1 := by
    have := Pr_self_dot g hg hn e
    simpa [e] using this
  rw [hrow]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm z (Pr g e)]
  have hpe0 : 0 ≤ Pr g e ⬝ᵥ Pr g e := by
    simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  have hcross : 2 * (θ * di) * (Pr g e ⬝ᵥ z) ≥
      -((θ * di) ^ 2 * (Pr g e ⬝ᵥ Pr g e) + z ⬝ᵥ z) := by
    have : 0 ≤ ((θ * di) • Pr g e + z) ⬝ᵥ ((θ * di) • Pr g e + z) := by
      simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at this
    rw [dotProduct_comm z (Pr g e)] at this
    nlinarith
  have := mul_le_mul_of_nonneg_left hee (sq_nonneg (θ * di))
  nlinarith

end NormalizedNordhausGaddum
