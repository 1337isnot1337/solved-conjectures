import Conjectures.NormalizedNordhausGaddum.Parallel

/-!
# The hypothetical violating configuration

`Hyp G c iN` collects the hypotheses of the contradiction argument: both `G` and its
complement have no isolated vertices, `θ = 1 - λ₂(G) ≥ 0`, `β = 1 - λ₂(Gᶜ) ≥ 0`,
`(θ + β)² n ≤ c²`, `θ + β ≤ c²` and `1 / n ≤ iN`.
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V : Type*} [Fintype V]

/-- Hypotheses of the asymptotic contradiction argument. -/
structure Hyp (G : SimpleGraph V) (c iN : ℝ) : Prop where
  h2 : 2 ≤ Fintype.card V
  hdeg : ∀ i, 1 ≤ dg G i
  hdegc : ∀ i, 1 ≤ dg Gᶜ i
  hθ : 0 ≤ 1 - lambda2 G
  hβ : 0 ≤ 1 - lambda2 Gᶜ
  hγ : ((1 - lambda2 G) + (1 - lambda2 Gᶜ)) ^ 2 * (Fintype.card V : ℝ) ≤ c ^ 2
  hγc : (1 - lambda2 G) + (1 - lambda2 Gᶜ) ≤ c ^ 2
  hiN : 1 / (Fintype.card V : ℝ) ≤ iN

lemma Hyp.symm {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN) : Hyp Gᶜ c iN where
  h2 := h.h2
  hdeg := h.hdegc
  hdegc := by rw [compl_compl]; exact h.hdeg
  hθ := h.hβ
  hβ := by rw [compl_compl]; exact h.hθ
  hγ := by rw [compl_compl, add_comm]; exact h.hγ
  hγc := by rw [compl_compl, add_comm]; exact h.hγc
  hiN := h.hiN

lemma Hyp.hn {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN) : (0:ℝ) < Fintype.card V := by
  have := h.h2; exact_mod_cast (show 0 < Fintype.card V by omega)

lemma Hyp.hs {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN) : 0 < sdeg G := by
  obtain ⟨i⟩ : Nonempty V := by
    have := h.h2
    exact Fintype.card_pos_iff.mp (by omega)
  have := h.hdeg i
  exact sdeg_pos_of G (by linarith)

lemma Hyp.hsc {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN) : 0 < sdeg Gᶜ := h.symm.hs

lemma Hyp.lam_ge {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN) :
    1 - c ^ 2 ≤ lambda2 G := by
  have := h.hγc; have := h.hβ; linarith

/-- The row bound in the form used below: if `d_i n ≤ K s` then
`‖P a_i‖² ≤ d_i (6 c² + 2 K (iN + c²))`. -/
theorem Hyp.row_eps {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN) (K : ℝ) (hK : 0 ≤ K)
    (i : V) (hi : dg G i * (Fintype.card V : ℝ) ≤ K * sdeg G) :
    Pr (gvec G) (rowv G i) ⬝ᵥ Pr (gvec G) (rowv G i) ≤
      dg G i * (6 * c ^ 2 + 2 * K * (iN + c ^ 2)) := by
  have hrb := row_bound G h.h2 h.hs h.hsc h.hθ h.hβ i
  set θ := 1 - lambda2 G
  set β := 1 - lambda2 Gᶜ
  set n : ℝ := (Fintype.card V : ℝ)
  set d := dg G i
  set s := sdeg G
  set γ := θ + β
  have hn : 0 < n := h.hn
  have hs : 0 < s := h.hs
  have hθ := h.hθ
  have hβ := h.hβ
  have hγn : γ ^ 2 * n ≤ c ^ 2 := h.hγ
  have hγc : γ ≤ c ^ 2 := h.hγc
  have hθγ : θ ≤ γ := by simp only [γ]; linarith
  have hγ0 : 0 ≤ γ := by simp only [γ]; linarith
  have hd0 : 0 ≤ d := dg_nonneg G i
  have hdn : d ≤ n := by have := dg_le G i; simp only [d, n]; linarith
  have hiN : 1 / n ≤ iN := h.hiN
  -- term 1
  have t1 : 2 * θ ^ 2 * d ^ 2 ≤ d * (2 * c ^ 2) := by
    have a1 : θ ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hθ hθγ 2
    have a2 : d ^ 2 ≤ n * d := by nlinarith
    have a3 : θ ^ 2 * d ^ 2 ≤ γ ^ 2 * (n * d) :=
      mul_le_mul a1 a2 (sq_nonneg d) (sq_nonneg γ)
    have a4 : γ ^ 2 * (n * d) = (γ ^ 2 * n) * d := by ring
    have a5 : (γ ^ 2 * n) * d ≤ c ^ 2 * d := mul_le_mul_of_nonneg_right hγn hd0
    nlinarith
  -- the factor L
  have hL : 1 + (n - 1) * (θ + β) ≤ 1 + n * γ := by
    have : (n - 1) * γ ≤ n * γ := by nlinarith
    simpa [γ] using this
  have hL0 : 0 ≤ 1 + (n - 1) * (θ + β) := by
    have : 0 ≤ n - 1 := by
      have : (1:ℝ) ≤ n := by
        have := h.h2; simp only [n]; exact_mod_cast (show 1 ≤ Fintype.card V by omega)
      linarith
    have : 0 ≤ (n - 1) * (θ + β) := mul_nonneg this (by linarith)
    linarith
  -- term 2
  have hds : d ^ 2 / s ≤ d * (K / n) := by
    rw [div_le_iff₀ hs]
    have : d * (K / n) * s = d * (K * s) / n := by field_simp
    rw [this, le_div_iff₀ hn]
    nlinarith
  have hinner : θ * d + d ^ 2 / s ≤ γ * d + d * (K / n) := by
    have : θ * d ≤ γ * d := mul_le_mul_of_nonneg_right hθγ hd0
    linarith
  have hinner0 : 0 ≤ θ * d + d ^ 2 / s := by positivity
  have t2 : 2 * (1 + (n - 1) * (θ + β)) * (θ * d + d ^ 2 / s) ≤
      2 * (1 + n * γ) * (γ * d + d * (K / n)) := by
    have := mul_le_mul hL hinner hinner0 (by nlinarith)
    nlinarith
  have e2 : 2 * (1 + n * γ) * (γ * d + d * (K / n)) =
      d * (2 * γ + 2 * (γ ^ 2 * n) + 2 * K * (1 / n) + 2 * K * γ) := by
    field_simp; ring
  have t3 : 2 * γ + 2 * (γ ^ 2 * n) + 2 * K * (1 / n) + 2 * K * γ ≤
      4 * c ^ 2 + 2 * K * (iN + c ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hiN hK
    have h2 := mul_le_mul_of_nonneg_left hγc hK
    have e : 2 * K * (iN + c ^ 2) = 2 * (K * iN) + 2 * (K * c ^ 2) := by ring
    rw [e]
    have e' : 2 * K * (1 / n) + 2 * K * γ = 2 * (K * (1 / n)) + 2 * (K * γ) := by ring
    linarith
  have t4 := mul_le_mul_of_nonneg_left t3 hd0
  rw [e2] at t2
  have e3 : d * (6 * c ^ 2 + 2 * K * (iN + c ^ 2)) =
      d * (2 * c ^ 2) + d * (4 * c ^ 2 + 2 * K * (iN + c ^ 2)) := by ring
  rw [e3]
  linarith

end NormalizedNordhausGaddum
