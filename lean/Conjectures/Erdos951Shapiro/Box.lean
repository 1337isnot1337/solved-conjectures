import Conjectures.Erdos951Shapiro.Constants
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Contracting boxes in totally real fields and the unit height inequality

This file formalizes the statements paragraph of `UNIFORM.md` and the elementary estimates of
its later sections. Throughout `K` is a totally real number field, `σ₁ : K →+* ℝ` the indicated
first embedding, and `d = [K : ℚ]`, which is the number of real embeddings
(`card_realEmbeddings`).

An algebraic integer `x` lies in the box for the cutoff `X` (`InBox`) when `1 < σ₁ x ≤ X` and
`|τ x| ≤ 1` for every other real embedding `τ`; it lies in the positive box (`InPosBox`) when in
addition `0 < τ x` for every other `τ`. For a finite family `s` of algebraic integers,
`MulIndependent s` is multiplicative independence in `K`, and `ProdSeparated σ₁ s` says that
the products `∏ σ₁(x) ^ e x` and `∏ σ₁(x) ^ f x` over two exponent vectors that differ on `s`
are at least one apart (the empty product included).

* `separated_mulIndependent`: a separated family of generators above one is independent.
* `pos_mulIndependent_separated`: in the positive box, independence implies separation.
* `box_degree_bound`: an element of the box forces `4 ^ (d - 1) ≤ X ^ 4`, from the norm of
  `x² (1 - x²)`; so `d = O(log X)`.
* `schinzel_unit`: the unit case of Schinzel's height inequality: a unit `u ≠ ±1` satisfies
  `∑_τ |log |τ u|| ≥ d log φ`. The Jensen step for the concave function `log (2 sinh t)` is
  `card_mul_log_gold_le_sum`.
* `prod_abs_eq_abs_norm`: `∏_τ |τ x| = |N x|`, the identity used throughout.
-/

noncomputable section

namespace Erdos951Shapiro

open NumberField Real Finset Module

open scoped goldenRatio

section Defs

variable {K : Type*} [Field K]

/-- The contracting box for the cutoff `X`. -/
def InBox (σ₁ : K →+* ℝ) (X : ℝ) (x : 𝓞 K) : Prop :=
  1 < σ₁ (x : K) ∧ σ₁ (x : K) ≤ X ∧ ∀ τ : K →+* ℝ, τ ≠ σ₁ → |τ (x : K)| ≤ 1

/-- The positive box: the box with all other images positive. -/
def InPosBox (σ₁ : K →+* ℝ) (X : ℝ) (x : 𝓞 K) : Prop :=
  InBox σ₁ X x ∧ ∀ τ : K →+* ℝ, τ ≠ σ₁ → 0 < τ (x : K)

/-- Multiplicative independence of a finite family of algebraic integers. -/
def MulIndependent (s : Finset (𝓞 K)) : Prop :=
  ∀ k : 𝓞 K → ℤ, ∏ x ∈ s, (x : K) ^ k x = 1 → ∀ x ∈ s, k x = 0

/-- Unit separation of all products of the real generators `σ₁ x`, `x ∈ s`, over distinct
exponent vectors (the empty product included). -/
def ProdSeparated (σ₁ : K →+* ℝ) (s : Finset (𝓞 K)) : Prop :=
  ∀ e f : 𝓞 K → ℕ, (∃ x ∈ s, e x ≠ f x) →
    1 ≤ |∏ x ∈ s, σ₁ (x : K) ^ e x - ∏ x ∈ s, σ₁ (x : K) ^ f x|

end Defs

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

variable (K) in
/-- The real embeddings of a totally real field are its complex embeddings. -/
def realToComplex : (K →+* ℝ) ≃ (K →+* ℂ) :=
  Equiv.ofBijective (fun τ => Complex.ofRealHom.comp τ)
    ⟨fun τ τ' h => by
      ext x
      have := RingHom.congr_fun h x
      simpa using this,
     fun f => by
      have hf := IsTotallyReal.complexEmbedding_isReal f
      refine ⟨hf.embedding, ?_⟩
      ext x
      simp⟩

variable (K) in
/-- A totally real field of degree `d` has exactly `d` real embeddings. -/
theorem card_realEmbeddings : Fintype.card (K →+* ℝ) = finrank ℚ K := by
  rw [Fintype.card_congr (realToComplex K), NumberField.Embeddings.card K ℂ]

/-- `∏_τ |τ x| = |N x|` over the real embeddings. -/
theorem prod_abs_eq_abs_norm (x : K) :
    ∏ τ : K →+* ℝ, |τ x| = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  have h := congrArg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
  simp only [norm_prod] at h
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => ‖f x‖) (fun g => ‖g x‖)
    fun _ => by simp [RingHom.equivRatAlgHom_apply]] at h
  rw [Fintype.prod_equiv (realToComplex K) (fun τ => |τ x|) (fun g => ‖g x‖)
    fun τ => by
      show |τ x| = ‖((τ x : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs]]
  rw [← h]
  simp [Complex.norm_ratCast]

/-- A nonzero algebraic integer has `|N x| ≥ 1`. -/
theorem one_le_prod_abs {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ ∏ τ : K →+* ℝ, |τ (x : K)| := by
  rw [prod_abs_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

omit [IsTotallyReal K] in
open Classical in
theorem prod_abs_split (σ₁ : K →+* ℝ) (y : K) :
    ∏ τ : K →+* ℝ, |τ y| = |σ₁ y| * ∏ τ ∈ univ.erase σ₁, |τ y| :=
  (mul_prod_erase univ (fun τ : K →+* ℝ => |τ y|) (mem_univ σ₁)).symm

theorem zpow_eq_div_toNat {F : Type*} [Field F] {a : F} (ha : a ≠ 0) (k : ℤ) :
    a ^ k = a ^ k.toNat / a ^ (-k).toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ ha, Int.toNat_sub_toNat_neg]

omit [NumberField K] [IsTotallyReal K] in
/-- Any separated family of generators above one is multiplicatively independent. -/
theorem separated_mulIndependent {σ₁ : K →+* ℝ} {s : Finset (𝓞 K)}
    (hs : ∀ x ∈ s, 1 < σ₁ (x : K)) (hsep : ProdSeparated σ₁ s) : MulIndependent s := by
  intro k hk x hx
  by_contra hne
  have hk' : ∏ y ∈ s, σ₁ (y : K) ^ k y = 1 := by
    have := congrArg σ₁ hk
    simpa only [map_prod, map_zpow₀, map_one] using this
  have hne0 : ∀ y ∈ s, σ₁ (y : K) ≠ 0 := fun y hy => by linarith [hs y hy]
  have hsplit : ∏ y ∈ s, σ₁ (y : K) ^ k y =
      (∏ y ∈ s, σ₁ (y : K) ^ (k y).toNat) / ∏ y ∈ s, σ₁ (y : K) ^ (-k y).toNat := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun y hy => zpow_eq_div_toNat (hne0 y hy) (k y)
  have hden : ∏ y ∈ s, σ₁ (y : K) ^ (-k y).toNat ≠ 0 :=
    prod_ne_zero_iff.mpr fun y hy => pow_ne_zero _ (hne0 y hy)
  have heq : ∏ y ∈ s, σ₁ (y : K) ^ (k y).toNat = ∏ y ∈ s, σ₁ (y : K) ^ (-k y).toNat := by
    rw [hsplit, div_eq_one_iff_eq hden] at hk'
    exact hk'
  have hdiff : (k x).toNat ≠ (-k x).toNat := by omega
  have := hsep (fun y => (k y).toNat) (fun y => (-k y).toNat) ⟨x, hx, hdiff⟩
  rw [heq, sub_self, abs_zero] at this
  linarith

/-- In the positive box, multiplicative independence implies separation of all products. -/
theorem pos_mulIndependent_separated {σ₁ : K →+* ℝ} {X : ℝ} {s : Finset (𝓞 K)}
    (hs : ∀ x ∈ s, InPosBox σ₁ X x) (hind : MulIndependent s) : ProdSeparated σ₁ s := by
  classical
  intro e f ⟨x0, hx0, hne⟩
  set u : 𝓞 K := ∏ x ∈ s, x ^ e x
  set v : 𝓞 K := ∏ x ∈ s, x ^ f x
  have hx0' : ∀ x ∈ s, (x : K) ≠ 0 := fun x hx h => by
    have := (hs x hx).1.1
    rw [h, map_zero] at this; linarith
  have huv : u ≠ v := by
    intro h
    have hK : ∏ x ∈ s, (x : K) ^ e x = ∏ x ∈ s, (x : K) ^ f x := by
      have := congrArg (fun z : 𝓞 K => (z : K)) h
      simpa [u, v] using this
    have := hind (fun x => (e x : ℤ) - f x) (by
      rw [← div_eq_one_iff_eq (prod_ne_zero_iff.mpr fun x hx => pow_ne_zero _ (hx0' x hx)),
        ] at hK
      rw [← hK, ← prod_div_distrib]
      exact prod_congr rfl fun x hx => by
        rw [zpow_sub₀ (hx0' x hx), zpow_natCast, zpow_natCast]) x0 hx0
    omega
  have hw : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h1 := one_le_prod_abs hw
  rw [prod_abs_split σ₁] at h1
  have hrest : ∏ τ ∈ univ.erase σ₁, |τ ((u - v : 𝓞 K) : K)| ≤ 1 := by
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun τ hτ => ?_
    have hτ' : τ ≠ σ₁ := ne_of_mem_erase hτ
    have hmem : ∀ g : 𝓞 K → ℕ, 0 < τ ((∏ x ∈ s, x ^ g x : 𝓞 K) : K) ∧
        τ ((∏ x ∈ s, x ^ g x : 𝓞 K) : K) ≤ 1 := by
      intro g
      simp only [map_prod, map_pow]
      refine ⟨prod_pos fun x hx => pow_pos ((hs x hx).2 τ hτ') _,
        prod_le_one₀ (fun x hx => pow_nonneg ((hs x hx).2 τ hτ').le _) fun x hx =>
          pow_le_one₀ ((hs x hx).2 τ hτ').le ?_⟩
      have := (hs x hx).1.2.2 τ hτ'
      exact (le_abs_self _).trans this
    have hu := hmem e
    have hv := hmem f
    rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_sub, abs_le]
    simp only [RingOfIntegers.coe_eq_algebraMap] at hu hv
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hnn : 0 ≤ |σ₁ ((u - v : 𝓞 K) : K)| := abs_nonneg _
  have : 1 ≤ |σ₁ ((u - v : 𝓞 K) : K)| := by nlinarith
  simpa [u, v, map_prod, map_pow] using this

/-- An element of the box forces `4 ^ (d - 1) ≤ X ^ 4`. -/
theorem box_degree_bound {σ₁ : K →+* ℝ} {X : ℝ} {x : 𝓞 K} (hx : InBox σ₁ X x) :
    (4 : ℝ) ^ (finrank ℚ K - 1) ≤ X ^ 4 := by
  classical
  obtain ⟨h1, h2, h3⟩ := hx
  set y : 𝓞 K := x ^ 2 * (1 - x ^ 2)
  have hyK : ∀ τ : K →+* ℝ, τ (y : K) = τ x ^ 2 * (1 - τ x ^ 2) := by
    intro τ; simp [y]
  have hy0 : y ≠ 0 := by
    intro h
    have := hyK σ₁
    rw [h, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    have : 1 < σ₁ (x : K) ^ 2 := by nlinarith
    nlinarith
  have hprod := one_le_prod_abs hy0
  rw [prod_abs_split σ₁] at hprod
  have hfirst : |σ₁ (y : K)| ≤ X ^ 4 := by
    have ht4 : σ₁ (x : K) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) h2 4
    have ht2 : 1 ≤ σ₁ (x : K) ^ 2 := by nlinarith
    rw [hyK, abs_le]
    constructor <;> nlinarith
  have hrest : ∏ τ ∈ univ.erase σ₁, |τ (y : K)| ≤ (1 / 4) ^ (finrank ℚ K - 1) := by
    rw [← card_realEmbeddings K, ← card_univ, ← card_erase_of_mem (mem_univ σ₁),
      ← prod_const]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun τ hτ => ?_
    have hτ := h3 τ (ne_of_mem_erase hτ)
    rw [hyK]
    have ht : τ x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hτ]
    have ht0 : 0 ≤ τ x ^ 2 := sq_nonneg _
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith [sq_nonneg (τ x ^ 2 - 1 / 2)]
  have hX : 0 ≤ X ^ 4 := by positivity
  have h4 : (0 : ℝ) < 4 ^ (finrank ℚ K - 1) := by positivity
  have key : 1 ≤ X ^ 4 * (1 / 4) ^ (finrank ℚ K - 1) :=
    hprod.trans (mul_le_mul hfirst hrest (prod_nonneg fun _ _ => abs_nonneg _) hX)
  rw [one_div, inv_pow] at key
  rwa [← div_eq_mul_inv, one_le_div h4] at key

/-- `log (2 sinh t)` is concave on `t > 0`. -/
theorem concaveOn_log_two_sinh : ConcaveOn ℝ (Set.Ioi 0) fun t => log (2 * sinh t) := by
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun t => log (2 * sinh t)) (cosh t / sinh t) t := by
    intro t ht
    have hs : 0 < sinh t := sinh_pos_iff.mpr ht
    have := ((hasDerivAt_sinh t).const_mul 2).log (by positivity)
    convert this using 1
    field_simp
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0) ?_ ?_ ?_
  · intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro s hs t ht hst
    rw [(hderiv s hs).deriv, (hderiv t ht).deriv]
    have hs' : 0 < sinh s := sinh_pos_iff.mpr hs
    have ht' : 0 < sinh t := sinh_pos_iff.mpr ht
    rw [div_le_div_iff₀ ht' hs']
    have : 0 ≤ sinh (t - s) := sinh_nonneg_iff.mpr (by linarith [show s ≤ t from hst])
    rw [Real.sinh_sub] at this
    linarith

/-- Jensen's step: if `y_i ≥ 0` and `∏ 2 sinh y_i ≥ 1`, then `∑ y_i ≥ n log φ`. -/
theorem card_mul_log_gold_le_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i) (h : 1 ≤ ∏ i ∈ s, 2 * sinh (y i)) :
    (s.card : ℝ) * log φ ≤ ∑ i ∈ s, y i := by
  have hpos : ∀ i ∈ s, 0 < y i := by
    intro i hi
    rcases (hy i hi).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have : ∏ i ∈ s, 2 * sinh (y i) = 0 :=
        prod_eq_zero hi (by rw [← h', sinh_zero, mul_zero])
      linarith
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hJ := concaveOn_log_two_sinh.le_map_sum (t := s) (w := fun _ => 1 / (s.card : ℝ))
    (p := y) (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul]; field_simp)
    (fun i hi => hpos i hi)
  simp only [smul_eq_mul] at hJ
  rw [← mul_sum, ← mul_sum] at hJ
  have hlog : 0 ≤ ∑ i ∈ s, log (2 * sinh (y i)) := by
    rw [← Real.log_prod (fun i hi => by have := sinh_pos_iff.mpr (hpos i hi); positivity)]
    exact Real.log_nonneg h
  set m := 1 / (s.card : ℝ) * ∑ i ∈ s, y i
  have hm : 0 ≤ log (2 * sinh m) := le_trans (by positivity) hJ
  have hmpos : 0 < m := by
    have : 0 < ∑ i ∈ s, y i := sum_pos hpos hs
    positivity
  have h2 : 1 ≤ 2 * sinh m := by
    rwa [Real.log_nonneg_iff (by have := sinh_pos_iff.mpr hmpos; positivity)] at hm
  have h3 : log φ ≤ m := by
    rw [← sinh_le_sinh]
    have := two_sinh_log_gold
    linarith
  have : (s.card : ℝ) * m = ∑ i ∈ s, y i := by simp only [m]; field_simp
  nlinarith

/-- `|t² - 1| / |t| = 2 sinh |log (|t|)|` for `t ≠ 0`. -/
theorem abs_sq_sub_one_div (t : ℝ) (ht : t ≠ 0) :
    |t ^ 2 - 1| / |t| = 2 * sinh |log (|t|)| := by
  have ha : 0 < |t| := abs_pos.mpr ht
  rw [← sq_abs t]
  set a := |t|
  rw [← abs_sinh, Real.sinh_eq, Real.exp_neg, Real.exp_log ha]
  have e1 : (a ^ 2 - 1) / a = a - a⁻¹ := by field_simp
  rw [show |a ^ 2 - 1| / a = |(a ^ 2 - 1) / a| by rw [abs_div, abs_of_pos ha], e1, abs_div,
    abs_two]
  ring

/-- **Schinzel's height inequality for units of a totally real field.** A unit `u ≠ ±1`
satisfies `∑_τ |log |τ u|| ≥ d log φ`, the sum over the `d` real embeddings. -/
theorem schinzel_unit (u : (𝓞 K)ˣ) (h1 : ((u : 𝓞 K) : K) ≠ 1) (h2 : ((u : 𝓞 K) : K) ≠ -1) :
    (finrank ℚ K : ℝ) * log φ ≤ ∑ τ : K →+* ℝ, |log (|τ ((u : 𝓞 K) : K)|)| := by
  set x : K := ((u : 𝓞 K) : K)
  have hx0 : x ≠ 0 := by simp [x]
  have hτ0 : ∀ τ : K →+* ℝ, τ x ≠ 0 := fun τ => (map_ne_zero τ).mpr hx0
  -- `u² - 1` is a nonzero algebraic integer
  have hy0 : ((u : 𝓞 K) ^ 2 - 1) ≠ 0 := by
    intro h
    have : (x - 1) * (x + 1) = 0 := by
      have := congrArg (fun z : 𝓞 K => (z : K)) h
      simp only [map_sub, map_pow, map_one, map_zero] at this
      linear_combination this
    rcases mul_eq_zero.mp this with h' | h'
    · exact h1 (by linear_combination h')
    · exact h2 (by linear_combination h')
  have hN := one_le_prod_abs hy0
  have hunit : ∏ τ : K →+* ℝ, |τ x| = 1 := by
    rw [prod_abs_eq_abs_norm]
    exact_mod_cast Units.norm K u
  have hprod : ∏ τ : K →+* ℝ, 2 * sinh |log (|τ x|)| = ∏ τ : K →+* ℝ, |τ (x ^ 2 - 1)| := by
    rw [← div_one (∏ τ : K →+* ℝ, |τ (x ^ 2 - 1)|), ← hunit, ← prod_div_distrib]
    refine prod_congr rfl fun τ _ => ?_
    rw [← abs_sq_sub_one_div _ (hτ0 τ), map_sub, map_pow, map_one]
  have hne : (univ : Finset (K →+* ℝ)).Nonempty := by
    rw [univ_nonempty_iff, ← Fintype.card_pos_iff, card_realEmbeddings K]
    exact finrank_pos
  have := card_mul_log_gold_le_sum univ hne (fun τ => |log (|τ x|)|) (fun _ _ => abs_nonneg _)
    (by
      rw [hprod]
      simpa [RingOfIntegers.coe_eq_algebraMap] using hN)
  rwa [card_univ, card_realEmbeddings K] at this

/-- The form used for the multiplicity bound: a unit whose absolute logarithms sum to less than
`d log φ` is `±1`. With `2ρ = 0.46 < log φ` (`log_gold_gt`) this covers the ratio of two points
of one logarithmic region. -/
theorem unit_eq_pm_one_of_small (u : (𝓞 K)ˣ)
    (h : ∑ τ : K →+* ℝ, |log (|τ ((u : 𝓞 K) : K)|)| < (finrank ℚ K : ℝ) * log φ) :
    ((u : 𝓞 K) : K) = 1 ∨ ((u : 𝓞 K) : K) = -1 := by
  by_contra hc
  push Not at hc
  exact absurd (schinzel_unit u hc.1 hc.2) (not_le.mpr h)

end Erdos951Shapiro

end
