import Conjectures.QuadraticApnMaskBound.Masks
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The mask set is the support of a polynomial of degree at most `m`

Section 1 of `PROOF.md`: `1_E` has Boolean degree at most `m`.  In characteristic two the
determinant of a symmetric matrix with zero diagonal is the sum, over fixed-point-free involutions
`σ`, of `∏ᵢ M (σ i) i` (pair each permutation with its inverse); each such product is a square, hence
(over `𝔽₂`) equal to the product of `m` entries.  The entries of the matrix of `A_b` are linear in
`b`, so `1_E = 1 + det (A_b)` has degree at most `m`.  With the minimum weight bound this gives
`|E| ≥ 2^m`.
-/

set_option linter.unusedSectionVars false

namespace QuadraticApnMaskBound

open Finset Classical Equiv

section DetAlt

lemma units_smul_zmod2 (u : ℤˣ) (x : ZMod 2) : u • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul]; exact ZMod.neg_eq_self_mod_two x

lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

variable {n : ℕ}

/-- The product attached to a permutation in the determinant expansion. -/
def permProd (M : Matrix (Fin n) (Fin n) (ZMod 2)) (σ : Perm (Fin n)) : ZMod 2 :=
  ∏ i, M (σ i) i

lemma permProd_inv (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hs : ∀ i j, M i j = M j i)
    (σ : Perm (Fin n)) : permProd M σ⁻¹ = permProd M σ := by
  unfold permProd
  rw [← Fintype.prod_equiv σ (fun j => M (σ⁻¹ (σ j)) (σ j)) (fun i => M (σ⁻¹ i) i)
    (fun _ => rfl)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show σ⁻¹ (σ j) = j by simp, hs]

/-- The set of fixed-point-free involutions. -/
noncomputable def fpfInv (n : ℕ) : Finset (Perm (Fin n)) :=
  univ.filter fun σ => σ * σ = 1 ∧ ∀ i, σ i ≠ i

/-- Determinant of a symmetric zero-diagonal binary matrix: the sum over fixed-point-free
involutions. -/
theorem det_eq_sum_fpfInv (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hs : ∀ i j, M i j = M j i)
    (hd : ∀ i, M i i = 0) : M.det = ∑ σ ∈ fpfInv n, permProd M σ := by
  rw [Matrix.det_apply]
  simp_rw [units_smul_zmod2]
  change ∑ σ, permProd M σ = _
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun σ : Perm (Fin n) => σ * σ = 1)]
  have h0 : ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => ¬ σ * σ = 1), permProd M σ = 0 := by
    refine Finset.sum_involution (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_
    · intro σ _; rw [permProd_inv M hs]; exact zmod2_add_self _
    · intro σ hσ _ h
      simp only [mem_filter, mem_univ, true_and] at hσ
      apply hσ
      calc σ * σ = σ⁻¹ * σ := by rw [h]
        _ = 1 := inv_mul_cancel σ
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      intro h; apply hσ
      have : (σ⁻¹ * σ⁻¹)⁻¹ = 1 := by rw [h, inv_one]
      rwa [mul_inv_rev, inv_inv] at this
    · intro σ _; exact inv_inv σ
  rw [h0, add_zero]
  symm
  refine Finset.sum_subset (fun σ hσ => ?_) (fun σ hσ hσn => ?_)
  · simp only [fpfInv, mem_filter, mem_univ, true_and] at hσ ⊢; exact hσ.1
  · simp only [fpfInv, mem_filter, mem_univ, true_and, not_and, not_forall, not_not] at hσ hσn
    obtain ⟨i, hi⟩ := hσn hσ
    exact Finset.prod_eq_zero (mem_univ i) (by rw [hi, hd])

lemma fpfInv_apply_apply {σ : Perm (Fin n)} (hσ : σ ∈ fpfInv n) (i : Fin n) : σ (σ i) = i := by
  simp only [fpfInv, mem_filter, mem_univ, true_and] at hσ
  have := congrArg (fun τ : Perm (Fin n) => τ i) hσ.1
  simpa using this

lemma fpfInv_ne {σ : Perm (Fin n)} (hσ : σ ∈ fpfInv n) (i : Fin n) : σ i ≠ i := by
  simp only [fpfInv, mem_filter, mem_univ, true_and] at hσ
  exact hσ.2 i

/-- Representatives `i < σ i` of the orbits of a fixed-point-free involution. -/
def reps (σ : Perm (Fin n)) : Finset (Fin n) := univ.filter fun i => i < σ i

lemma card_reps {σ : Perm (Fin n)} (hσ : σ ∈ fpfInv n) : 2 * (reps σ).card = n := by
  have hbij : (univ.filter fun i => ¬ i < σ i).card = (reps σ).card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      simp only [reps, mem_filter, mem_univ, true_and, not_lt] at hi ⊢
      have := fpfInv_ne hσ i
      rw [fpfInv_apply_apply hσ]; exact lt_of_le_of_ne hi this
    · intro i _ j _ h; exact σ.injective h
    · intro j hj
      refine ⟨σ j, ?_, fpfInv_apply_apply hσ j⟩
      simp only [reps, mem_filter, mem_univ, true_and, not_lt] at hj ⊢
      rw [fpfInv_apply_apply hσ]; exact hj.le
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => i < σ i)
  rw [hbij, card_univ, Fintype.card_fin] at this
  unfold reps at this ⊢; omega

lemma prod_eq_prod_reps {σ : Perm (Fin n)} (hσ : σ ∈ fpfInv n) (ℓ : Fin n → ZMod 2)
    (hℓ : ∀ i, ℓ (σ i) = ℓ i) : ∏ i, ℓ i = ∏ i ∈ reps σ, ℓ i := by
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i => i < σ i)]
  have : ∏ i ∈ univ.filter (fun i => ¬ i < σ i), ℓ i = ∏ i ∈ reps σ, ℓ i := by
    refine Finset.prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [reps, mem_filter, mem_univ, true_and, not_lt] at hi ⊢
      rw [fpfInv_apply_apply hσ]; exact lt_of_le_of_ne hi (fpfInv_ne hσ i)
    · intro i _ j _ h; exact σ.injective h
    · intro j hj
      refine ⟨σ j, ?_, fpfInv_apply_apply hσ j⟩
      simp only [reps, mem_filter, mem_univ, true_and, not_lt] at hj ⊢
      rw [fpfInv_apply_apply hσ]; exact hj.le
    · intro i _; exact (hℓ i).symm
  rw [this]
  exact zmod2_mul_self _

end DetAlt

lemma degLE_sum {W : Type*} [AddCommGroup W] {ι : Type*} (s : Finset ι) (j : ℕ)
    (g : ι → W → ZMod 2) (hg : ∀ i ∈ s, DegLE j (g i)) :
    DegLE j (fun x => ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using degLE_const j (0 : ZMod 2)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact degLE_add (hg a (mem_insert_self a s)) (ih fun i hi => hg i (mem_insert_of_mem hi))

variable {V Y : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup Y] [Module (ZMod 2) Y]

lemma zmod2_smul_cases {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (c : ZMod 2) (x : M) :
    (c = 0 ∧ c • x = 0) ∨ (c = 1 ∧ c • x = x) := by
  fin_cases c
  · left; exact ⟨rfl, zero_smul _ x⟩
  · right; exact ⟨rfl, one_smul _ x⟩

section Form

variable {F : V → Y} (hq : IsQuadratic F)
include hq

/-- `A_b` as a bilinear form. -/
noncomputable def bilin (b : Module.Dual (ZMod 2) Y) : LinearMap.BilinForm (ZMod 2) V :=
  LinearMap.mk₂ (ZMod 2) (form F b) (form_add_left hq b)
    (by
      intro c x z
      rcases zmod2_smul_cases c x with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [h, zero_smul]; simp [form, polarMap_zero_left]
      · rw [h, one_smul])
    (form_add_right hq b)
    (by
      intro c x z
      rcases zmod2_smul_cases c z with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [h, zero_smul, form_comm hq]; simp [form, polarMap_zero_left]
      · rw [h, one_smul])

lemma bilin_apply (b : Module.Dual (ZMod 2) Y) (x z : V) : bilin hq b x z = form F b x z := rfl

variable [Fintype V] [Fintype Y]

lemma nondegenerate_iff (b : Module.Dual (ZMod 2) Y) :
    (bilin hq b).Nondegenerate ↔ rad F b = {0} := by
  have hL : (bilin hq b).SeparatingLeft ↔ rad F b = {0} := by
    constructor
    · intro h
      ext x
      simp only [mem_singleton]
      constructor
      · intro hx
        exact h x (fun z => by rw [bilin_apply]; exact mem_rad.1 hx z)
      · rintro rfl; exact zero_mem_rad hq b
    · intro h x hx
      have : x ∈ rad F b := mem_rad.2 fun z => by rw [← bilin_apply hq]; exact hx z
      rw [h] at this
      simpa using this
  have hLR : (bilin hq b).SeparatingRight ↔ (bilin hq b).SeparatingLeft := by
    constructor
    · intro h x hx; exact h x fun z => by rw [bilin_apply, form_comm hq]; exact hx z
    · intro h x hx; exact h x fun z => by rw [bilin_apply, form_comm hq]; exact hx z
  show (bilin hq b).SeparatingLeft ∧ (bilin hq b).SeparatingRight ↔ _
  rw [hLR, and_self, hL]

/-- `1_E = 1 + det (A_b)` in a basis. -/
lemma indicator_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι (ZMod 2) V)
    (b : Module.Dual (ZMod 2) Y) :
    (if b ∈ maskSet F then (1 : ZMod 2) else 0) =
      1 + (LinearMap.BilinForm.toMatrix e (bilin hq b)).det := by
  have key := LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (B := bilin hq b) e
  rw [nondegenerate_iff] at key
  simp only [maskSet, mem_filter, mem_univ, true_and]
  split_ifs with h
  · have : (LinearMap.BilinForm.toMatrix e (bilin hq b)).det = 0 := by
      by_contra hd; exact h (key.2 hd)
    rw [this, add_zero]
  · rw [zmod2_eq_one (key.1 (not_not.1 h))]; rfl

/-- The indicator of the mask set has Boolean degree at most `m` (Section 1). -/
theorem degLE_maskSet_indicator (m : ℕ) (e : Module.Basis (Fin (2 * m)) (ZMod 2) V) :
    DegLE m (fun b : Module.Dual (ZMod 2) Y => if b ∈ maskSet F then (1 : ZMod 2) else 0) := by
  refine degLE_congr (fun b => (indicator_eq hq e b).symm) ?_
  refine degLE_add (degLE_const m 1) ?_
  have hdet : ∀ b : Module.Dual (ZMod 2) Y,
      (LinearMap.BilinForm.toMatrix e (bilin hq b)).det =
        ∑ σ ∈ fpfInv (2 * m), ∏ i ∈ reps σ, form F b (e (σ i)) (e i) := by
    intro b
    rw [det_eq_sum_fpfInv]
    · refine Finset.sum_congr rfl fun σ hσ => ?_
      unfold permProd
      simp only [LinearMap.BilinForm.toMatrix_apply, bilin_apply]
      refine prod_eq_prod_reps hσ _ fun i => ?_
      rw [fpfInv_apply_apply hσ, form_comm hq]
    · intro i j
      simp only [LinearMap.BilinForm.toMatrix_apply, bilin_apply, form_comm hq]
    · intro i
      simp only [LinearMap.BilinForm.toMatrix_apply, bilin_apply, form, polarMap_self,
        map_zero]
  refine degLE_congr (fun b => (hdet b).symm) ?_
  refine degLE_sum _ _ _ fun σ hσ => ?_
  have hcard : (reps σ).card = m := by have := card_reps hσ; omega
  refine degLE_of_le hcard.le ?_
  refine degLE_prod (reps σ) (fun i b => form F b (e (σ i)) (e i)) fun i _ => ?_
  exact degLE_one_of_add fun b b' => by simp [form]

end Form

/-- `|E| ≥ 2^m`, from the degree bound and the minimum weight bound. -/
theorem card_maskSet_ge {V Y : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup Y]
    [Module (ZMod 2) Y] [Fintype V] [Fintype Y] {F : V → Y} (hq : IsQuadratic F) {m : ℕ}
    (hm : 1 ≤ m) (hV : Module.finrank (ZMod 2) V = 2 * m)
    (hY : Module.finrank (ZMod 2) Y = 2 * m) : 2 ^ m ≤ (maskSet F).card := by
  have hcardV : Fintype.card V = 2 ^ (2 * m) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hV]
  have hcardD : Fintype.card (Module.Dual (ZMod 2) Y) = 2 ^ (2 * m) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Subspace.dual_finrank_eq, hY]
  let e := Module.finBasisOfFinrankEq (ZMod 2) V hV
  have hdeg := degLE_maskSet_indicator (Y := Y) hq m e
  have h0 : (0 : Module.Dual (ZMod 2) Y) ∈ maskSet F := by
    simp only [maskSet, mem_filter, mem_univ, true_and]
    intro h
    have hall : ∀ x : V, x ∈ rad F (0 : Module.Dual (ZMod 2) Y) :=
      fun x => mem_rad.2 fun z => by simp [form]
    have : (univ : Finset V) = {0} := by
      ext x; simp only [mem_univ, true_iff]; rw [← h]; exact hall x
    have h1 := congrArg Finset.card this
    rw [card_univ, card_singleton, hcardV] at h1
    have : 2 ≤ 2 ^ (2 * m) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hw := min_weight (2 * m) (Module.Dual (ZMod 2) Y) hcardD m _ hdeg ⟨0, by simp [h0]⟩
  have hwt : wt (fun b : Module.Dual (ZMod 2) Y => if b ∈ maskSet F then (1 : ZMod 2) else 0) =
      (maskSet F).card := by
    unfold wt; congr 1; ext b; simp
  rw [hwt, show 2 * m - m = m by omega] at hw
  exact hw

end QuadraticApnMaskBound
