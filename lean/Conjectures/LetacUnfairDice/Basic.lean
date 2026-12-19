import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Normalized dice and partner pairs

A `Setup` records two finite supports `S, T ⊆ ℤ` with weights `a, b` in `(0,1]`
such that the weights at every attained total sum to one and every total has at most two
representations.  This file proves the basic facts: partners, integrality, the bound of three
pairs per difference, collisions and the swap symmetry.
-/

namespace LetacUnfairDice

open Finset

/-- The representations of `n` as `i + j` with `(i,j) ∈ S × T`. -/
def reps (S T : Finset ℤ) (n : ℤ) : Finset (ℤ × ℤ) := (S ×ˢ T).filter (fun x => x.1 + x.2 = n)

/-- The number of pairs in `Z` with sum `m`. -/
def rr (Z : Finset (ℤ × ℤ)) (m : ℤ) : ℕ := (Z.filter (fun x => x.1 + x.2 = m)).card

lemma mem_reps {S T : Finset ℤ} {n : ℤ} {x : ℤ × ℤ} :
    x ∈ reps S T n ↔ x.1 ∈ S ∧ x.2 ∈ T ∧ x.1 + x.2 = n := by
  simp [reps, and_assoc]

/-- Normalized weights of two dice. -/
structure Setup where
  S : Finset ℤ
  T : Finset ℤ
  a : ℤ → ℝ
  b : ℤ → ℝ
  hS : S.Nonempty
  hT : T.Nonempty
  ha0 : ∀ i ∈ S, 0 < a i
  ha1 : ∀ i ∈ S, a i ≤ 1
  hb0 : ∀ j ∈ T, 0 < b j
  hb1 : ∀ j ∈ T, b j ≤ 1
  hsum : ∀ x ∈ S ×ˢ T, ∑ y ∈ reps S T (x.1 + x.2), a y.1 * b y.2 = 1
  htwo : ∀ n, (reps S T n).card ≤ 2

lemma reps_swap (S T : Finset ℤ) (n : ℤ) :
    reps T S n = (reps S T n).image Prod.swap := by
  ext ⟨x, y⟩
  simp only [mem_reps, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨y, x, ⟨h2, h1, by linarith⟩, rfl, rfl⟩
  · rintro ⟨u, v, ⟨h1, h2, h3⟩, rfl, rfl⟩; exact ⟨h2, h1, by linarith⟩

namespace Setup

variable (W : Setup)

/-- Exchange the two dice. -/
def swap : Setup where
  S := W.T
  T := W.S
  a := W.b
  b := W.a
  hS := W.hT
  hT := W.hS
  ha0 := W.hb0
  ha1 := W.hb1
  hb0 := W.ha0
  hb1 := W.ha1
  hsum := by
    intro x hx
    rw [mem_product] at hx
    rw [reps_swap, sum_image (fun u _ v _ h => Prod.swap_injective h)]
    have := W.hsum (x.2, x.1) (mem_product.mpr ⟨hx.2, hx.1⟩)
    simp only at this
    rw [add_comm] at this
    rw [← this]
    apply sum_congr rfl
    intro y _
    simp [mul_comm]
  htwo := by
    intro n
    rw [reps_swap]
    exact (card_image_le).trans (W.htwo n)

@[simp] lemma swap_S : W.swap.S = W.T := rfl
@[simp] lemma swap_T : W.swap.T = W.S := rfl
@[simp] lemma swap_a : W.swap.a = W.b := rfl
@[simp] lemma swap_b : W.swap.b = W.a := rfl

lemma prod_pos {i j : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) : 0 < W.a i * W.b j :=
  mul_pos (W.ha0 i hi) (W.hb0 j hj)

lemma prod_le {i j : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) : W.a i * W.b j ≤ 1 := by
  have := W.ha0 i hi; have := W.hb0 j hj; have := W.ha1 i hi; have := W.hb1 j hj
  nlinarith

/-- Two different pairs with the same total exhaust it. -/
lemma exhaust {i j i' j' : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (hi' : i' ∈ W.S) (hj' : j' ∈ W.T)
    (hne : (i, j) ≠ (i', j')) (hs : i + j = i' + j') :
    W.a i * W.b j + W.a i' * W.b j' = 1 := by
  have hsub : ({(i, j), (i', j')} : Finset (ℤ × ℤ)) ⊆ reps W.S W.T (i + j) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_reps.mpr ⟨hi, hj, rfl⟩
    · exact mem_reps.mpr ⟨hi', hj', hs.symm⟩
  have hcard : (reps W.S W.T (i + j)).card ≤ ({(i, j), (i', j')} : Finset (ℤ × ℤ)).card := by
    rw [card_pair hne]; exact W.htwo _
  have heq := eq_of_subset_of_card_le hsub hcard
  have := W.hsum (i, j) (mem_product.mpr ⟨hi, hj⟩)
  simp only at this
  rw [← heq, sum_pair hne] at this
  exact this

lemma exists_other {i j : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (hlt : W.a i * W.b j < 1) :
    ∃ y ∈ W.S ×ˢ W.T, y ≠ (i, j) ∧ y.1 + y.2 = i + j := by
  by_contra hcon
  push Not at hcon
  have heq : reps W.S W.T (i + j) = {(i, j)} := by
    ext y
    simp only [mem_singleton]
    constructor
    · intro hy
      rw [mem_reps] at hy
      by_contra hne
      exact hne (by_contra fun h => (hcon y (mem_product.mpr ⟨hy.1, hy.2.1⟩) h) hy.2.2)
    · rintro rfl; exact mem_reps.mpr ⟨hi, hj, rfl⟩
  have := W.hsum (i, j) (mem_product.mpr ⟨hi, hj⟩)
  simp only at this
  rw [heq, sum_singleton] at this
  linarith

/-- A pair of product one is the only pair at its total. -/
lemma unit_alone {i j i' j' : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (hi' : i' ∈ W.S) (hj' : j' ∈ W.T)
    (h1 : W.a i * W.b j = 1) (hs : i + j = i' + j') : (i, j) = (i', j') := by
  by_contra hne
  have := W.exhaust hi hj hi' hj' hne hs
  have := W.prod_pos hi' hj'
  linarith

/-- The partner of a pair: the other pair at the same total (if any). -/
noncomputable def pt (x : ℤ × ℤ) : ℤ × ℤ := by
  classical
  exact if h : ∃ y ∈ W.S ×ˢ W.T, y ≠ x ∧ y.1 + y.2 = x.1 + x.2 then h.choose else x

lemma pt_spec {i j : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (hlt : W.a i * W.b j < 1) :
    (W.pt (i, j)).1 ∈ W.S ∧ (W.pt (i, j)).2 ∈ W.T ∧ W.pt (i, j) ≠ (i, j) ∧
    (W.pt (i, j)).1 + (W.pt (i, j)).2 = i + j ∧
    W.a (W.pt (i, j)).1 * W.b (W.pt (i, j)).2 = 1 - W.a i * W.b j := by
  have hex := W.exists_other hi hj hlt
  have hdef : W.pt (i, j) = hex.choose := by
    classical
    unfold pt; rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hmem, hne, hs⟩ := hex.choose_spec
  rw [hdef]
  rw [mem_product] at hmem
  refine ⟨hmem.1, hmem.2, hne, hs, ?_⟩
  have hne' : (i, j) ≠ (hex.choose.1, hex.choose.2) := by
    intro h; apply hne
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1.symm h2.symm
  have := W.exhaust hi hj hmem.1 hmem.2 hne' hs.symm
  linarith

lemma pt_eq {i j i' j' : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (hi' : i' ∈ W.S) (hj' : j' ∈ W.T)
    (hne : (i, j) ≠ (i', j')) (hs : i + j = i' + j') : W.pt (i, j) = (i', j') := by
  have hlt : W.a i * W.b j < 1 := by
    have := W.exhaust hi hj hi' hj' hne hs; have := W.prod_pos hi' hj'; linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := W.pt_spec hi hj hlt
  by_contra hne2
  have hsub : ({(i, j), (i', j'), W.pt (i, j)} : Finset (ℤ × ℤ)) ⊆ reps W.S W.T (i + j) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_reps.mpr ⟨hi, hj, rfl⟩
    · exact mem_reps.mpr ⟨hi', hj', hs.symm⟩
    · exact mem_reps.mpr ⟨h1, h2, h4⟩
  have hc := card_le_card hsub
  rw [card_insert_of_notMem, card_pair (Ne.symm hne2)] at hc
  · have := W.htwo (i + j); omega
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne, Ne.symm h3⟩

lemma pt_pt {i j : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (hlt : W.a i * W.b j < 1) :
    W.pt (W.pt (i, j)) = (i, j) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := W.pt_spec hi hj hlt
  have : W.pt ((W.pt (i, j)).1, (W.pt (i, j)).2) = (i, j) :=
    W.pt_eq h1 h2 hi hj (by simpa using h3) h4
  simpa using this

/-- Partner facts with names for the coordinates. -/
lemma pt_row {i j p h : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (hlt : W.a i * W.b j < 1)
    (hpt : W.pt (i, j) = (p, h)) :
    p ∈ W.S ∧ h ∈ W.T ∧ p + h = i + j ∧ W.a p * W.b h = 1 - W.a i * W.b j ∧ p ≠ i ∧ h ≠ j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := W.pt_spec hi hj hlt
  rw [hpt] at h1 h2 h3 h4 h5
  refine ⟨h1, h2, h4, h5, ?_, ?_⟩
  · rintro rfl; apply h3; simp only [Prod.mk.injEq, true_and]; linarith
  · rintro rfl; apply h3; simp only [Prod.mk.injEq, and_true]; linarith

lemma pt_back {i j p h : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (hlt : W.a i * W.b j < 1)
    (hpt : W.pt (i, j) = (p, h)) : W.pt (p, h) = (i, j) := by
  have := W.pt_pt hi hj hlt; rwa [hpt] at this

/-! ### Integrality -/

lemma a_max : W.a (W.S.max' W.hS) = 1 ∧ W.b (W.T.max' W.hT) = 1 := by
  set s := W.S.max' W.hS; set t := W.T.max' W.hT
  have hs := W.S.max'_mem W.hS; have ht := W.T.max'_mem W.hT
  have heq : reps W.S W.T (s + t) = {(s, t)} := by
    ext y; simp only [mem_singleton, mem_reps]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := W.S.le_max' _ h1; have := W.T.le_max' _ h2
      ext <;> simp <;> linarith
    · rintro rfl; exact ⟨hs, ht, rfl⟩
  have := W.hsum (s, t) (mem_product.mpr ⟨hs, ht⟩)
  simp only at this
  rw [heq, sum_singleton] at this
  have := W.ha0 s hs; have := W.hb0 t ht; have := W.ha1 s hs; have := W.hb1 t ht
  constructor <;> nlinarith

lemma a_min : W.a (W.S.min' W.hS) = 1 ∧ W.b (W.T.min' W.hT) = 1 := by
  set s := W.S.min' W.hS; set t := W.T.min' W.hT
  have hs := W.S.min'_mem W.hS; have ht := W.T.min'_mem W.hT
  have heq : reps W.S W.T (s + t) = {(s, t)} := by
    ext y; simp only [mem_singleton, mem_reps]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := W.S.min'_le _ h1; have := W.T.min'_le _ h2
      ext <;> simp <;> linarith
    · rintro rfl; exact ⟨hs, ht, rfl⟩
  have := W.hsum (s, t) (mem_product.mpr ⟨hs, ht⟩)
  simp only at this
  rw [heq, sum_singleton] at this
  have := W.ha0 s hs; have := W.hb0 t ht; have := W.ha1 s hs; have := W.hb1 t ht
  constructor <;> nlinarith

open Polynomial in
/-- The generating polynomial of a normalized die. -/
noncomputable def genpoly (S : Finset ℤ) (hS : S.Nonempty) (a : ℤ → ℝ) : ℝ[X] :=
  ∑ i ∈ S, C (a i) * X ^ (i - S.min' hS).toNat

open Polynomial in
lemma genpoly_coeff (S : Finset ℤ) (hS : S.Nonempty) (a : ℤ → ℝ) (k : ℕ) :
    (genpoly S hS a).coeff k = ∑ i ∈ S, if k = (i - S.min' hS).toNat then a i else 0 := by
  simp [genpoly, finsetSum_coeff]

open Polynomial in
lemma genpoly_coeff_mem (S : Finset ℤ) (hS : S.Nonempty) (a : ℤ → ℝ) {i : ℤ} (hi : i ∈ S) :
    (genpoly S hS a).coeff (i - S.min' hS).toNat = a i := by
  rw [genpoly_coeff, sum_eq_single i]
  · simp
  · intro i' hi' hne
    simp only [ite_eq_right_iff]
    intro h
    have := S.min'_le _ hi; have := S.min'_le _ hi'
    exact absurd (by omega : i' = i) hne
  · intro h; exact absurd hi h

open Polynomial in
lemma genpoly_monic (S : Finset ℤ) (hS : S.Nonempty) (a : ℤ → ℝ) (h1 : a (S.max' hS) = 1) :
    (genpoly S hS a).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one (S.max' hS - S.min' hS).toNat
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := S.le_max' _ hi
    omega
  · rw [genpoly_coeff_mem S hS a (S.max'_mem hS), h1]

open Polynomial in
lemma genpoly_mul :
    genpoly W.S W.hS W.a * genpoly W.T W.hT W.b =
      (∑ n ∈ (W.S ×ˢ W.T).image (fun x => (x.1 - W.S.min' W.hS + (x.2 - W.T.min' W.hT)).toNat),
        (Polynomial.X ^ n : ℤ[X])).map (algebraMap ℤ ℝ) := by
  set s0 := W.S.min' W.hS; set t0 := W.T.min' W.hT
  ext k
  rw [Polynomial.map_sum, finsetSum_coeff]
  simp only [Polynomial.map_pow, map_X, coeff_X_pow]
  rw [genpoly, genpoly, sum_mul_sum]
  simp only [finsetSum_coeff]
  have hrw : ∀ i ∈ W.S, ∀ j ∈ W.T, (C (W.a i) * Polynomial.X ^ (i - s0).toNat *
      (C (W.b j) * Polynomial.X ^ (j - t0).toNat)).coeff k =
      if k = (i - s0 + (j - t0)).toNat then W.a i * W.b j else 0 := by
    intro i hi j hj
    have h1 := W.S.min'_le _ hi; have h2 := W.T.min'_le _ hj
    rw [show C (W.a i) * Polynomial.X ^ (i - s0).toNat * (C (W.b j) * Polynomial.X ^ (j - t0).toNat)
      = C (W.a i * W.b j) * Polynomial.X ^ ((i - s0).toNat + (j - t0).toNat) by
        rw [C_mul, pow_add]; ring]
    rw [coeff_C_mul_X_pow]
    congr 1
    apply propext; constructor <;> intro h <;> omega
  rw [sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => hrw i hi j hj))]
  rw [← sum_product' (f := fun i j => if k = (i - s0 + (j - t0)).toNat then W.a i * W.b j else 0)]
  rw [← sum_filter]
  by_cases hk : k ∈ (W.S ×ˢ W.T).image (fun x => (x.1 - s0 + (x.2 - t0)).toNat)
  · rw [sum_ite_eq]; simp only [hk, ite_true]
    obtain ⟨x, hx, hxk⟩ := mem_image.mp hk
    have hfil : (W.S ×ˢ W.T).filter (fun x => k = (x.1 - s0 + (x.2 - t0)).toNat) =
        reps W.S W.T (x.1 + x.2) := by
      ext y
      rw [mem_filter, mem_reps, mem_product]
      rw [mem_product] at hx
      have := W.S.min'_le _ hx.1; have := W.T.min'_le _ hx.2
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have := W.S.min'_le _ h1; have := W.T.min'_le _ h2
        refine ⟨h1, h2, ?_⟩; omega
      · rintro ⟨h1, h2, h3⟩
        have := W.S.min'_le _ h1; have := W.T.min'_le _ h2
        refine ⟨⟨h1, h2⟩, ?_⟩; omega
    rw [hfil, W.hsum x hx]
  · rw [sum_ite_eq]; simp only [hk, ite_false]
    rw [sum_eq_zero]
    intro x hx
    rw [mem_filter] at hx
    exact absurd (mem_image.mpr ⟨x, hx.1, hx.2.symm⟩) hk

open Polynomial in
lemma integral_ab :
    (∀ i ∈ W.S, IsIntegral ℤ (W.a i)) ∧ (∀ j ∈ W.T, IsIntegral ℤ (W.b j)) := by
  set H : ℤ[X] := ∑ n ∈ (W.S ×ˢ W.T).image
    (fun x => (x.1 - W.S.min' W.hS + (x.2 - W.T.min' W.hT)).toNat), (Polynomial.X ^ n : ℤ[X])
  have hf := genpoly_monic W.S W.hS W.a W.a_max.1
  have hg := genpoly_monic W.T W.hT W.b W.a_max.2
  have hmul := W.genpoly_mul
  have hHmon : H.Monic := by
    have h1 : (H.map (algebraMap ℤ ℝ)).Monic := by rw [← hmul]; exact hf.mul hg
    unfold Monic at h1 ⊢
    rw [leadingCoeff_map_of_injective (RingHom.injective_int _), algebraMap_int_eq,
      eq_intCast] at h1
    exact_mod_cast h1
  constructor
  · intro i hi
    have := isIntegral_coeff_of_dvd H _ hHmon hf ⟨_, hmul.symm⟩ (i - W.S.min' W.hS).toNat
    rwa [genpoly_coeff_mem _ _ _ hi] at this
  · intro j hj
    have := isIntegral_coeff_of_dvd H _ hHmon hg ⟨_, by rw [← hmul, mul_comm]⟩
      (j - W.T.min' W.hT).toNat
    rwa [genpoly_coeff_mem _ _ _ hj] at this

lemma int_a {i : ℤ} (hi : i ∈ W.S) : IsIntegral ℤ (W.a i) := W.integral_ab.1 i hi
lemma int_b {j : ℤ} (hj : j ∈ W.T) : IsIntegral ℤ (W.b j) := W.integral_ab.2 j hj

end Setup

lemma rat_of_integral (q : ℚ) (h : IsIntegral ℤ (q : ℝ)) : ∃ z : ℤ, (z : ℚ) = q := by
  have h' : IsIntegral ℤ q :=
    (isIntegral_algHom_iff ((Rat.castHom ℝ).toIntAlgHom) (Rat.castHom ℝ).injective).mp
      (by simpa using h)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
  exact ⟨z, by simpa using hz⟩

lemma not_integral_half : ¬ IsIntegral ℤ (1 / 2 : ℝ) := by
  intro h
  obtain ⟨z, hz⟩ := rat_of_integral (1 / 2) (by simpa using h)
  have : (2 * z : ℚ) = 1 := by rw [hz]; norm_num
  have : 2 * z = 1 := by exact_mod_cast this
  omega

lemma not_integral_quarter : ¬ IsIntegral ℤ (1 / 4 : ℝ) := by
  intro h
  obtain ⟨z, hz⟩ := rat_of_integral (1 / 4) (by simpa using h)
  have : (4 * z : ℚ) = 1 := by rw [hz]; norm_num
  have : 4 * z = 1 := by exact_mod_cast this
  omega

lemma ne_half_of_integral {x : ℝ} (h : IsIntegral ℤ x) : x ≠ 1 / 2 := by
  rintro rfl; exact not_integral_half h

lemma ne_quarter_of_integral {x : ℝ} (h : IsIntegral ℤ x) : x ≠ 1 / 4 := by
  rintro rfl; exact not_integral_quarter h

end LetacUnfairDice
