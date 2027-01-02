import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Conjectures.Erdos132RareDistances.Basic

/-!
# Two examples from the source notes

The four-point configuration with only one rare distance, and the concentric polygons whose distances between the
two convex layers have cubic energy.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-! ### Two equilateral triangles with a common edge -/

/-- The vertices of two unit equilateral triangles with a common edge. -/
def rhombus : Finset ℂ := {⟨0, 0⟩, ⟨1, 0⟩, ⟨1 / 2, √3 / 2⟩, ⟨1 / 2, -(√3 / 2)⟩}

/-- This four-point set has only one rare distance, so the order five in the question is necessary. -/
theorem card_rare_rhombus : rhombus.card = 4 ∧ (rare rhombus).card = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  have h31 : (√3 : ℝ) ≠ 1 := fun h => by rw [h] at h3; norm_num at h3
  have hd : ∀ (a b : ℂ) (r : ℝ), 0 ≤ r → (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 = r ^ 2 → dist a b = r :=
    fun a b r hr h => (pow_left_inj₀ dist_nonneg hr two_ne_zero).1 (by rw [dist_sq, h])
  set p : ℂ := ⟨0, 0⟩ with hp
  set q : ℂ := ⟨1, 0⟩ with hq
  set u : ℂ := ⟨1 / 2, √3 / 2⟩ with hu
  set v : ℂ := ⟨1 / 2, -(√3 / 2)⟩ with hv
  have d1 : dist p q = 1 := hd _ _ _ zero_le_one (by simp [hp, hq])
  have d2 : dist p u = 1 := hd _ _ _ zero_le_one (by simp only [hp, hu]; linarith)
  have d3 : dist p v = 1 := hd _ _ _ zero_le_one (by simp only [hp, hv]; linarith)
  have d4 : dist q u = 1 := hd _ _ _ zero_le_one (by simp only [hq, hu]; linarith)
  have d5 : dist q v = 1 := hd _ _ _ zero_le_one (by simp only [hq, hv]; linarith)
  have d6 : dist u v = √3 := hd _ _ _ h0.le (by simp only [hu, hv]; linarith)
  have n1 : p ≠ q := dist_pos.1 (by rw [d1]; exact one_pos)
  have n2 : p ≠ u := dist_pos.1 (by rw [d2]; exact one_pos)
  have n3 : p ≠ v := dist_pos.1 (by rw [d3]; exact one_pos)
  have n4 : q ≠ u := dist_pos.1 (by rw [d4]; exact one_pos)
  have n5 : q ≠ v := dist_pos.1 (by rw [d5]; exact one_pos)
  have n6 : u ≠ v := dist_pos.1 (by rw [d6]; exact h0)
  have hP : rhombus = {p, q, u, v} := rfl
  have hc : rhombus.card = 4 := by rw [hP]; simp [n1, n2, n3, n4, n5, n6]
  have nb : ∀ x r, nbr rhombus r x = ({p, q, u, v} : Finset ℂ).filter fun y => dist x y = r := fun _ _ => rfl
  have c1 : 2 * pairCount rhombus 1 = 10 := by
    rw [two_mul_pairCount _ one_pos, card_opairs, hP, sum_insert (by simp [n1, n2, n3]), sum_insert (by simp [n4, n5]),
      sum_pair n6, ← hP, nb, nb, nb, nb]
    simp [filter_insert, filter_singleton, d1, d2, d3, d4, d5, d6, dist_comm q p, dist_comm u p, dist_comm v p,
      dist_comm u q, dist_comm v q, dist_comm v u, h31, n1, n2, n3, n4, n5, card_pair n6]
  have c2 : 2 * pairCount rhombus √3 = 2 := by
    rw [two_mul_pairCount _ h0, card_opairs, hP, sum_insert (by simp [n1, n2, n3]), sum_insert (by simp [n4, n5]),
      sum_pair n6, ← hP, nb, nb, nb, nb]
    simp [filter_insert, filter_singleton, d1, d2, d3, d4, d5, d6, dist_comm q p, dist_comm u p, dist_comm v p,
      dist_comm u q, dist_comm v q, dist_comm v u, h31.symm, h0.ne]
  refine ⟨hc, card_eq_one.2 ⟨√3, ?_⟩⟩
  ext d
  rw [mem_singleton]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_distances.1 h1
    have : dist x y = 1 ∨ dist x y = √3 := by
      rw [hP] at hx hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hxy
        | (simp only [d1, d2, d3, d4, d5, d6, dist_comm q p, dist_comm u p, dist_comm v p, dist_comm u q,
            dist_comm v q, dist_comm v u, true_or, or_true])
    refine this.resolve_left fun h => ?_
    rw [h] at h2; omega
  · rintro rfl
    refine mem_filter.2 ⟨?_, by omega⟩
    rw [← d6]; exact dist_mem_distances (by rw [hP]; simp) (by rw [hP]; simp) n6

/-! ### Concentric aligned regular polygons -/

/-- The vertices of a regular `m`-gon of radius `r`. -/
def polygon (m : ℕ) [NeZero m] (r : ℝ) : Finset ℂ := univ.image fun a : ZMod m => (r : ℂ) * (ZMod.toCircle a : ℂ)

/-- The number of pairs in `A × B` at distance `d`. -/
def crossCount (A B : Finset ℂ) (d : ℝ) : ℕ := ((A ×ˢ B).filter fun p => dist p.1 p.2 = d).card

/-- For concentric aligned regular `m`-gons of radii `1` and `1 / 2`, the sum of the squared multiplicities of the
distances between them is at least `4 * m ^ 2 * ⌊(m - 1) / 2⌋`, which is cubic in the number of points. -/
theorem cross_layer_energy (m : ℕ) [NeZero m] : 4 * m ^ 2 * ((m - 1) / 2) ≤
    ∑ d ∈ (polygon m 1 ×ˢ polygon m (1 / 2)).image (fun p => dist p.1 p.2),
      crossCount (polygon m 1) (polygon m (1 / 2)) d ^ 2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ a s : ZMod m, dist (((1 : ℝ) : ℂ) * (ZMod.toCircle a : ℂ)) (((1 / 2 : ℝ) : ℂ) * (ZMod.toCircle (a + s) : ℂ)) ^ 2
      = 5 / 4 - (ZMod.toCircle s : ℂ).re := by
    intro a s
    have e1 : ((1 : ℝ) : ℂ) * (ZMod.toCircle a : ℂ) - ((1 / 2 : ℝ) : ℂ) * (ZMod.toCircle (a + s) : ℂ) =
        (ZMod.toCircle a : ℂ) * (1 - ((1 / 2 : ℝ) : ℂ) * (ZMod.toCircle s : ℂ)) := by
      rw [AddChar.map_add_eq_mul, Circle.coe_mul]; push_cast; ring
    have e2 : (ZMod.toCircle s : ℂ).re ^ 2 + (ZMod.toCircle s : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe (ZMod.toCircle s)
      rw [Complex.normSq_apply] at this; linarith
    rw [dist_eq_norm, e1, norm_mul, Circle.norm_coe, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linarith
  have hre : ∀ j : ℕ, (ZMod.toCircle (j : ZMod m) : ℂ).re = Real.cos (2 * Real.pi * j / m) := by
    intro j
    rw [ZMod.toCircle_natCast, show 2 * (Real.pi : ℂ) * Complex.I * j / m = ((2 * Real.pi * j / m : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hneg : ∀ s : ZMod m, (ZMod.toCircle (-s) : ℂ).re = (ZMod.toCircle s : ℂ).re := by
    intro s; rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_re]
  have inj : ∀ {a b : ZMod m} {r : ℝ}, r ≠ 0 → (r : ℂ) * (ZMod.toCircle a : ℂ) = (r : ℂ) * (ZMod.toCircle b : ℂ) → a = b :=
    fun hr h => ZMod.injective_toCircle (Circle.coe_injective (mul_left_cancel₀ (by exact_mod_cast hr) h))
  set R := Icc 1 ((m - 1) / 2) with hR
  let δ : ℕ → ℝ := fun j => dist (((1 : ℝ) : ℂ) * (ZMod.toCircle (0 : ZMod m) : ℂ)) (((1 / 2 : ℝ) : ℂ) * (ZMod.toCircle (0 + (j : ZMod m)) : ℂ))
  have hδ : ∀ j, δ j ^ 2 = 5 / 4 - Real.cos (2 * Real.pi * j / m) := fun j => by rw [← hre]; exact key 0 j
  have hδinj : Set.InjOn δ R := by
    intro i hi j hj hij
    have ang : ∀ k ∈ R, 2 * Real.pi * (k : ℝ) / m ∈ Set.Icc 0 Real.pi := fun k hk => by
      have h1 : 2 * k ≤ m := by have := (mem_Icc.1 hk).2; omega
      have h2 : (2 : ℝ) * k ≤ m := by exact_mod_cast h1
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hmR]; linarith [mul_le_mul_of_nonneg_left h2 Real.pi_pos.le]
    have h1 := hδ i
    rw [show δ i = δ j from hij, hδ j] at h1
    have h2 := Real.injOn_cos (ang j hj) (ang i hi) (by linarith)
    rw [div_left_inj' hmR.ne'] at h2
    exact_mod_cast (mul_left_cancel₀ (by positivity) h2).symm
  have hcount : ∀ j ∈ R, 2 * m ≤ crossCount (polygon m 1) (polygon m (1 / 2)) (δ j) := by
    intro j hj
    have hjne : (j : ZMod m) ≠ -(j : ZMod m) := by
      intro h
      have h1 : ((2 * j : ℕ) : ZMod m) = 0 := by push_cast; rw [two_mul]; nth_rewrite 1 [h]; exact neg_add_cancel _
      have h2 := Nat.le_of_dvd (by have := (mem_Icc.1 hj).1; omega) ((ZMod.natCast_eq_zero_iff _ _).1 h1)
      have := (mem_Icc.1 hj); omega
    have hc : ((univ : Finset (ZMod m)) ×ˢ ({(j : ZMod m), -(j : ZMod m)} : Finset (ZMod m))).card = 2 * m := by
      rw [card_product, card_pair hjne, card_univ, ZMod.card, mul_comm]
    rw [← hc]
    refine card_le_card_of_injOn (fun p => (((1 : ℝ) : ℂ) * (ZMod.toCircle p.1 : ℂ), ((1 / 2 : ℝ) : ℂ) * (ZMod.toCircle (p.1 + p.2) : ℂ))) ?_ ?_
    · rintro ⟨a, s⟩ hp
      have hs := (mem_product.1 hp).2
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem _ (mem_univ a), mem_image_of_mem _ (mem_univ (a + s))⟩, ?_⟩
      refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
      rw [hδ, key, ← hre]
      rcases mem_insert.1 hs with h | h
      · rw [show s = (j : ZMod m) from h]
      · rw [show s = -(j : ZMod m) from mem_singleton.1 h, hneg]
    · rintro ⟨a, s⟩ - ⟨b, t⟩ - h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have h3 : a = b := inj one_ne_zero h1
      have h4 : a + s = b + t := inj (by norm_num) h2
      subst h3; rw [add_left_cancel h4]
  calc 4 * m ^ 2 * ((m - 1) / 2) = ∑ j ∈ R, (2 * m) ^ 2 := by
        rw [sum_const, hR, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]; ring
    _ ≤ ∑ j ∈ R, crossCount (polygon m 1) (polygon m (1 / 2)) (δ j) ^ 2 :=
        sum_le_sum fun j hj => Nat.pow_le_pow_left (hcount j hj) 2
    _ = ∑ d ∈ R.image δ, crossCount (polygon m 1) (polygon m (1 / 2)) d ^ 2 :=
        (sum_image (f := fun d => crossCount (polygon m 1) (polygon m (1 / 2)) d ^ 2) hδinj).symm
    _ ≤ _ := by
        refine sum_le_sum_of_subset fun d hd => ?_
        obtain ⟨j, -, rfl⟩ := mem_image.1 hd
        exact mem_image.2 ⟨(_, _), mem_product.2 ⟨mem_image_of_mem _ (mem_univ 0), mem_image_of_mem _ (mem_univ (0 + (j : ZMod m)))⟩, rfl⟩

end

end Erdos132RareDistances
