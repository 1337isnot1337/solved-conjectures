import Conjectures.SpanningCubeSelect

/-! # The random first permutation

The samples chosen for the words around a position restrict its labels. The
resulting lists satisfy the conditions for a random placement, whose values
are nearly independent in the sense needed for the comparison.

This follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 7.
-/

noncomputable section
open scoped Classical
open Finset Real

namespace SpanningCube

variable {n D L K Q : ℕ} {η : ℝ} {I : Type} [Fintype I]

/-- Labels that see every sample chosen around a position. -/
def lists (X : Design n D L I) (R : W n → W n → Prop) (V : I → W n) (x : W n) : Finset (W n) :=
  {a | ∀ o, ∀ u ∈ X.F (X.height R V (ngb x o)) (ngb x o), R a (V u)}

lemma dist_two (y : W n) (o o' : Option (Fin n)) : hammingDist y (ngb (ngb y o) o') ≤ 2 := by
  have a := hammingDist_triangle y (ngb y o) (ngb (ngb y o) o')
  have b := dist_ngb y o
  have c := dist_ngb (ngb y o) o'
  omega

private def common (X : Design n D L I) (R : W n → W n → Prop) (V : I → W n) (y : W n) :
    Finset (W n) := {a | ∀ u ∈ X.J (X.height R V y) y, R a (V u)}

variable {X : Design n D L I} {R : W n → W n → Prop} {V : I → W n}

private lemma common_sub (y : W n) (o : Option (Fin n)) :
    common X R V y ⊆ lists X R V (ngb y o) := by
  intro a ha
  refine mem_filter.mpr ⟨mem_univ _, fun o' u hu => (mem_filter.mp ha).2 u ?_⟩
  have h := dist_two y o o'
  exact X.mem_J h (X.height_lip R V (by rwa [hammingDist_comm])) (X.height_lip R V h) hu

section
variable (B : Big n D L K Q η) (hR : ∀ b, (#{a | ¬R a b} : ℝ) ≤ η * 2 ^ n)
include B

private lemma eps : 1 / (D : ℝ) ^ 2 ≤ 1 / 1000 := by
  have D1 := B.D1
  refine one_div_le_one_div_of_le (by norm_num) ?_
  nlinarith

include hR

private lemma common_low {y : W n} (hy : X.height R V y ≤ 1) :
    (1 - 1 / (D : ℝ) ^ 2) * 2 ^ n ≤ #(common X R V y) := by
  have D1 := B.D1
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have sub : (univ : Finset (W n)) ⊆ common X R V y ∪
      (X.J (X.height R V y) y).biUnion fun u => {a | ¬R a (V u)} := by
    intro a _
    by_cases ha : ∀ u ∈ X.J (X.height R V y) y, R a (V u)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ha⟩)
    · push Not at ha
      obtain ⟨u, hu, h⟩ := ha
      exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  have c1 : ((#(univ : Finset (W n)) : ℕ) : ℝ) ≤ #(common X R V y) +
      ∑ u ∈ X.J (X.height R V y) y, (#{a | ¬R a (V u)} : ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (add_le_add le_rfl card_biUnion_le))
  have c2 : ∑ u ∈ X.J (X.height R V y) y, (#{a | ¬R a (V u)} : ℝ) ≤ (D : ℝ) ^ 8 * (η * 2 ^ n) := by
    refine (sum_le_card_nsmul _ _ _ fun u _ => hR (V u)).trans ?_
    rw [nsmul_eq_mul]
    have := B.η0
    gcongr
    exact_mod_cast (X.J_card _ y).trans (Nat.pow_le_pow_right (by have := B.hD; omega) (by omega))
  have c3 : ((#(univ : Finset (W n)) : ℕ) : ℝ) = 2 ^ n := by simp
  have c4 := B.hη
  have c5 : 1 / (8 * (D : ℝ) ^ 2) ≤ 1 / D ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (D : ℝ)])
  rw [c3] at c1
  have c6 : (D : ℝ) ^ 8 * η * 2 ^ n ≤ 1 / D ^ 2 * 2 ^ n := by gcongr; linarith
  linarith

private lemma common_card (hC : X.Calm R V) (y : W n) :
    exp (-(D : ℝ) ^ X.height R V y) * 2 ^ n ≤ #(common X R V y) := by
  have D1 := B.D1
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  by_cases hy : X.height R V y ≤ 1
  · refine le_trans ?_ (common_low B hR hy)
    gcongr
    have a : (1 : ℝ) ≤ D ^ X.height R V y := one_le_pow₀ (by linarith)
    have b : exp (-(D : ℝ) ^ X.height R V y) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
    have c : exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])
    linarith [eps B]
  · have top := xi_top (n := n) B.hD B.hL' (by have := B.hn; have := B.hD; nlinarith)
    have := X.height_not_fails hC top y
    simp only [Design.Fails, not_and, Thin, not_lt] at this
    refine (this (by omega)).trans ?_
    exact_mod_cast card_le_card fun a ha => by
      simpa only [common, mem_filter, mem_univ, true_and, mem_coe] using ha

/-- The random first permutation and its bounds. -/
theorem exists_first (hC : X.Calm R V)
    (hex : ∀ j ≤ 1, ∀ a, (#{x | ∃ u ∈ X.J 0 x, X.lev u = j ∧ ¬R a (V u)} : ℝ) ≤
      1 / (2 * (D : ℝ) ^ 2) * 2 ^ n) :
    ∃ (w : Equiv.Perm (W n) → ℝ) (r : W n → ℝ) (S : Finset (W n)), Weight w ∧ (∀ x, 0 ≤ r x) ∧
      (∀ σ, 0 < w σ → ∀ y, ∀ u ∈ X.F (X.height R V y) y, V u ∈ row R σ y) ∧
      (∀ (T : Finset (W n)) (A : Equiv.Perm (W n) → Prop) (x a : W n),
        (#T : ℝ) ≤ 1 / (D : ℝ) ^ 2 * 2 ^ n → Reads T A → x ∉ S → x ∉ T →
        (1 - 4 * (1 / (D : ℝ) ^ 2)) * 2 ^ n * Pr w (fun σ => A σ ∧ σ x = a) ≤ Pr w A) ∧
      (∀ (T : Finset (W n)) (φ : W n → W n), (#T : ℝ) ≤ 1 / (D : ℝ) ^ 2 * 2 ^ n →
        Pr w (fun σ => ∀ x ∈ T, σ x = φ x) ≤ ∏ x ∈ T, r x) ∧
      (∀ y, ∏ o, (2 ^ n * r (ngb y o)) ≤ gam n D (X.height R V y)) ∧
      ∀ y, X.height R V y = 0 → ∀ o, ngb y o ∉ S := by
  have D1 := B.D1
  have n1 := B.n_big
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have he := eps B
  set e : ℝ := 1 / (D : ℝ) ^ 2 with hed
  have e0 : 0 < e := by positivity
  let h := X.height R V
  let A := lists X R V
  let S : Finset (W n) := {x | ∀ o, 1 ≤ h (ngb x o)}
  have hS0 (y : W n) (hy : h y = 0) (o : Option (Fin n)) : ngb y o ∉ S := fun hx => by
    have := (mem_filter.mp hx).2 o
    rw [ngb_ngb] at this; omega
  have out {x : W n} (hx : x ∉ S) : ∃ o, h (ngb x o) = 0 := by
    by_contra hn
    push Not at hn
    exact hx (mem_filter.mpr ⟨mem_univ _, fun o => Nat.one_le_iff_ne_zero.mpr (hn o)⟩)
  have cA (y : W n) (o) : (#(common X R V y) : ℝ) ≤ #(A (ngb y o)) := by
    exact_mod_cast card_le_card (common_sub y o)
  have h1 : ∀ x ∉ S, (1 - e) * 2 ^ n ≤ #(A x) := by
    intro x hx
    obtain ⟨o, ho⟩ := out hx
    have := (common_low B hR (show X.height R V (ngb x o) ≤ 1 by
      change h _ ≤ 1; omega)).trans (cA _ o)
    rwa [ngb_ngb] at this
  have h2 : ∀ a, (#{x | x ∉ S ∧ a ∉ A x} : ℝ) ≤ e * 2 ^ n := by
    intro a
    have sub : ({x | x ∉ S ∧ a ∉ A x} : Finset (W n)) ⊆
        ({x | ∃ u ∈ X.J 0 x, X.lev u = 0 ∧ ¬R a (V u)} : Finset (W n)) ∪
        ({x | ∃ u ∈ X.J 0 x, X.lev u = 1 ∧ ¬R a (V u)} : Finset (W n)) := by
      intro x hx
      obtain ⟨hx, ha⟩ := (mem_filter.mp hx).2
      obtain ⟨o, ho⟩ := out hx
      simp only [A, lists, mem_filter, mem_univ, true_and, not_forall] at ha
      obtain ⟨o', u, hu, hRu⟩ := ha
      have d : hammingDist (ngb x o') (ngb x o) ≤ 2 := by
        have a := hammingDist_triangle (ngb x o') x (ngb x o)
        rw [hammingDist_comm (ngb x o') x] at a
        have := dist_ngb x o; have := dist_ngb x o'; omega
      have hh : h (ngb x o') ≤ 1 := by
        have := X.height_lip R V d
        change h _ ≤ h _ + 1 at this; omega
      have mem : u ∈ X.J 0 x := X.mem_J ((dist_ngb x o').trans (by norm_num)) hh (Nat.zero_le _) hu
      have lev := X.lev_F _ _ u hu
      change X.lev u = h _ at lev
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hh with e | e
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, u, mem, lev.trans e, hRu⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, u, mem, lev.trans e, hRu⟩)
    have c : (#{x | x ∉ S ∧ a ∉ A x} : ℝ) ≤ #{x | ∃ u ∈ X.J 0 x, X.lev u = 0 ∧ ¬R a (V u)} +
        #{x | ∃ u ∈ X.J 0 x, X.lev u = 1 ∧ ¬R a (V u)} := by
      exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
    refine c.trans ((add_le_add (hex 0 (by norm_num) a) (hex 1 le_rfl a)).trans_eq ?_)
    rw [hed]; field_simp; norm_num
  have h3 : (#S : ℝ) ≤ e * 2 ^ n := by
    have a : (#S : ℝ) ≤ #{y | 1 ≤ h y} := by
      exact Nat.cast_le.mpr (card_le_card fun x hx =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2 none⟩)
    refine a.trans ((X.height_count B.hD hC le_rfl).trans ?_)
    gcongr
    rw [tau, exp_neg, ← one_div, hed, pow_one]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have b : (D : ℝ) ≤ exp D := by linarith [add_one_le_exp (D : ℝ)]
    calc (D : ℝ) ^ 2 ≤ exp D ^ 2 := by gcongr
      _ = exp (2 * D) := by rw [← exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hS : ∀ x ∈ S, 2 * #{z ∈ S | #(A z) ≤ #(A x)} ≤ #(A x) := by
    intro x hx
    obtain ⟨z, hz, hmin⟩ := exists_min_image {z ∈ S | #(A z) ≤ #(A x)} h
      ⟨x, mem_filter.mpr ⟨hx, le_rfl⟩⟩
    obtain ⟨hzS, hzx⟩ := mem_filter.mp hz
    have i1 : 1 ≤ h z := (mem_filter.mp hzS).2 none
    have a : (#{z ∈ S | #(A z) ≤ #(A x)} : ℝ) ≤ tau D (h z) * 2 ^ n := by
      refine le_trans ?_ (X.height_count B.hD hC i1)
      exact_mod_cast card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _, hmin y hy⟩
    have b : exp (-(D : ℝ) ^ h z) * 2 ^ n ≤ #(A z) := (common_card B hR hC z).trans (cA z none)
    have t1 : (1 : ℝ) ≤ D ^ h z := one_le_pow₀ (by linarith)
    have c : 2 * tau D (h z) ≤ exp (-(D : ℝ) ^ h z) := by
      have e2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      refine (mul_le_mul_of_nonneg_right e2 (exp_pos _).le).trans ?_
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have d : (2 * #{z ∈ S | #(A z) ≤ #(A x)} : ℝ) ≤ #(A z) := by
      calc _ ≤ 2 * (tau D (h z) * 2 ^ n) := by gcongr
        _ = 2 * tau D (h z) * 2 ^ n := by ring
        _ ≤ exp (-(D : ℝ) ^ h z) * 2 ^ n := by gcongr
        _ ≤ _ := b
    exact (by exact_mod_cast d : 2 * #{z ∈ S | #(A z) ≤ #(A x)} ≤ #(A z)).trans hzx
  obtain ⟨w, hw, hl, hsw, hj⟩ := exists_placement h1 h2 h3 (by linarith) hS
  let r (x : W n) : ℝ := if x ∈ S then 2 / (#(A x) : ℝ) else ((1 - 4 * e) * 2 ^ n)⁻¹
  have p4 : 0 < 1 - 4 * e := by linarith
  have r0 (x) : 0 ≤ r x := by simp only [r]; split_ifs <;> positivity
  have rout {x} (hx : x ∉ S) : 2 ^ n * r x ≤ exp (8 * e) := by
    simp only [r, hx, ite_false]
    rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ m0.ne', mul_one,
      inv_le_iff_one_le_mul₀ p4]
    have := add_one_le_exp (8 * e)
    nlinarith
  refine ⟨w, r, S, hw, r0, fun σ hσ y u hu => mem_filter.mpr ⟨mem_univ _, fun o => ?_⟩, hsw, hj,
    fun y => ?_, hS0⟩
  · have := (mem_filter.mp (hl σ hσ (ngb y o))).2 o
    rw [ngb_ngb] at this
    exact this u hu
  · have cn : (#(univ : Finset (Option (Fin n))) : ℕ) = n + 1 := by simp
    by_cases hy : h y = 0
    · change _ ≤ gam n D (h y)
      rw [hy, gam, ite_eq_left rfl]
      calc
        _ ≤ ∏ _o : Option (Fin n), exp (8 * e) :=
          prod_mono (fun o _ => mul_nonneg m0.le (r0 _)) fun o _ => rout (hS0 y hy o)
        _ = exp ((n + 1) * (8 * e)) := by
          rw [prod_const, cn, ← exp_nat_mul]; push_cast; rfl
        _ ≤ _ := by
          refine exp_le_exp.mpr ?_
          rw [hed, ← mul_div_assoc, mul_one, ← mul_div_assoc, div_le_div_iff₀ (by positivity)
            (by linarith)]
          calc ((n : ℝ) + 1) * 8 * D ≤ 2 * n * 8 * D := by gcongr; linarith
            _ = n * (16 * D) := by ring
            _ ≤ n * (D * D) := by gcongr; linarith
            _ = _ := by ring
    · change _ ≤ gam n D (h y)
      rw [gam, ite_eq_right hy]
      set t := (D : ℝ) ^ h y
      have t1 : (1 : ℝ) ≤ t := one_le_pow₀ (by linarith)
      calc
        _ ≤ ∏ _o : Option (Fin n), exp (2 * t) := by
          refine prod_mono (fun o _ => mul_nonneg m0.le (r0 _)) fun o _ => ?_
          by_cases hx : ngb y o ∈ S
          · have b : exp (-t) * 2 ^ n ≤ #(A (ngb y o)) := (common_card B hR hC y).trans (cA y o)
            have b0 : (0 : ℝ) < #(A (ngb y o)) := (mul_pos (exp_pos _) m0).trans_le b
            simp only [r, hx, ite_true]
            rw [← mul_div_assoc, div_le_iff₀ b0]
            have e2 : (2 : ℝ) ≤ exp t := by linarith [add_one_le_exp t]
            calc
              _ ≤ exp t * 2 ^ n := by rw [mul_comm]; gcongr
              _ = exp (2 * t) * (exp (-t) * 2 ^ n) := by
                rw [← mul_assoc, ← exp_add]; congr 2; ring
              _ ≤ _ := by gcongr
          · exact (rout hx).trans (exp_le_exp.mpr (by linarith))
        _ = exp ((n + 1) * (2 * t)) := by
          rw [prod_const, cn, ← exp_nat_mul]; push_cast; rfl
        _ ≤ _ := exp_le_exp.mpr (by nlinarith)

end
end SpanningCube
