import Conjectures.ABSSRowsMoment
import Conjectures.ABSSDrawPerm

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {g : V → V} {R : V → V → Prop} {b d K : ℝ} {x y z : V}
    {C : Type} {I : Finset C} {w : V → C → ℝ} {e : C → C → ℝ}

open Real

omit [Fintype V] [DecidableEq V] in
theorem exponent_bound {S : Finset V} (p : 1 ≤ K) (h : b ≤ vol S) :
    exp (-(1/1000:ℝ)^2*S.card/(8*(K^2)^2)) ≤ tiny b K := by
  have kp : 0 < K := by linarith
  apply exp_le_exp.mpr
  have eq : -(1/1000:ℝ)^2*S.card/(8*(K^2)^2) = -(vol S/(8000000*K^4)) := by
    unfold vol
    ring
  rw [eq]
  exact neg_le_neg (div_le_div_of_nonneg_right h (by positivity))

theorem column_price (l : Layout g b) (a : Input I w e K) :
    Priced (4*b) ((Fintype.card V:ℝ)^2*tiny b K)
      (fun σ => ∀ z ∈ names g, ∀ i ∈ I, column w ((tile g z).image σ) i) := by
  refine moment_price l I (column w) (K:=K) ?_ ?_
  · rw [vol,a.size,sq]
  intro z m i u
  have hk := a.k1
  have bounds (x : V) : 0 ≤ w x i ∧ w x i ≤ K^2 :=
    ⟨(a.bounds _ _ u).1,(a.bounds _ _ u).2.trans (by nlinarith)⟩
  let E := univ.filter (fun σ : Perm V =>
    (∑ x ∈ tile g z, w (σ x) i) < (98/100-1/1000)* (tile g z).card)
  have small : vol E ≤ tiny b K * Fintype.card (Perm V) :=
    (Draw.mean_perm_lower (tile g z) (fun x => w x i) (K:=K^2) (μ:=98/100)
      (ε:=1/1000) (by nlinarith) (by norm_num) (by norm_num) bounds (a.col i u)).trans
      (mul_le_mul_of_nonneg_right (exponent_bound hk (l.low z m)) (Nat.cast_nonneg _))
  refine (vol_mono ?_).trans small
  intro σ h
  have bad : (∑ x ∈ (tile g z).image σ, w x i) < 9/10 * vol ((tile g z).image σ) :=
    lt_of_not_ge (mem_filter.mp h).2
  rw [sum_image σ.injective.injOn,vol,card_image_of_injective _ σ.injective] at bad
  exact mem_filter.mpr ⟨mem_univ _,bad.trans_le (mul_le_mul_of_nonneg_right (by norm_num)
    (Nat.cast_nonneg _))⟩

theorem correlation_price (l : Layout g b) (a : Input I w e K) :
    Priced (4*b) ((Fintype.card V:ℝ)^3*tiny b K)
      (fun σ => ∀ z ∈ names g, ∀ i ∈ I ×ˢ I, correlation w e ((tile g z).image σ) i) := by
  refine moment_price l (I ×ˢ I) (correlation w e) (K:=K) ?_ ?_
  · rw [vol,card_product,a.size,Nat.cast_mul]
    exact le_of_eq (by ring)
  intro z m p u
  obtain ⟨i,j⟩ := mem_product.mp u
  have hk := a.k1
  have bounds (x : V) : 0 ≤ w x p.1*w x p.2 ∧ w x p.1*w x p.2 ≤ K^2 := by
    obtain ⟨f,h⟩ := a.bounds x _ i
    obtain ⟨v,g⟩ := a.bounds x _ j
    exact ⟨mul_nonneg f v,(mul_le_mul h g v (by linarith)).trans_eq (sq _).symm⟩
  have h := Draw.mean_perm_upper (tile g z) (fun x => w x p.1*w x p.2) (K:=K^2)
    (μ:=1+e p.1 p.2) (ε:=1/1000) (by nlinarith) (by norm_num) (by norm_num) bounds
    ((a.pair _ i _ j).trans_eq (mul_comm _ _))
  refine le_trans (vol_mono ?_) (h.trans (mul_le_mul_of_nonneg_right
    (exponent_bound hk (l.low z m)) (Nat.cast_nonneg _)))
  intro σ h
  have fail' := (mem_filter.mp h).2
  unfold correlation at fail'
  rw [sum_image σ.injective.injOn,vol,card_image_of_injective _ σ.injective,mul_comm] at fail'
  exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fail'⟩
end
end ABSS.Rows
