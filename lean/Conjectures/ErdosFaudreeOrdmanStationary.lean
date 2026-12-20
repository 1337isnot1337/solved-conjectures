import Conjectures.ErdosFaudreeOrdmanWeightedCap

/-! On the active types of a maximizing probability vector, every row
against the masses equals the full quadratic value. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset Matching
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype I] {S : C → Finset I} {Y : I → I → ℝ}
    {x : I → ℝ}

structure Stationary (Y : I → I → ℝ) (x : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ x i
  one : ∑ i, x i = 1
  row : ∀ i, mass Y x i ≤ bilinear x Y x
  active : ∀ i, 0 < x i → mass Y x i = bilinear x Y x

private theorem maximizing_row (symm : ∀ i j, Y i j = Y j i) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1)
    (best : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 → bilinear y Y y ≤ bilinear x Y x)
    (i : I) : mass Y x i ≤ bilinear x Y x := by
  by_contra! hu
  let a := mass Y x i - bilinear x Y x
  let b := Y i i - 2*mass Y x i + bilinear x Y x
  have ha : 0 < a := sub_pos.mpr hu
  let t := min 1 (a / (|b|+1))
  have ht : 0 < t := by unfold t; positivity
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr (min_le_left _ _)
  have hs : t*(|b|+1) ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let e (j : I) : ℝ := if j = i then 1 else 0
  let y := (1-t) • x + t • e
  have hn (j : I) : 0 ≤ y j := add_nonneg (mul_nonneg ht' (hx j))
    (mul_nonneg ht.le (show 0 ≤ e j by unfold e; split <;> norm_num))
  have sy : ∑ j, y j = 1 := by
    simp [y,e,sum_add_distrib,← mul_sum,sx]
  have first : bilinear e Y x = mass Y x i := by simp [bmass,e]
  have second : bilinear e Y e = Y i i := by simp [bmass,e,mass]
  have val : bilinear y Y y = bilinear x Y x + t * (2*a+t*b) := by
    simp only [y,bleft,bright,bscale,bscale',transpose symm x e,first,second]
    unfold a b
    ring
  have hi : 0 < 2*a+t*b := by
    linarith only [hs,ha,ht,mul_le_mul_of_nonneg_left (neg_abs_le b) ht.le]
  linarith only [val,mul_pos ht hi,best y hn sy]

theorem Stationary.of_symm (symm : ∀ i j, Y i j = Y j i) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    ∃ y, Stationary Y y ∧ bilinear x Y x ≤ bilinear y Y y := by
  let U := {y : I → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}
  have closed : IsClosed U := by
    have eq : U = (⋂ i, {y : I → ℝ | 0 ≤ y i}) ∩ {y : I → ℝ | ∑ i, y i = 1} := by
      ext
      simp [U]
    rw [eq]
    exact (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have sub : U ⊆ Set.Icc (0 : I → ℝ) (fun _ => 1) := by
    intro y hy
    exact ⟨hy.1,fun i => (single_le_sum (fun j _ => hy.1 j) (mem_univ i)).trans_eq hy.2⟩
  have mem : x ∈ U := ⟨hx,sx⟩
  have cont : Continuous (fun z : I → ℝ => bilinear z Y z) := by unfold bilinear; fun_prop
  obtain ⟨y,hy,best⟩ := (IsCompact.of_isClosed_subset isCompact_Icc closed sub).exists_isMaxOn
    ⟨x,mem⟩ cont.continuousOn
  have bound := maximizing_row symm hy.1 hy.2 (fun _ hn hs => best ⟨hn,hs⟩)
  refine ⟨y,⟨hy.1,hy.2,bound,?_⟩,best mem⟩
  intro i hi
  have he : ∑ j, y j * (bilinear y Y y - mass Y y j) = 0 := by
    rw [show (∑ j, y j * (bilinear y Y y - mass Y y j)) =
      (∑ j, y j)*bilinear y Y y - bilinear y Y y by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,bmass],hy.2,one_mul,sub_self]
  have hz := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hy.1 j) (sub_nonneg.mpr (bound j)))).mp he i (mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi.ne')).symm

theorem Dual.stationary (h : Dual S Y) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    ∃ y, Stationary Y y ∧ bilinear x Y x ≤ bilinear y Y y :=
  Stationary.of_symm h.sym hx sx

end
end ErdosFaudreeOrdmanRectangle
