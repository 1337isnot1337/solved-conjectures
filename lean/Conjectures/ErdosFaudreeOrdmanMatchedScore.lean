import Conjectures.ErdosFaudreeOrdmanListMeans

/-! The threshold used for matching, the loss in rounding a residual
group, and the list inequalities with one or two edges appended. -/

namespace ErdosFaudreeOrdmanRectangle.Matching
open Finset
open scoped Classical
noncomputable section

def c := Real.sqrt 2 - 1
def blend := 4*c - 1

theorem c_bounds : 2/5 < c ∧ c < 1/2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold c
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

theorem c_pos : 0 < c := by linarith [c_bounds.1]

theorem c_eq : c^2 + 2*c = 1 := by
  unfold c
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem blend_bounds : 0 ≤ blend ∧ 0 ≤ 1-blend := by
  unfold blend
  constructor <;> linarith [c_bounds.1,c_bounds.2]

theorem rounded_gain {a : ℝ} (ha : 0 ≤ a) :
    2*c*a - c^2 ≤ blend * gain a + (1-blend) * gain (2*a) / 4 := by
  have h := Nat.floor_le ha
  have h' := Nat.lt_floor_add_one a
  have low : 2*⌊a⌋₊ ≤ ⌊2*a⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have high : ⌊2*a⌋₊ < 2*⌊a⌋₊+2 := by
    have h₂ := Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)
    exact_mod_cast (show (⌊2*a⌋₊:ℝ) < 2*(⌊a⌋₊:ℝ)+2 by linarith)
  unfold gain blend
  rcases (show ⌊2*a⌋₊ = 2*⌊a⌋₊ ∨ ⌊2*a⌋₊ = 2*⌊a⌋₊+1 by omega) with he|he
  · rw [he]
    push_cast
    linarith only [sq_nonneg (a-(⌊a⌋₊:ℝ)-c)]
  rw [he]
  push_cast
  linarith only [sq_nonneg (1-(a-(⌊a⌋₊:ℝ))-c)]

variable {I C : Type} {S : C → Finset I} {Y : I → I → ℝ}
  {s : Finset I} {i j k l : I}

def bonus (Y : I → I → ℝ) (i j : I) := max 0 (1-8*c*(1-Y i j))

theorem bonus_nn (Y : I → I → ℝ) (i j : I) : 0 ≤ bonus Y i j := le_max_left _ _

theorem bonus_sym (h : Dual S Y) (i j : I) : bonus Y i j = bonus Y j i := by
  rw [bonus,bonus,h.sym i j]

theorem bonus_eq (hp : 0 < bonus Y i j) :
    bonus Y i j = (1+blend)*(2*Y i j-1)-blend := by
  have h : 0 < 1-8*c*(1-Y i j) := by simpa [bonus] using hp
  rw [bonus,max_eq_right h.le,blend]
  ring

theorem high (h : Dual S Y) (hp : 0 < bonus Y i j) :
    bonus Y i j ≤ excess Y i j := by
  rw [bonus_eq hp]
  exact le_trans (by nlinarith [mul_nonneg blend_bounds.1 (sub_nonneg.mpr (h.entry i j))] :
    (1+blend)*(2*Y i j-1)-blend ≤ 2*Y i j-1) (le_max_right _ _)

theorem bonus_zero (h : Dual S Y) (hn : Y i j ≤ 0) : bonus Y i j = 0 := by
  by_contra he
  have hp := lt_of_le_of_ne (bonus_nn Y i j) (Ne.symm he)
  have hu := high h hp
  rw [excess,max_eq_left (by linarith : 2*Y i j-1 ≤ 0)] at hu
  exact hp.not_ge hu

theorem neighbors (h : Dual S Y) (hj : 0 < bonus Y i j) (hk : 0 < bonus Y i k)
    (hm : meet S j k) :
    (bonus Y i j + bonus Y i k)/2 ≤ -Y j k := by
  have hj' := high h hj
  have hk' := high h hk
  have ej := hj.trans_le hj'
  have ek := hk.trans_le hk'
  rw [excess,h.sym i j] at ej
  rw [excess,h.sym i k] at ek
  have neg := h.high_pair hm ej ek
  rw [excess,h.sym j i,excess,h.sym k i] at neg
  unfold excess at hj' hk'
  rcases max_choice 0 (-Y j k) with hn|hn <;> rw [negative,hn] at neg <;> linarith

theorem triangle (h : Dual S Y) (hj : 0 < bonus Y i j) (hk : 0 < bonus Y i k)
    (hm : meet S j k) : bonus Y j k = 0 :=
  bonus_zero h (by linarith [neighbors h hj hk hm])

theorem weaker (h : Dual S Y) (i j : I) :
    Real.sqrt 2 * excess Y i j ≤ negative Y i j + Y i j + c*bonus Y i j := by
  have hv : 1-8*c*(1-Y i j) ≤ bonus Y i j := le_max_right _ _
  have hn : 0 ≤ negative Y i j := le_max_left _ _
  rcases le_total (2*Y i j-1) 0 with ht|ht
  · rw [excess,max_eq_left ht,mul_zero]
    have hl : -Y i j ≤ negative Y i j := le_max_right _ _
    linarith [mul_nonneg c_pos.le (bonus_nn Y i j)]
  have hb : 1 + 8*c^2 ≤ 2*(c+1) := by linarith [c_eq,c_bounds.1]
  rw [excess,max_eq_right ht,show Real.sqrt 2 = c+1 by unfold c; ring]
  linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (h.entry i j)),
    mul_le_mul_of_nonneg_left hv c_pos.le]

def between (W : I → I → ℝ) (i j k l : I) := W i k + W i l + W j k + W j l

private theorem two_base (h : Dual S Y) (i j : I) :
    base Y ![i,j] = 2*Y i j := by
  simp [base,Fin.sum_univ_succ]
  linarith [h.sym i j]

private theorem four_base (h : Dual S Y) (i j k l : I) :
    base Y ![i,j,k,l] = 2*Y i j + 2*Y k l + 2*between Y i j k l := by
  simp [base,Fin.sum_univ_succ,between]
  linarith [h.sym j i,h.sym k i,h.sym l i,h.sym k j,h.sym l j,h.sym l k]

variable [Fintype I] {r : I → ℝ} {d : ℝ}

def row (W : I → I → ℝ) (r : I → ℝ) (i j : I) := mass W r i + mass W r j

theorem one_edge (h : Dual S Y) (hh : Realized s Y r d) (hi : i ∈ s) (hj : j ∈ s) :
    2*Y i j + 2*row Y r i j + bilinear r Y r + d ≤ 2 := by
  have hx := hh 2 ![i,j] (by intro a; fin_cases a <;> assumption)
  rw [two_base h,show cross Y ![i,j] r = row Y r i j by
    simp [cross,row,Fin.sum_univ_succ]] at hx
  linarith

theorem two_edges (h : Dual S Y) (hh : Realized s Y r d)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hl : l ∈ s) :
    2*Y i j + 2*Y k l + 2*between Y i j k l +
      2*(row Y r i j + row Y r k l) + bilinear r Y r + d ≤ 2 := by
  have hx := hh 4 ![i,j,k,l] (by intro a; fin_cases a <;> assumption)
  rw [four_base h,show cross Y ![i,j,k,l] r = row Y r i j + row Y r k l by
    simp [cross,row,Fin.sum_univ_succ,add_assoc]] at hx
  linarith

omit [Fintype I] in
theorem four_types (h : Dual S Y) (cl : Clique S s)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hl : l ∈ s) :
    2*Y i j + 2*Y k l + 2*between Y i j k l ≤ 2 := by
  have hf (a : Fin 4) : (![i,j,k,l] a) ∈ s := by fin_cases a <;> assumption
  rw [← four_base h]
  exact h.profile _ _ fun a b _ => cl _ (hf a) _ (hf b)

end
end ErdosFaudreeOrdmanRectangle.Matching
