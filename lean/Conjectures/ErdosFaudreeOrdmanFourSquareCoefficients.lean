import Conjectures.ErdosFaudreeOrdmanFourSquareBoard

/-! One signed combination of the four stationarity equations must
work at all four vertices. The other multipliers are local. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

open ErdosFaudreeOrdmanRectangle.Star

abbrev Forms := Fin 4 → Form

def total (t : Ray) := t 0 + (t 1 + (t 2 + t 3))

def dotForm (t : Ray) (f : Forms) :=
  add (mul (t 0) (f 0)) (add (mul (t 1) (f 1)) (add (mul (t 2) (f 2)) (mul (t 3) (f 3))))

def res (f : Form) := sub (mul 7 f) (const 1)

def col (t : Ray) (j : Fin 4) := dotForm t (fun i => res (boardRows i j))

structure Mix where
  pos : Ray
  neg : Ray
  den : ℕ

def Mix.goal (M : Mix) (F : Forms) (j : Fin 4) :=
  add (sub (col M.pos j) (col M.neg j)) (mul M.den (F j))

def Mix.covers (M : Mix) (rate : ℕ) : Bool :=
  decide (0 < M.den ∧ (total M.pos + 9*M.den = total M.neg + rate*M.den ∨
    (rate ≠ 29 ∧ total M.pos + 9*M.den ≤ total M.neg + rate*M.den)))

variable {x : ℕ → ℝ} {f : Form} {r : ℝ} {F : Forms} {q : Vec}
    {B : Board} {U V : Vec} {p : ℝ} {v : Vec} {m : ℝ}

theorem eval_dot (t : Ray) (h : ∀ i, Eval x (F i) (q i)) :
    Eval x (dotForm t F) (weight (fun i => t i) q) := by
  simpa [weight,dotForm,Fin.sum_univ_succ] using
    (((h 0).mul (t 0)).add (((h 1).mul (t 1)).add (((h 2).mul (t 2)).add ((h 3).mul (t 3)))))

theorem eval_res (hx : x 0 = 1) (h : Eval x f r) : Eval x (res f) (7*r-1) := by
  simpa [res] using (h.mul 7).sub (Eval.const hx 1)

def column (B : Board) (t : Ray) (j : Fin 4) :=
  weight (fun i => t i) (fun i => 7*B.matrix i j - 1)

theorem col_eval (t : Ray) (j : Fin 4) :
    Eval (inputs B U V p) (col t j) (column B t j) :=
  eval_dot t fun i => eval_res rfl (board_eval i j)

theorem collapse (e : Equilibrium B v m) (t : Ray) :
    weight v (column B t) = total t * (7*m-1) := by
  have hi (i : Fin 4) : ∑ j, v j * (t i * (7*B.matrix i j - 1)) =
      (t i:ℝ) * (7*m-1) := by
    calc
      _ = ∑ j, (t i:ℝ) * (7*(B.matrix i j * v j) - v j) :=
        sum_congr rfl fun j _ => by ring
      _ = _ := by rw [← mul_sum,sum_sub_distrib,← mul_sum,← mass,e.row,e.one]
  simp only [weight,column,mul_sum]
  rw [sum_comm]
  simp only [hi,← sum_mul]
  simp [total,Fin.sum_univ_succ]

def Mix.value (M : Mix) (B : Board) (q : Vec) (j : Fin 4) :=
  column B M.pos j - column B M.neg j + M.den * q j

theorem Mix.eval (M : Mix) (h : ∀ j, Eval (inputs B U V p) (F j) (q j)) (j : Fin 4) :
    Eval (inputs B U V p) (M.goal F j) (M.value B q j) :=
  ((col_eval M.pos j).sub (col_eval M.neg j)).add ((h j).mul M.den)

theorem Mix.close (M : Mix) {rate : ℕ} (e : Equilibrium B v m) (high : rate ≠ 29 → 7*m ≤ 1)
    (hc : M.covers rate) (pay : weight v (M.value B q) ≤ 0) :
    weight v q + ((rate:ℝ)-9)*(7*m-1) ≤ 0 := by
  simp only [covers,decide_eq_true_eq] at hc
  have den : (0:ℝ) < M.den := by exact_mod_cast hc.1
  have h : weight v (M.value B q) = weight v (column B M.pos) -
      weight v (column B M.neg) + M.den * weight v q := by
    simp only [weight,value,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [h,collapse e,collapse e] at pay
  apply le_of_mul_le_mul_left _ den
  rcases hc.2 with eq|⟨ne,le⟩
  · have he : (total M.pos:ℝ) + 9*M.den = total M.neg + (rate:ℝ)*M.den := by exact_mod_cast eq
    linarith only [pay,congrArg (fun a : ℝ => a*(7*m-1)) he]
  have hl : (total M.pos:ℝ) + 9*M.den ≤ total M.neg + (rate:ℝ)*M.den := by exact_mod_cast le
  linarith only [pay,mul_le_mul_of_nonpos_right hl (sub_nonpos.mpr (high ne))]

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
