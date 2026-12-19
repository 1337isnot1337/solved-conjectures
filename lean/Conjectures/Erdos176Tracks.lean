import Conjectures.Erdos176Readout

/-!
A progression of grid indices has a three-column description with
coefficients 1, position, and carry. Counting its coordinate records
requires only three parameters per coordinate.
-/

namespace E176.Grid
open Finset Module
open scoped Classical
noncomputable section

variable {B D m : ℕ} (w : Coeff m) (a : Input → ℤ) (θ : Fin D → ℝ)

def lineVal (B : ℕ) (i : Fin m) (j : ℕ) (r : Fin D) :=
  ∑ k, (w i k:ℝ) * yval B θ (a k) j r

theorem along (i : Fin m) (j : ℕ) (r : Fin D) :
    yval B θ (value w a i) j r = Int.fract (lineVal w a θ B i j r) := by
  have h : Rel (lineVal w a θ B i j r) ((B:ℝ)^j * (θ r * value w a i)) := by
    unfold lineVal yval value
    push_cast
    rw [mul_sum,mul_sum]
    refine Rel.sum univ fun k => ?_
    refine ((relFrac _).nmul (w i k)).trans ?_
    ring_nf
    exact Rel.refl _
  exact h.frac.symm

theorem higher (B : ℕ) (i : Fin m) (j E : ℕ) (h : j ≤ E) (r : Fin D) :
    Rel ((B:ℝ)^(E-j)*lineVal w a θ B i j r) (lineVal w a θ B i E r) := by
  unfold lineVal
  rw [mul_sum]
  apply Rel.sum
  intro k
  rw [mul_left_comm]
  exact (scale B θ (a k) j E h r).nmul (w i k)

theorem line_bounds (hb : 10 ≤ B) (hw : Fits w) (i : Fin m) (j : ℕ) (r : Fin D) :
    0 ≤ lineVal w a θ B i j r ∧ lineVal w a θ B i j r ≤ (size B m:ℝ) := by
  constructor
  · exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (Int.fract_nonneg _)
  calc
    _ ≤ ∑ _ : Input, ((m:ℝ)+1) := by
      refine sum_le_sum fun k _ => ?_
      refine (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ w i k)
        (Int.fract_lt_one _).le).trans ?_
      exact_mod_cast hw i k
    _ = 3 * ((m:ℝ)+1) := by simp [Input]; ring
    _ ≤ size B m := by exact_mod_cast (size_basic hb m).2.2

def trace (B : ℕ) : Track m D := fun p => readout B (lineVal w a θ B p.1 p.2.1.val p.2.2)

theorem track_list (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B) (hw : Fits w) :
    ∃ W : Finset (Track m D), W.card ≤ budget (size B m) D ∧ ∀ a, trace w a θ B ∈ W := by
  let N := size B m
  let l := fun p : Entry m D => (∑ k : Input,
    (w p.1 k:ℝ) • LinearMap.proj (k,p.2) : Dual ℝ (Input × Coord D → ℝ))
  let v := fun (a : Input → ℤ) (p : Input × Coord D) => yval B θ (a p.1) p.2.1.val p.2.2
  have e (a : Input → ℤ) (p : Entry m D) :
      l p (v a) = lineVal w a θ B p.1 p.2.1.val p.2.2 := by
    simp only [l,v,lineVal,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  obtain ⟨hn,hb',hm⟩ := size_basic hb m
  have hd' : D ≤ N := hdb.trans hb'
  have hm' : m ≤ N := by unfold N; omega
  have hn' : Fintype.card (Entry m D) ≤ 2 * size B m ^ 3 := by
    simp only [Entry,Coord,Fintype.card_prod,Fintype.card_fin]
    calc
      _ ≤ N * (N*N) := by gcongr
      _ = N^3 := by ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
  have hr : Fintype.card (Input × Coord D) ≤ 10*D^2 := by
    simp only [Input,Coord,Fintype.card_prod,Fintype.card_fin,sq]
    exact Nat.mul_le_mul_right _ (by decide)
  obtain ⟨W,h₁,h₂⟩ := coarse hb hd hn' hr l
  refine ⟨W,h₁,fun a => ?_⟩
  have h₃ (p : Entry m D) : |l p (v a)| ≤ (K (size B m):ℝ) := by
    rw [e,abs_of_nonneg (line_bounds w a θ hb hw p.1 p.2.1.val p.2.2).1]
    refine (line_bounds w a θ hb hw p.1 p.2.1.val p.2.2).2.trans ?_
    have hN : size B m ≤ size B m ^ 3 := Nat.le_self_pow (by decide) _
    exact_mod_cast (show size B m ≤ K (size B m) by unfold K; omega)
  have hh := h₂ (v a) h₃
  simp only [e] at hh
  exact hh

end
end E176.Grid
