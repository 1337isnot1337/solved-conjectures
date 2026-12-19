import Conjectures.FastJLArrange
import Conjectures.FastJLSigns

/-! The normalized two-point Walsh transform as a real arithmetic circuit. -/
namespace FastJL
open Finset Real
noncomputable section

variable {I : Type} [Fintype I]

def twin (x : V (Bool × I)) : V (Bool × I) :=
  fun a => (√2)⁻¹ * (x (true,a.2) + sgn a.1 * x (false,a.2))

theorem twin_ops (I : Type) [Fintype I] :
    Ops (twin (I:=I)) (3 * Fintype.card (Bool × I)) := by
  have h₁ : Ops (fun x : V (Bool × I) => fun a : Bool × I => x (true,a.2)) 0 :=
    Ops.reindex _
  have h₂ : Ops (fun x : V (Bool × I) => fun a : Bool × I => sgn a.1 * x (false,a.2))
      (Fintype.card (Bool × I)) :=
    (Ops.scale (fun a : Bool × I => sgn a.1)).before (Ops.reindex fun a : Bool × I => (false,a.2))
  exact ((h₁.add h₂).thenDo (Ops.scale fun _ => (√2)⁻¹)).mono (by ring_nf; exact le_rfl)

theorem twin_adj (x y : V (Bool × I)) : ip (twin x) y = ip x (twin y) := by
  rw [ip_prod,ip_prod,Fintype.sum_bool,Fintype.sum_bool]
  simp only [ip,twin,sgn,↓reduceIte,Bool.false_eq_true,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem twin_keep (x : V (Bool × I)) : en (twin x) = en x := by
  rw [en_prod,en_prod,Fintype.sum_bool,Fintype.sum_bool]
  simp only [en,twin,sgn,↓reduceIte,Bool.false_eq_true,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow,inv_pow,sq_sqrt (by norm_num),mul_pow]
  rw [inv_pow,sq_sqrt (by norm_num)]
  ring

def butterfly (I : Type) [Fintype I] : Rotation (Bool × I) :=
  ⟨twin,twin,3 * Fintype.card (Bool × I),twin_ops I,twin_ops I,twin_adj,twin_keep,twin_keep⟩

omit [Fintype I] in
theorem twin_size (x : V (Bool × I)) (a : Bool × I) :
    √2 * |twin x a| ≤ |x (true,a.2)| + |x (false,a.2)| := by
  rw [twin,abs_mul,abs_of_pos (by positivity),← mul_assoc,mul_inv_cancel₀ (by positivity),
    one_mul]
  simpa using abs_add_le (x (true,a.2)) (sgn a.1*x (false,a.2))

end
end FastJL
