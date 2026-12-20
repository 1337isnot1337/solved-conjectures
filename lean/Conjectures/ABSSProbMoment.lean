import Conjectures.ABSSProbCond
import Conjectures.ABSSProbPoint

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] {p : V → S → ℝ}
variable {D : V → S → ℝ} {f : (V → S) → ℝ} {b v t : ℝ}

private theorem expose (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1)
    (h : Envelope D f) (cap : ∀ z s, D z s ≤ b) (small : |t| * b ≤ 1) (a : V) :
    avg (law p) (fun ω => exp (t * f ω)) ≤
      exp (t^2 * b * avg (p a) (D a)) * avg (law p) (fun ω => exp (t * smooth p a f ω)) := by
  rw [← avg_smooth hs a (fun ω => exp (t * f ω)),← avg_mul]
  refine avg_mono (law_nonneg hp) fun ω => ?_
  refine avg_exp (f:=fun s => f (Function.update ω a s)) (hp a) (hs a) ?_ (cap a) small
  intro i j
  simpa only [Function.update_self] using
    h a (Function.update ω a i) (Function.update ω a j)
      (fun z hz => by simp [Function.update_of_ne hz])

private theorem local_moment (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1)
    (h : Envelope D f) (cap : ∀ z s, D z s ≤ b) (small : |t| * b ≤ 1)
    (T : Finset V) (locality : ∀ x y, (∀ a ∈ T, x a = y a) → f x = f y) :
    avg (law p) (fun ω => exp (t * f ω)) ≤
      exp (t * avg (law p) f + t^2 * b * ∑ z ∈ T, avg (p z) (D z)) := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨ω⟩ := nonempty_of_sum_one (law_sum hs)
    have e : f = fun _ => f ω := funext fun _ => locality _ _ (by simp)
    rw [e]
    simp only [avg_const (law_sum hs),sum_empty,mul_zero,add_zero,le_refl]
  | @insert a T ha ih =>
    have local' (x y : V → S) (eq : ∀ i ∈ T, x i = y i) :
        smooth p a f x = smooth p a f y := by
      unfold smooth
      refine congrArg (avg (p a)) (funext fun s => locality _ _ fun i hi => ?_)
      by_cases e : i = a
      · simp [e]
      simp [Function.update_of_ne e,eq i ((mem_insert.mp hi).resolve_left e)]
    refine (expose hp hs h cap small a).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih (h.smooth hp hs a) local') (exp_pos _).le).trans ?_
    rw [← exp_add,avg_smooth hs,sum_insert ha]
    exact le_of_eq (congrArg exp (by ring))

theorem Envelope.moment (h : Envelope D f)
    (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1)
    (cap : ∀ z s, D z s ≤ b) (charge : (∑ z, avg (p z) (D z)) ≤ v)
    (hb : 0 ≤ b) (small : |t| * b ≤ 1) :
    avg (law p) (fun ω => exp (t * f ω)) ≤ exp (t * avg (law p) f + t^2 * b * v) := by
  refine (local_moment hp hs h cap small univ (fun x y eq =>
    congrArg f (funext fun i => eq i (mem_univ _)))).trans ?_
  exact exp_le_exp.mpr (by gcongr)

end
end ABSS
