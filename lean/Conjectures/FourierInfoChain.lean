import Conjectures.FourierInfoKernel

/-! Chain rule against a product reference. -/

namespace FourierDim.Info
open Finset Real
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

def joint (p : X → ℝ) (t : X → Y → ℝ) (z : X × Y) := p z.1 * t z.1 z.2

variable {p b : X → ℝ} {t : X → Y → ℝ} {q : Y → ℝ}

theorem joint_law (hp : Law p) (ht : ∀ i, Law (t i)) : Law (joint p t) := by
  refine ⟨fun z => mul_nonneg (hp.nn _) ((ht _).nn _), ?_⟩
  simp only [Fintype.sum_prod_type, joint, ← mul_sum, fun i => (ht i).mass, mul_one, hp.mass]

private theorem joint_term {a b u v : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (h : 0 < a → 0 < b) (hv : 0 < v) :
    a*u*log (a*u/(b*v)) = a*log (a/b)*u + a*(u*log (u/v)) := by
  rcases ha.eq_or_lt with z|x
  · simp [← z]
  rcases hu.eq_or_lt with z|y
  · simp [← z]
  rw [log_div (mul_pos x y).ne' (mul_pos (h x) hv).ne', log_mul x.ne' y.ne',
    log_mul (h x).ne' hv.ne', log_div x.ne' (h x).ne', log_div y.ne' hv.ne']
  ring

theorem kl_joint (hp : Law p) (ht : ∀ i, Law (t i)) (hb : AC p b)
    (hq : ∀ j, 0 < q j) :
    KL (joint p t) (joint b (fun _ => q)) =
      KL p b + ∑ i, p i * KL (t i) q := by
  unfold KL
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ j, (p i * log (p i / b i) * t i j +
        p i * (t i j * log (t i j / q j))) :=
      sum_congr rfl fun j _ => joint_term (hp.nn i) ((ht i).nn j) (hb i) (hq j)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, (ht i).mass, mul_one, ← mul_sum]

end
end FourierDim.Info
