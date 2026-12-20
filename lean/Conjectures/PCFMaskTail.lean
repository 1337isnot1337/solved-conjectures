import Conjectures.PCFMaskCert
import Conjectures.PCFMaskHit

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C W : Type} [DecidableEq V] [Fintype V] [Fintype W] [Nonempty W]
    {P : V → W → Finset C} {Q J L M : ℕ} {B : Finset (Finset V)} {ε ξ : ℝ}

def overload (B : Finset (Finset V)) (P : V → W → Finset C) (T : Finset V) (ε : ℝ) :=
  packed (along B T) feet (hit P) (ε*T.card)

theorem Mask.overload_bound (p : Mask P Q J) (pos : 0 < Q)
    (small : ∀ S ∈ B, S.card ≤ L) (inc : ∀ x, (incidence B x).card ≤ M)
    (budget : (M:ℝ)*L^3 ≤ ξ*Q^2) (scale : 8*ξ*J^4 ≤ ε*log 2)
    (T : Finset V) : prob (overload B P T ε) ≤ exp (-(ε*log 2/2)*T.card) := by
  rw [show -(ε*log 2/2)*T.card = -(ε*T.card*log 2/2) by ring]
  refine packed_rare _ _ _ (fun t _ => hit_local _ _) (a:=(J^2/(Q:ℝ))^2)
    (sq_nonneg _) (fun t ht => p.rare _ (mem_full.mp (mem_filter.mp ht).1).2) ?_
  have q : 0 < (Q:ℝ) := by exact_mod_cast pos
  have c : ((along B T).card:ℝ) ≤ T.card * (M * (4*(L:ℝ)^3)) := by
    exact_mod_cast along_size small inc T
  calc
    _ ≤ T.card * (M * (4*(L:ℝ)^3)) * (J^2/(Q:ℝ))^2 :=
      mul_le_mul_of_nonneg_right c (sq_nonneg _)
    _ = 4*T.card*((M:ℝ)*L^3)*(J^2/(Q:ℝ))^2 := by ring
    _ ≤ 4*T.card*(ξ*Q^2)*(J^2/(Q:ℝ))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left budget (by positivity)) (sq_nonneg _)
    _ = T.card / (2:ℝ) * (8*ξ*J^4) := by field_simp; ring
    _ ≤ T.card / (2:ℝ) * (ε*log 2) := mul_le_mul_of_nonneg_left scale (by positivity)
    _ = _ := by ring

end
end PCF
