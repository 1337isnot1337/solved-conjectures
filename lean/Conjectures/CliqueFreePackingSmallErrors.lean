import Conjectures.CliqueFreePackingPowers

/-!
# Drift and restoration errors on the common power scale

Use X^(-310) for deviations, X^(-330) for restorations and X^7660
for each error in the unnormalized board order. The target error
is X^(-300) after normalization.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace StepScale

variable {X : ℝ} {k : ℕ} {θ p Λ μ U L P H E : ℝ} (s : StepScale X k θ p Λ μ U L P H E)
include s

theorem pair_limit : PowerBound X (-380)
    (pairLimit θ (2*θ*p) Λ μ (L*U^2) (44*U^2*(2*θ*p*L)^2)) := by
  have h₁ : PowerBound X 1 44 := .constant s.base (by norm_num) (by norm_num)
  have h₂ : PowerBound X 1 12 := .constant s.base (by norm_num) (by norm_num)
  have h₃ : PowerBound X 1 36 := .constant s.base (by norm_num) (by norm_num)
  have t := s.tau_bound
  have a := t.mul (s.rate_bound.mul (s.upper_bound.pow 2))
  have c := t.mul s.load_bound
  have f := (h₁.mul (s.upper_bound.pow 2)).mul ((t.mul s.rate_bound).pow 2)
  have v := ((s.two.mul (c.pow 2)).add (h₂.mul (t.mul s.weight_bound))).add
    (h₃.mul (s.theta_bound.pow 2))
  exact ((f.add v).add ((a.add f).mul (c.add v))).raise (by decide)

theorem fee_limit : PowerBound X (-380)
    (feeLimit θ (2*θ*p) Λ (L*U^2) (17*U^2*(2*θ*p*L)^2)) := by
  have h₁ : PowerBound X 1 17 := .constant s.base (by norm_num) (by norm_num)
  have h₂ : PowerBound X 1 4 := .constant s.base (by norm_num) (by norm_num)
  have t := s.tau_bound
  have e := (h₁.mul (s.upper_bound.pow 2)).mul ((t.mul s.rate_bound).pow 2)
  have r := (e.add (s.two.mul ((t.mul s.load_bound).pow 2))).add
    (h₂.mul (s.theta_bound.pow 2))
  have c := (s.rate_bound.mul (s.upper_bound.pow 2)).add s.load_bound
  exact (r.add ((s.two.mul (s.theta_bound.pow 2)).mul
    (((t.mul c).add (s.two.mul s.theta_bound)).add r))).raise (by decide)

theorem mass_factor : PowerBound X 2 (8*U) :=
  (PowerBound.constant s.base (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).mul s.upper_bound

theorem restoration_factor : PowerBound X 6 (128*U^2*(Λ+1)+16*U*H) := by
  have h₁ : PowerBound X 1 128 := .constant s.base (by norm_num) (by norm_num)
  have h₂ : PowerBound X 1 16 := .constant s.base (by norm_num) (by norm_num)
  have h₃ : PowerBound X 1 1 := .constant s.base (by norm_num) (by norm_num)
  exact ((h₁.mul (s.upper_bound.pow 2)).mul (s.load_bound.add h₃)).add
    ((h₂.mul s.upper_bound).mul s.fee_bound)

theorem score_factor : PowerBound X 7 (scoreFactor U Λ H) :=
  s.restoration_factor.add ((s.load_bound.div (by norm_num : (1:ℝ) ≤ 8)).mul s.mass_factor)

theorem room : Room θ (2*θ*p) Λ μ U L H (L*U^2) (X^(-310:ℤ)) (X^(-330:ℤ)) E := by
  have r := PowerBound.exact_pow s.base (-310)
  have u := PowerBound.exact_pow s.base (-330)
  have m := s.two.mul (s.theta_bound.pow 2)
  have h₁ := (s.two.mul s.load_bound).mul s.pair_limit
  have h₂ := (s.two.mul s.fee_limit).add (m.mul (s.two.mul s.fee_bound))
  have h₃ := (s.load_bound.div (by norm_num : (1:ℝ) ≤ 8)).mul (m.mul s.two)
  refine ⟨((m.mul s.two).add (r.add (s.mass_factor.mul u))).lower s.error.ge (by decide),?_⟩
  exact (((h₁.add h₂).add h₃).add (r.add (s.restoration_factor.mul u))).lower s.error.ge (by decide)

theorem theta_small : θ ≤ 1/6 := (s.theta_bound.fraction (by decide)).trans (by norm_num)

theorem order_budget {c : ℕ} (hc : c ≤ k) :
    c*θ^2 + X^(7660:ℤ) + X^(7660:ℤ) ≤ E*(k*(p*(1-θ))) := by
  have count := PowerBound.exact_pow s.base 7660
  have h : X^(-1:ℤ) ≤ 1-θ := by
    linarith only [s.theta_small,(PowerBound.exact_pow s.base (-1)).fraction (by decide)]
  have lo := lower_mul s.base s.error.ge
    (lower_mul s.base s.k_lo (lower_mul s.base s.lower h))
  exact ((((s.line_bound hc).mul (s.theta_bound.pow 2)).add count).add count).lower lo (by decide)

theorem order_reject {c : ℕ} (hc : c ≤ k) :
    (2*θ+2*θ*p*Λ)*(c*θ) ≤ X^(7660:ℤ)/32 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 32)]
  have h : PowerBound X 1 32 := .constant s.base (by norm_num) (by norm_num)
  exact ((s.rivals_bound.mul ((s.line_bound hc).mul s.theta_bound)).mul h).lower le_rfl (by decide)

theorem restoration_small : (2*θ+2*θ*p*Λ)*(2*θ*(2+2*Λ)) ≤ X^(-330:ℤ)/32 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 32)]
  have h : PowerBound X 1 32 := .constant s.base (by norm_num) (by norm_num)
  have w := (s.two.mul s.theta_bound).mul (s.two.add (s.two.mul s.load_bound))
  exact ((s.rivals_bound.mul w).mul h).lower le_rfl (by decide)

theorem test_bounds {c : ℕ} (hc : c ≤ k)
    (boxes : (c:ℝ)^2 * rectangleRate E P U μ (2*θ*p*L+2*θ*p*Λ) ≤ 1) :
    TestBounds c k k θ (2*θ*p) p Λ μ U L P H (X^(-310:ℤ)) (X^(-330:ℤ)) (X^(5990:ℤ))
      E (X^(7660:ℤ)) (X^(7660:ℤ)) 1 := by
  have hx := s.pos
  have hk := lt_of_lt_of_le (by positivity : 0 < X^(7998:ℤ)) s.k_lo
  have h₁ : PowerBound X 1 4 := .constant s.base (by norm_num) (by norm_num)
  have cap := s.weight_bound.mul (s.p_bound.add h₁)
  have a := PowerBound.exact_pow s.base 5990
  have hE : 0 < E := by rw [s.error]; positivity
  refine ⟨hk,s.fee,s.log_le,by positivity,by positivity,s.restoration_small,a.nonneg,
    (a.mul cap).unit (by decide),(a.mul (s.rivals_bound.mul cap)).unit (by decide),
    hE,boxes,by exact_mod_cast hk,by positivity,by positivity,s.order_budget hc,s.order_reject hc,
    zero_le_one,le_rfl,?_⟩
  rw [one_mul]
  exact s.rivals_bound.unit (by decide)

end StepScale

end
end CliqueFreePacking.Drift
