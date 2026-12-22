import Conjectures.GrinshpanMain
import Mathlib.RingTheory.PowerSeries.Substitution

namespace Grinshpan
open Finset PowerSeries
noncomputable section

section Reversion
variable {R : Type} [CommRing R] {f g : PowerSeries R}

/-- Substitution and Taylor truncation give the same coefficient at the truncation degree. -/
theorem initial_subst (hf : constantCoeff f = 0) (g : PowerSeries R) (n : ℕ) :
    coeff n (initial f g n) = coeff n (g.subst f) := by
  rw [initial_coeff,coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [smul_eq_mul]
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply mem_range.mpr
  by_contra! h
  exact hi (by change coeff i g * coeff n (f^i) = 0; rw [power_zero hf (by omega),mul_zero])

def reversion (f : PowerSeries R) (hf1 : coeff 1 f = 1) : PowerSeries R :=
  f.substInvOfIsUnit (by rw [hf1]; exact isUnit_one)

/-- The diagonal Taylor identities determine the inverse uniquely. -/
theorem initial_inverse_iff (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1) :
    (∀ n, coeff n (initial f g n) = coeff n X) ↔ g = reversion f hf1 := by
  have hu : IsUnit (coeff 1 f) := by rw [hf1]; exact isUnit_one
  constructor
  · intro h
    have he : g.subst f = X := by
      ext n
      rw [← initial_subst hf,h]
    change g = f.substInvOfIsUnit hu
    rw [← X_subst g,← f.subst_substInvOfIsUnit_right hf hu,
      ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf)
        (HasSubst.substInvOfIsUnit f hu),he,subst_X (HasSubst.substInvOfIsUnit f hu)]
  rintro rfl n
  rw [initial_subst hf,reversion,f.subst_substInvOfIsUnit_left hf]

end Reversion

variable {P n : ℕ} {f g : PowerSeries ℂ}

/-- The degree-one truncation recovers the ordinary coefficient bound.
At every higher degree, the first omitted term gives the inverse bound. -/
theorem Input.majorants (h : Input (row f g)) (hf : constantCoeff f = 0)
    (hf1 : coeff 1 f = 1) (hg : constantCoeff g = 0)
    (hfg : ∀ n, coeff n (initial f g n) = coeff n X) :
    Major f koebe ∧ Major g positiveInverse := by
  have first (p : ℕ) (hp : 0 < p) : Major (remainder f g p 1) (remainder koebe inverse p 1) :=
    first_of_rows (P := p) (fun i _ _ => h.rows (by simp [row]) i) hfg hf p hp le_rfl
  have hg1 : coeff 1 g = 1 := by
    have hi := hfg 1
    simpa [initial,sum_range_succ,coeff_C_mul,hf1] using hi
  constructor
  · intro n
    by_cases he : n = 1
    · rw [he,hf1,koebe_one,norm_one]
    have h1 := first 1 Nat.zero_lt_one n
    have hr : remainder f g 1 1 = f - X := by
      rw [remainder,initial_next,initial_vanish hg (by decide),
        pow_one,hg1,map_one,one_mul,zero_add,pow_one,pow_one,Nat.sub_self,pow_zero,one_mul]
    rwa [hr,real_leading Nat.zero_lt_one,pow_one,pow_one,map_sub,map_sub,
      coeff_X,coeff_X,ite_eq_right he,ite_eq_right he,sub_zero,sub_zero] at h1
  rintro (_ | _ | p)
  · simp [hg,positiveInverse]
  · simp [hg1,positiveInverse,cat_const]
  have hi := hfg (p+1+1)
  rw [initial_next,map_add,coeff_C_mul,power_diag hf,hf1,one_pow,mul_one,coeff_X,
    ite_eq_right (by omega)] at hi
  have hc := coordinate f g (p+1) 1 (p+1+1)
  rw [pow_one,ite_eq_right (by omega),zero_add] at hc
  rw [eq_neg_of_add_eq_zero_right hi,norm_neg,hc,norm_mul,norm_pow,norm_neg,norm_one,
    one_pow,one_mul]
  have ha := congrArg (coeff (p+1+1)) (adjacent (show 1 ≤ p+1 by omega))
  rw [map_add,explicit Nat.zero_lt_one (by omega),ite_eq_right (lt_irrefl _),zero_add,
    coeff_C_mul,power_diag koebe_zero,koebe_one,one_pow,mul_one,pow_one] at ha
  exact (first (p+1) (by omega) _).trans_eq ha

/-- For a normalized series, the analytic model alone suffices for all degrees. -/
theorem normalized_bound (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1)
    (h : Model (row f (reversion f hf1))) (q : Polynomial ℂ)
    (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖coeff n (q.eval₂ C f)‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C f)‖ := by
  have hg : constantCoeff (reversion f hf1) = 0 := by simp [reversion]
  have hfg := (initial_inverse_iff hf hf1).mpr rfl
  obtain ⟨hF,hG⟩ := h.input.majorants hf hf1 hg hfg
  exact composition_bound hf hf1 hg hfg hF hG h q hq hn

end
end Grinshpan
