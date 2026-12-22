import Conjectures.GrinshpanFlowEndpoints

/-!
# The stationary Koebe flow

The constant Koebe chain has driver 1. Its inverse after reflection is
H = X (1+H)², so twice the geometric sum H + H² + ... has the coefficients
of H + zH'. The Catalan formula then gives source 1. In the normalized
recurrence the derivatives vanish, hence every normalized coefficient
is one. This identifies both Koebe factors used in the energy argument.
-/

namespace Grinshpan.Flow.Generating
open Finset PowerSeries Radial
noncomputable section

variable {p : ℕ}

private abbrev K := embed koebe
private abbrev H := embed positiveInverse

private theorem embed_X : embed X = X := by
  ext j
  rw [embed_coeff,coeff_X,coeff_X]
  split <;> simp

private theorem K_coeff (j : ℕ) : coeff j K = (j:ℂ) := by
  rw [embed_coeff]
  cases j with
  | zero => simp [koebe_zero]
  | succ j =>
    rw [show koebe = X*kernel from rfl,coeff_succ_X_mul,kernel_coeff]
    simp

private theorem K_zero : constantCoeff K = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,K_coeff,Nat.cast_zero]

private theorem K_one : coeff 1 K = 1 := by rw [K_coeff,Nat.cast_one]

private theorem stationary (t : ℝ) :
    evolve 1 t (fun _ => K) = (1+C 1 * X) * K := by
  rw [evolve_const,map_one,one_mul,sub_mul,add_mul,one_mul,one_mul]
  ext j
  rw [map_sub,map_add]
  cases j with
  | zero => simp [coeff_zero_X_mul,euler,K_zero]
  | succ j =>
    simp only [coeff_succ_X_mul,euler,coeff_mk,K_coeff,Nat.cast_succ]
    ring

private theorem K_inverse : rev K = embed inverse := by
  rw [rev,dite_eq_left K_one]
  change reversion K K_one = _
  symm
  apply (initial_inverse_iff K_zero K_one).mp
  intro n
  rw [← embed_initial,embed_coeff,coeff_X]
  by_cases hn : n = 0
  · simp [hn,initial,inverse_zero]
  have ho := koebe_response Nat.zero_lt_one (Nat.pos_of_ne_zero hn) n
  rw [pow_one,ite_eq_right (lt_irrefl n),mul_zero,add_zero] at ho
  rw [ho]
  split <;> simp

private theorem K_reflected : reflect (rev K) = H := by
  ext j
  rw [K_inverse,coeff_reflect,embed_coeff,embed_coeff,← twist,twisted,pow_succ]
  push_cast
  ring

private theorem K_rows (p : ℕ) : embed (target p) = row K (rev K) p := by
  by_cases hp : p = 0
  · simp [hp,target,row]
  have hn := Nat.pos_of_ne_zero hp
  ext j
  rw [embed_coeff,target,row_coeff _ _ hn,row_coeff _ _ hn,← embed_coeff,K_inverse,
    remainder,remainder,map_mul,map_sub,map_pow,map_pow,map_neg,map_one,
    embed_X,embed_initial,map_pow]

private theorem K_factors (p : ℕ) :
    embed (factors target p) = factors (row K (rev K)) p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have he := congrArg embed (factorization target (by simp [target,row]) p)
    have hc : embed (C (p:ℝ)) = C (p:ℂ) := by
      ext j
      rw [embed_coeff,coeff_C,coeff_C]
      split <;> simp
    rw [sum_range_succ,Nat.sub_self,show target 0 = 1 by simp [target,row],mul_one,
      map_add,map_sum,map_mul,hc,K_rows,factorization _ (by simp [row]),sum_range_succ,
      Nat.sub_self,show row K (rev K) 0 = 1 by simp [row],mul_one] at he
    have hs : ∑ i ∈ range p, embed (factors target i * target (p-i)) =
        ∑ i ∈ range p, factors (row K (rev K)) i * row K (rev K) (p-i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [map_mul,K_rows,ih i (mem_range.mp hi)]
    rw [hs] at he
    exact (add_left_cancel he).symm

private theorem H_cat : 1 + H = embed cat := by
  rw [← map_one embed,← map_add,positiveInverse,mul_comm,add_comm,cat_eq]

private theorem H_zero : constantCoeff H = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,embed_coeff]
  simp [positiveInverse]

private theorem H_derivative : H + euler H = 2*H + H*(H + euler H) := by
  have hs : H = X * (1+H)^2 := by
    rw [H_cat,← map_pow,← embed_X,← map_mul]
    rfl
  have hd := congrArg euler hs
  have hx : euler X = X := by
    ext j
    rw [euler,coeff_mk,coeff_X]
    split
    · rename_i hj; rw [hj]; simp
    · simp
  have ha : euler (1+H) = euler H := by
    ext j
    cases j with
    | zero => simp [euler]
    | succ j => simp [euler]
  rw [sq,euler_product,euler_product,hx,ha] at hd
  linear_combination (1+H)*hd - (1+H+2*euler H)*hs

private theorem expansion (n : ℕ) :
    H + euler H = 2 * ∑ k ∈ range n, H^(k+1) + H^n * (H + euler H) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linear_combination ih + H^n * H_derivative

private theorem source_sum (hp : 0 < p) :
    2 * ∑ k ∈ range p, coeff p (H^(k+1)) = (p.centralBinom:ℂ) := by
  have hn : coeff p (H^(p+1) * (H + euler H)) = 0 := by
    rw [coeff_mul]
    refine sum_eq_zero fun ij hij => ?_
    have := mem_antidiagonal.mp hij
    rw [power_zero H_zero (show ij.1 < p+1 by omega),zero_mul]
  have he := congrArg (coeff p) (expansion (p+1))
  rw [map_add,euler,coeff_mk,map_add,coeff_ofNat_mul,map_sum,sum_range_succ,
    power_zero H_zero (by omega : p < p+1),add_zero] at he
  have hc := congrArg (coeff p) H_cat
  rw [map_add,coeff_one,ite_eq_right hp.ne',zero_add,embed_coeff cat,cat,coeff_map,
    catalanSeries_coeff,Nat.coe_castRingHom] at hc
  rw [euler] at hn
  rw [hn,add_zero,hc] at he
  rw [← he,← succ_mul_catalan_eq_centralBinom]
  push_cast
  ring

private theorem K_source (hp : 0 < p) : sourceCoeff 1 (reflect (rev K)) p = 1 := by
  have hc : (p.centralBinom:ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos p).ne'
  have hn : (p.centralBinom:ℂ)/2 ≠ 0 := div_ne_zero hc (by norm_num)
  rw [K_reflected,sourceCoeff,div_eq_iff hn,one_mul,
    eq_div_iff (by norm_num : (2:ℂ) ≠ 0),mul_comm]
  simpa only [one_pow,one_mul] using source_sum hp

private theorem K_input (hp : 0 < p) (j : ℕ) : input (fun _ => K) p 0 1 0 j = 1 := by
  have hu : quotient K = embed kernel := by
    ext n
    rw [quotient,coeff_mk,K_coeff,embed_coeff,kernel_coeff]
    simp
  rw [input,reflectedInverse,K_source hp,one_mul,Nat.sub_zero,alphaCoeff,hu,← map_pow,
    embed_coeff,kernel,← pow_mul]
  exact div_self (Complex.ofReal_ne_zero.mpr (Root.positive (by omega : 0 < 2*p) j).ne')

private theorem K_state (hp : 0 < p) (j : ℕ) :
    coefficients (directData hp) (fun _ => K) p 0 0 j = 1 := by
  have hr := (direct_flow hp (Regular.const K)
    (Filter.Eventually.of_forall fun _ => ⟨K_zero,K_one⟩) (stationary 0) norm_one).2
  have hz (i : ℕ) : rates (directData hp) (fun _ => K) p 0 0 i = 0 := by
    simp [rates,speed,velocity,reducedFactor]
  induction j with
  | zero => simpa only [hz,add_zero,K_input hp] using hr.2.1
  | succ j ih =>
    have he := hr.2.2 j
    rw [hz,hz,add_zero,smul_zero,sub_zero,ih,one_mul,K_input hp,← add_smul,sub_add_cancel,
      one_smul] at he
    exact he

/-- Koebe factor coefficients including the central binomial normalization. -/
theorem koebe_mass (hp : 0 < p) : KoebeMass hp := by
  intro j
  have he := coeff_restored (directData hp) (fun _ => K) p 0 0 j
  rw [restored_zero,← K_factors,embed_coeff,K_state hp,mul_one] at he
  exact Complex.ofReal_injective he

variable {f : ℝ → Series}

theorem LogFlow.model (h : LogFlow f) (w : WeightInputs f)
    (ho : ∀ p j, 0 < p → Outer p j →
      ‖coeff j (row (f 0) (rev (f 0)) p)‖ ≤ coeff j (target p)) :
    Model (row (f 0) (rev (f 0))) :=
  h.model_of_mass w (fun _ hp => koebe_mass hp) ho

/-- The polynomial estimate for the terminal formal series. The assumptions
are the direct logarithmic flow, the weights and the outer row bounds. -/
theorem LogFlow.polynomial {P n : ℕ} (h : LogFlow f) (w : WeightInputs f)
    (ho : ∀ p j, 0 < p → Outer p j →
      ‖coeff j (row (f 0) (rev (f 0)) p)‖ ≤ coeff j (target p))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖coeff n (q.eval₂ C (f 0))‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C (f 0))‖ := by
  obtain ⟨hz,h₁⟩ := h.normalized (t := 0) le_rfl
  have hm := h.model w ho
  rw [rev,dite_eq_left h₁] at hm
  exact normalized_bound hz h₁ hm q hq hn

end
end Grinshpan.Flow.Generating
