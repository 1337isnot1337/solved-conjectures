import Conjectures.GrinshpanClassical
import Conjectures.GrinshpanAdjacentPowers
import Conjectures.GrinshpanInverseTail

/-!
# The linear index range of the first column

Pairing the two largest powers leaves the signed remainder two degrees
lower, at the same coefficient index. The threshold is preserved by this
reduction. Thus the single-part estimate leaves just seven quadratic
coefficients and twenty cubic coefficients as bases for the outer bound.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Flow.Generating Flow.Milin
noncomputable section

variable {f : Series} {G : ℕ → ℝ → Series} {d : ℕ → ℝ → ℂ} {p n : ℕ}

def Bound (f : Series) (p n : ℕ) :=
  ‖coeff n (remainder f (rev f) p 1)‖ ≤ coeff n (remainder koebe inverse p 1)

private theorem next_complex (f : Series) (hp : 0 < p) (n : ℕ) :
    coeff n (remainder f (rev f) (p+1) 1) + coeff n (remainder f (rev f) p 1) =
      coeff (p+1) (reflect (rev f)) * coeff n (f^(p+1)) := by
  rw [← map_add,← coeff_C_mul]
  apply congrArg (coeff n)
  obtain _|p := p
  · omega
  rw [coeff_reflect,map_neg,map_mul,map_pow,map_neg,map_one,remainder,remainder,initial_next,
    show p.succ+1-1 = p+1 by omega,show p.succ-1 = p by omega,pow_one,pow_one]
  simp only [pow_succ]
  ring

private theorem next_real (hp : 0 < p) (n : ℕ) :
    coeff n (remainder koebe inverse (p+1) 1) + coeff n (remainder koebe inverse p 1) =
      coeff (p+1) positiveInverse * coeff n (koebe^(p+1)) := by
  rw [← map_add,Grinshpan.adjacent hp,coeff_C_mul,pow_one]

private theorem first_complex (h : Approximates G d f) (hn : 1 < n) :
    coeff n (remainder f (rev f) 1 1) = coeff n f := by
  obtain ⟨h₀,h₁⟩ := h.normalized
  have he : remainder f (rev f) 1 1 = f-X := by
    rw [remainder,initial_next,initial_vanish (rev_const _) (by decide : 0 < 1)]
    simp [rev_linear h₀ h₁]
  rw [he,map_sub,coeff_X,ite_eq_right hn.ne',sub_zero]

private theorem first_real (hn : 1 < n) :
    coeff n (remainder koebe inverse 1 1) = coeff n koebe := by
  rw [real_leading (by decide : 0 < 1),pow_one,pow_one,map_sub,coeff_X,
    ite_eq_right hn.ne',sub_zero]

private theorem second (h : Approximates G d f) (hf : Major f koebe) (hs : Split f)
    (hn : 2 < n) (ht : 20*2*(2-1) ≤ n*(2+2)) : Bound f 2 n := by
  have hc := next_complex f (by decide : 0 < 1) n
  have hr := next_real (by decide : 0 < 1) n
  obtain ⟨h₀,h₁⟩ := h.normalized
  rw [first_complex h (by omega),coeff_reflect,rev_quadratic h₀ h₁] at hc
  rw [first_real (by omega),show coeff 2 positiveInverse = 2 by
    have h₂ := reflected_power (by decide : 0 < 1) (by decide : 1 ≤ 2)
    norm_num [reflected,Nat.factorial] at h₂
    exact h₂] at hr
  have ha := adjacent h₀ hf hs le_rfl hn ht
  rw [show (2:ℕ)-1 = 1 by decide,pow_one,pow_one] at ha
  norm_num at hc hr
  unfold Bound
  rw [eq_sub_of_add_eq hc,eq_sub_of_add_eq hr]
  exact ha

private theorem pair {z y x D E U V a : ℂ} {Z Y X D' E' U' V' : ℝ}
    (hc : z+y = D*U) (hd : y+x = E*V)
    (hr : Z+Y = D'*U') (hs : Y+X = E'*V')
    (hx : ‖x‖ ≤ X) (hD : ‖D-a*E‖ ≤ D'-2*E') (hE : ‖E‖ ≤ E')
    (hU : ‖U‖ ≤ U') (hp : ‖a*U-V‖ ≤ 2*U'-V') : ‖z‖ ≤ Z := by
  have h₁ : z = (D-a*E)*U + E*(a*U-V) + x := by linear_combination hc - hd
  have h₂ : Z = (D'-2*E')*U' + E'*(2*U'-V') + X := by linear_combination hr - hs
  rw [h₁,h₂]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hx)
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul hD hU (norm_nonneg _) ((norm_nonneg _).trans hD))
    (mul_le_mul hE hp (norm_nonneg _) ((norm_nonneg _).trans hE))

private theorem step (h : Approximates G d f) (hf : Major f koebe) (hs : Split f)
    (hp : 0 < p) (hn : p+2 < n) (ht : 20*(p+2)*(p+2-1) ≤ n*(p+2+2))
    (hb : Bound f p n) : Bound f (p+2) n := by
  have hd := inverse_pair h (by decide : 0 < 1) (p+1)
  rw [pow_one,pow_one] at hd
  have hu := adjacent h.normalized.1 hf hs (by omega) hn ht
  rw [show p+2-1 = p+1 by omega] at hu
  exact pair (next_complex f (Nat.succ_pos p) n) (next_complex f hp n)
    (next_real (Nat.succ_pos p) n) (next_real hp n) hb hd
    (inverse_major h _) (hf.pow _ _) hu

private theorem smaller (ht : 20*(p+2)*(p+2-1) ≤ n*(p+2+2)) :
    20*p*(p-1) ≤ n*(p+2) := by
  rw [show p+2-1 = p+1 by omega] at ht
  apply le_of_mul_le_mul_right _ (by omega : 0 < p+2+2)
  calc
    _ ≤ 20*p*p*(p+2+2) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.sub_le p 1))
    _ ≤ 20*(p+2)*(p+1)*(p+2) := by
      nlinarith [Nat.zero_le (p*p)]
    _ ≤ _ := by rw [mul_right_comm n]; exact Nat.mul_le_mul_right _ ht

/-- The first-column comparison at the threshold of the averaged splitting proof. -/
theorem large (h : Approximates G d f) (hf : Major f koebe) (hs : Split f)
    (hp : 0 < p) (hn : p < n) (ht : 20*p*(p-1) ≤ n*(p+2)) : Bound f p n := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h₁ : p = 1
    · subst p
      rw [Bound,first_complex h hn,first_real hn]
      exact hf _
    by_cases h₂ : p = 2
    · subst p
      exact second h hf hs hn ht
    obtain ⟨q,rfl⟩ : ∃ q, p = q+2 := ⟨p-2,by omega⟩
    exact step h hf hs (by omega) hn ht (ih _ (by omega) (by omega) (by omega) (smaller ht))

/-- Short base ranges. At p = 2 the linear threshold starts at n = 10.
At p = 3 it starts at n = 24. -/
structure Bases (f : Series) : Prop where
  quadratic : ∀ n, 2 < n → n < 10 → Bound f 2 n
  cubic : ∀ n, 3 < n → n < 24 → Bound f 3 n

theorem outer_bound (h : Approximates G d f) (hf : Major f koebe) (hs : Split f)
    (hb : Bases f) (hp : 0 < p) {j : ℕ} (ho : Outer p j) :
    ‖coeff j (row f (rev f) p)‖ ≤ coeff j (target p) := by
  rw [row_coeff _ _ hp,target,row_coeff _ _ hp]
  by_cases ht : 20*p*(p-1) ≤ (j+p+1)*(p+2)
  · exact large h hf hs hp (by omega) ht
  have hl : p ≤ 3 := Or.resolve_right ho ht
  have hq : p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hq with rfl|rfl|rfl
  · omega
  · exact hb.quadratic _ (by omega) (by omega)
  · exact hb.cubic _ (by omega) (by omega)

/-- The polynomial estimate under the direct flow hypotheses, the
single-part estimate and the two finite base ranges. -/
theorem polynomial {F : ℝ → Series} (h : DirectFlow F) (hs : Split (F 0))
    (hb : Bases (F 0)) (q : Polynomial ℂ) (hq : q.natDegree ≤ p) (hn : p < n) :
    ‖coeff n (q.eval₂ C (F 0))‖ ≤
      ∑ k ∈ Icc 1 p, weight n p k * ‖coeff k (q.eval₂ C (F 0))‖ := by
  obtain ⟨_,_,ha⟩ := h.approx 0 le_rfl
  have hf : Major (F 0) koebe := by
    have hz := major_X.mul (h.logFlow.major le_rfl)
    rw [X_quotient ha.normalized.1] at hz
    exact hz
  exact h.polynomial (fun _ _ hp ho => outer_bound ha hf hs hb hp ho) q hq hn

end
end Grinshpan.Linear
