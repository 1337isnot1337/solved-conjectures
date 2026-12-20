import Conjectures.ErdosFaudreeOrdmanFiveScores
import Conjectures.ErdosFaudreeOrdmanFivePenalty

/-! Directed values on positive scores. In both ranges the opposite
values have product equal to the squared demand and each value fits
under the diagonal penalty of the neighbor. -/

namespace ErdosFaudreeOrdmanRectangle.Five
noncomputable section

def low (p a b : ℝ) :=
  if 1/6 ≤ a then
    if 1/6 ≤ b then 42/1000*p*b/a else (42/1000)^2*p^2/(3/10*a)
  else if 1/6 ≤ b then 3/10*b else 42/1000*p*Real.sqrt (b/a)

def Kind.cost (k : Kind) (p a b : ℝ) :=
  if p ≤ 501/1000 then
    if k = .triple then low p a b else 0
  else k.demand p * Real.sqrt (min b (2*p)/min a (2*p))

variable {p a b : ℝ}

private theorem opposite {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    x * Real.sqrt (v/u) * (x * Real.sqrt (u/v)) = x^2 := by
  rw [mul_mul_mul_comm,← Real.sqrt_mul (by positivity : 0 ≤ v/u),
    show v/u*(u/v) = 1 by field_simp,Real.sqrt_one,mul_one,pow_two]

theorem Kind.cost_mul (k : Kind) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    k.cost p a b * k.cost p b a = k.demand p ^ 2 := by
  unfold cost
  rcases le_or_gt p (501/1000) with h|h
  · rw [ite_eq_left h,ite_eq_left h,demand,ite_eq_left h]
    by_cases e : k = .triple
    · simp only [ite_eq_left e,low]
      split_ifs <;> first | exact opposite ha hb _ | field_simp
    simp [e]
  rw [ite_eq_right h.not_ge,ite_eq_right h.not_ge]
  exact opposite (by positivity) (by positivity) _

theorem low_bounds (hp : 0 < p) (hu : p ≤ 501/1000) (ha : 0 < a) (hb : 0 < b)
    (hab : p^2 ≤ a*b) :
    0 ≤ low p a b ∧ low p a b ≤ 3/10*b ∧ (1/6 ≤ a → low p a b ≤ 127/1000*b) := by
  have nn : 0 ≤ low p a b := by unfold low; split_ifs <;> positivity
  by_cases h : 1/6 ≤ a
  · have small : low p a b ≤ 127/1000*b := by
      rw [low,ite_eq_left h]
      split
      · rw [div_le_iff₀ ha]
        linarith only [mul_le_mul_of_nonneg_right h hb.le,
          mul_le_mul_of_nonneg_right hu hb.le,hb]
      rw [div_le_iff₀ (by positivity)]
      linarith only [hab,mul_pos ha hb]
    exact ⟨nn,by linarith,fun _ => small⟩
  refine ⟨nn,?_,fun e => (h e).elim⟩
  rw [low,ite_eq_right h]
  split
  · exact le_rfl
  have q : (42/1000*p*Real.sqrt (b/a))^2 ≤ (3/10*b)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    linarith only [hab,mul_pos ha hb]
  exact le_of_sq_le_sq q (by positivity)

theorem clipped_product (hp : 501/1000 < p) (ha : 2*p-1 ≤ a) (hb : 2*p-1 ≤ b)
    (hab : 4*p-1 ≤ a+b) :
    (2*p-1)*(2*p) ≤ min a (2*p) * min b (2*p) := by
  have h1 := le_min ha (show 2*p-1 ≤ 2*p by linarith)
  have h2 := le_min hb (show 2*p-1 ≤ 2*p by linarith)
  have h3 : 4*p-1 ≤ min a (2*p) + min b (2*p) := by
    rw [min_def,min_def]
    split_ifs <;> linarith
  have he : 0 ≤ 2*p-1 := by linarith
  linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    mul_le_mul_of_nonneg_left h3 he]

theorem Kind.cost_bounds (k : Kind) (hp : 0 < p) (hu : p ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hab : p^2 ≤ a*b)
    (h1 : 2*p-1 ≤ a) (h2 : 2*p-1 ≤ b) (h3 : 4*p-1 ≤ a+b) :
    0 ≤ k.cost p a b ∧ k.cost p a b ≤ b := by
  unfold cost
  rcases le_or_gt p (501/1000) with h|h
  · rw [ite_eq_left h]
    split
    · have hl := low_bounds hp h ha hb hab
      exact ⟨hl.1,by linarith only [hl.2.1,hb]⟩
    exact ⟨le_rfl,hb.le⟩
  rw [ite_eq_right h.not_ge]
  have u : 0 < min a (2*p) := by positivity
  have v : 0 < min b (2*p) := by positivity
  have le := (k.square h hu).trans (clipped_product h h1 h2 h3)
  refine ⟨mul_nonneg (k.nonnegative hp.le) (Real.sqrt_nonneg _),?_⟩
  refine le_trans ?_ (min_le_left b (2*p))
  apply le_of_sq_le_sq _ v.le
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  rw [mul_comm (min b _)]; exact le

variable {I C : Type} [Fintype I] {S : C → Finset I} {Y : I → I → ℝ} {i j : I}

theorem Kind.on_pair (k : Kind) (h : Dual S Y) (hp : 0 < Y i j) :
    0 ≤ k.cost (Y i j) (penalty Y i) (penalty Y j) ∧
    k.cost (Y i j) (penalty Y i) (penalty Y j) ≤ penalty Y j := by
  have rev : 0 < Y j i := (h.sym i j) ▸ hp
  have h2 := (profile_penalty h rev).1
  rw [h.sym j i] at h2
  exact k.cost_bounds hp (h.entry _ _) (penalty_pos h hp) (penalty_pos h rev)
    (penalty_product h hp) (profile_penalty h hp).1 h2 (profile_penalty h hp).2.2

end
end ErdosFaudreeOrdmanRectangle.Five
