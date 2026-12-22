import Conjectures.FastJLTrim

/-! The two large coordinate sets cost at most the product of the
restriction bounds each. The remaining signs use their actual variance. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {x y : V I} {k : ℕ} {r R v u H : ℝ}

def coeff (x y : V I) : V I := fun i => x i * y i

theorem ip_flip (a : Signs I) (x y : V I) :
    ip ((flip a).act x) y = tossed (coeff x y) a := by
  simp only [ip,tossed,coeff,flip_at,mul_assoc]

theorem coeff_flat (hx : ∀ i, x i ^ 2 ≤ v) (hy : len y ≤ 1) (hv : 0 ≤ v) :
    en (coeff x y) ≤ v := by
  apply le_trans _ (mul_le_of_le_one_right hv (unit_en hy))
  simp only [en,coeff,mul_pow,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx i) (sq_nonneg _)

theorem coeff_four (hx : four x ≤ v) (hy : four y ≤ v) : en (coeff x y) ≤ v := by
  have h : 2*en (coeff x y) ≤ four x + four y := by
    simp only [en,coeff,four,mul_pow,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i^2-y i^2)]
  linarith

theorem sign_bound (hx : en (coeff x y) ≤ v) (hv : 0 < v)
    (hu : 0 ≤ u) (hH : H*(2*v) ≤ u^2) :
    avg (fun a => hit (u < |ip ((flip a).act x) y|)) ≤ 2 * exp (-H) := by
  simp only [ip_flip]
  exact (sign_tail _ hv hx hu).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ (by positivity)).mpr hH))) (by norm_num))

theorem part_flip (s : Finset I) (a : Signs I) (x : V I) :
    part s ((flip a).act x) = (flip a).act (part s x) := by
  funext i
  by_cases hi : i ∈ s <;> simp [part,hi]
theorem Cap.flip (h : Cap k x r) (a : Signs I) : Cap k ((flip a).act x) r := by
  intro s hs
  rw [part_flip,Rotation.lengths]
  exact h _ hs
theorem Cap.part (h : Cap k x r) (s : Finset I) : Cap k (part s x) r := by
  intro t ht
  apply le_trans _ (h t ht)
  apply len_mono
  rw [part_en,part_en]
  exact sum_le_sum fun i _ => sq_le_sq.mpr (part_abs _ _ _)

theorem little_pair (hx : len x ≤ r) (hxs : Sparse k x) (hy : Cap k y R) :
    |ip x y| ≤ r*R := by
  obtain ⟨s,hs,h⟩ := hxs
  rw [← h.ip_part y]
  exact (cs _ _).trans (mul_le_mul hx (hy s hs) (len_nn _) ((len_nn _).trans hx))

theorem trim_pair (hx : Cap k x r) (hy : Cap k y R) (hk : 0 < k)
    (a : Signs I) :
    |ip ((flip a).act x) y| ≤ 2*r*R +
      |ip ((flip a).act (trim k r x)) (trim k R y)| := by
  let A := flip a
  have h₁ : |ip (A.act (topPart k r x)) y| ≤ r*R := by
    refine little_pair (by rw [A.lengths]; exact hx.top hk) ?_ hy
    exact (hx.sparse hk).of_zero (fun i h => by simp [A,h])
  have h₂ : |ip (A.act (trim k r x)) (topPart k R y)| ≤ R*r := by
    rw [ip_comm]
    exact little_pair (hy.top hk) (hy.sparse hk) ((hx.part _).flip a)
  have e : ip (A.act x) y = ip (A.act (topPart k r x)) y +
      (ip (A.act (trim k r x)) (topPart k R y) + ip (A.act (trim k r x)) (trim k R y)) := by
    rw [← ip_add',top_trim,← ip_add,← A.forward.map_add,top_trim]
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add h₁
    ((abs_add_le _ _).trans (add_le_add h₂ le_rfl))).trans_eq (by unfold A; ring))

theorem signed_trim (hx : Cap k x r) (hy : Cap k y R) (hk : 0 < k)
    (hxy : en (coeff (trim k r x) (trim k R y)) ≤ v) (hv : 0 < v)
    (hu : 0 ≤ u) (hH : H*(2*v) ≤ u^2) :
    avg (fun a => hit (2*r*R + u < |ip ((flip a).act x) y|)) ≤ 2 * exp (-H) := by
  refine le_trans (avg_mono ?_) (sign_bound hxy hv hu hH)
  intro a
  exact hit_mono fun h => lt_of_add_lt_add_left (h.trans_le (trim_pair hx hy hk a))

end
end FastJL
