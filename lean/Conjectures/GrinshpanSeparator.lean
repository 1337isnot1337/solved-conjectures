import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Div

/-!
# Separating an exterior point by a polynomial

A normalized polynomial small on K gives a polynomial approximation to
the reciprocal of z−w on K. Moving w by less than a quarter of its distance
to K preserves separation. This proves separation along any connected
subset of the complement that reaches sufficiently far from the origin.
-/

namespace Grinshpan.Flow.Radial.Loewner

open Metric Set Polynomial
open scoped Topology
noncomputable section

variable {K L : Set ℂ} {w v : ℂ}

def Separates (K : Set ℂ) (w : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : Polynomial ℂ, p.eval w = 1 ∧ ∀ z ∈ K, ‖p.eval z‖ ≤ ε

theorem Separates.of_bound {p : Polynomial ℂ} {a : ℝ} (ha : a < 1)
    (hw : p.eval w = 1) (hp : ∀ z ∈ K, ‖p.eval z‖ ≤ a) : Separates K w := by
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε ha
  refine ⟨p^n,by simp [hw],fun z hz => ?_⟩
  rw [eval_pow,norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hp z hz) n).trans hn.le

theorem Separates.far {R : ℝ} (hR : 0 < R) (hb : ∀ z ∈ K, ‖z‖ ≤ R)
    (hw : 2*R ≤ ‖w‖) : Separates K w := by
  have ht : 0 < ‖w‖ := by linarith
  refine Separates.of_bound (p:=C w⁻¹ * X) (a:=1/2) (by norm_num) ?_ ?_
  · simp [norm_pos_iff.mp ht]
  intro z hz
  rw [eval_mul,eval_C,eval_X,norm_mul,norm_inv,← div_eq_inv_mul,div_le_iff₀ ht]
  linarith [hb z hz]

theorem Separates.outside (h : Separates K w) : w ∉ K := by
  intro hw
  obtain ⟨p,h₁,hp⟩ := h (1/2) (by norm_num)
  have := hp w hw
  norm_num [h₁] at this

theorem Separates.move (h : Separates K w)
    (hvw : ∀ z ∈ K, 4 * ‖w-v‖ ≤ ‖z-w‖) : Separates K v := by
  obtain ⟨p,h₁,hp⟩ := h (1/4) (by norm_num)
  obtain ⟨q,hq⟩ := (dvd_iff_isRoot (a:=w) (p:=p-1)).mpr (by simp [IsRoot,h₁])
  let u := 1 + (X-C v)*q
  refine Separates.of_bound (p:=u) (a:=3/4) (by norm_num) (by simp [u]) ?_
  intro z hz
  have he := congrArg (eval z) hq
  simp only [eval_sub,eval_one,eval_mul,eval_X,eval_C] at he
  have hf : (z-w)*u.eval z = (z-w)*p.eval z + (w-v)*(p.eval z-1) := by
    simp only [u,eval_add,eval_one,eval_mul,eval_sub,eval_X,eval_C]
    linear_combination (v-z)*he
  have hw : 0 < ‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    rintro rfl
    exact h.outside hz))
  apply le_of_mul_le_mul_left _ hw
  rw [← norm_mul,hf]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hb := (norm_sub_le (p.eval z) 1)
  rw [norm_one] at hb
  have hu : ‖p.eval z-1‖ ≤ 5/4 := by linarith [hp z hz]
  have hd : ‖w-v‖ ≤ ‖z-w‖/4 := by linarith [hvw z hz]
  linarith only [hw,mul_le_mul_of_nonneg_left (hp z hz) hw.le,
    mul_le_mul hd hu (norm_nonneg _) (by positivity)]

private theorem gap (hK : IsClosed K) (hw : w ∉ K) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, r ≤ ‖z-w‖ := by
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp hK.isOpen_compl w hw
  refine ⟨r,hr,fun z hz => le_of_not_gt fun hn => hu ?_ hz⟩
  rwa [mem_ball,dist_eq_norm]

theorem Separates.connected (hK : IsClosed K) (hL : IsPreconnected L)
    (ho : ∀ z ∈ L, z ∉ K) (hw : w ∈ L) (h : Separates K w) :
    ∀ v ∈ L, Separates K v := by
  change L ⊆ {v | Separates K v}
  refine hL.subset_of_closure_inter_subset ?_ ⟨w,hw,h⟩ ?_
  · rw [Metric.isOpen_iff]
    intro a ha
    change Separates K a at ha
    obtain ⟨r,hr,hu⟩ := gap hK ha.outside
    refine ⟨r/4,by positivity,fun b hb => ha.move fun z hz => ?_⟩
    rw [mem_ball,dist_comm,dist_eq_norm] at hb
    linarith [hu z hz]
  rintro v ⟨hv,hvL⟩
  obtain ⟨r,hr,hu⟩ := gap hK (ho v hvL)
  obtain ⟨b,hb,hv⟩ := Metric.mem_closure_iff.mp hv (r/5) (by positivity)
  rw [dist_comm,dist_eq_norm] at hv
  exact Separates.move hb fun z hz => by linarith [hu z hz,norm_sub_le_norm_sub_add_norm_sub z b v]

/-- Uniform constants in separation on a compact family of exterior points. -/
theorem Separates.uniform (hL : IsCompact L) (h : ∀ w ∈ L, Separates K w)
    {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 < M ∧ ∀ w ∈ L, ∃ p : Polynomial ℂ,
      1/2 < ‖p.eval w‖ ∧ (∀ z ∈ K, ‖p.eval z‖ ≤ ε) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, ‖p.derivative.eval z‖ ≤ M := by
  refine hL.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,by simp⟩
  · rintro S T hST ⟨M,hM,hT⟩
    exact ⟨M,hM,fun w hw => hT w (hST hw)⟩
  · rintro S T ⟨M,hM,hS⟩ ⟨N,_,hT⟩
    refine ⟨max M N,lt_max_of_lt_left hM,?_⟩
    rintro w (hw|hw)
    · obtain ⟨p,hp,hq,hr⟩ := hS w hw
      exact ⟨p,hp,hq,fun z hz => (hr z hz).trans (le_max_left _ _)⟩
    obtain ⟨p,hp,hq,hr⟩ := hT w hw
    exact ⟨p,hp,hq,fun z hz => (hr z hz).trans (le_max_right _ _)⟩
  intro w hw
  obtain ⟨p,hp,hq⟩ := h w hw ε hε
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    p.derivative.differentiable.continuous.continuousOn
  refine ⟨{v | 1/2 < ‖p.eval v‖},?_,max 1 M,lt_max_of_lt_left one_pos,fun v hv =>
    ⟨p,hv,hq,fun z hz => (hM z hz).trans (le_max_right _ _)⟩⟩
  exact mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const p.differentiable.continuous.norm).mem_nhds (by norm_num [hp]))

end
end Grinshpan.Flow.Radial.Loewner
