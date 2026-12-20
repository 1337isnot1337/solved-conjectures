import Conjectures.ABSSDrawCompare

namespace ABSS.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {V Ω : Type} [DecidableEq V] [Fintype Ω] {p : Ω → ℝ}
variable {X T : Finset V} {F : Ω → V → ℝ}

theorem Exchange.map (h : Exchange X p F) (g : ℝ → ℝ) :
    Exchange X p (fun ω z => g (F ω z)) := by
  refine ⟨h.nn,h.one,fun x hx y hy => ?_⟩
  obtain ⟨e,eq,act⟩ := h.act x hx y hy
  exact ⟨e,eq,fun ω hω z hz => congrArg g (act ω hω z hz)⟩

theorem Exchange.product (h : Exchange X p F) (sub : T ⊆ X)
    (pos : ∀ ω, p ω ≠ 0 → ∀ z ∈ X, 0 ≤ F ω z)
    {μ : ℝ} (nn : 0 ≤ μ) (mean : ∀ ω, p ω ≠ 0 → ∑ z ∈ X, F ω z ≤ μ*X.card) :
    avg p (fun ω => ∏ z ∈ T, F ω z) ≤ μ^T.card := by
  induction T using Finset.induction_on with
  | empty => simp [avg_const h.one]
  | @insert x T hx ih =>
    obtain ⟨xx,ts⟩ := insert_subset_iff.mp sub
    have size : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,xx⟩
    have all := sum_le_sum (s:=X) (fun y hy => h.compare pos ts xx hy hx)
    rw [sum_const,nsmul_eq_mul,← avg_sum p X (fun y ω => F ω y * ∏ z ∈ T, F ω z)] at all
    simp only [prod_insert hx,card_insert_of_notMem hx,pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih ts) nn)
    apply le_of_mul_le_mul_left _ size
    refine all.trans ?_
    rw [← mul_assoc,mul_comm (X.card:ℝ),← avg_mul]
    refine supported_mono h.nn fun ω hω => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (mean ω hω) (prod_nonneg fun z hz => pos ω hω z (ts hz))

theorem Exchange.exponential (h : Exchange X p F) (sub : T ⊆ X)
    {c : ℝ} (bound : ∀ ω, p ω ≠ 0 → ∑ z ∈ X, exp (F ω z) ≤ exp c * X.card) :
    avg p (fun ω => exp (∑ z ∈ T, F ω z)) ≤ exp (c*T.card) := by
  have ep := (h.map exp).product sub (fun _ _ _ _ => (exp_pos _).le) (exp_pos c).le bound
  simpa only [mul_comm c,exp_nat_mul,exp_sum] using ep

end
end ABSS.Draw
