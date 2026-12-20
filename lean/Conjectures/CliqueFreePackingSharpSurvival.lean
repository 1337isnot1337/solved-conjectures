import Conjectures.CliqueFreePackingSharpWindow

/-! Survival along a resource. A skipped proposal increases the ratio
to nominal survival by at most the exponential of twice its rate. -/

namespace CliqueFreePacking.Sharp
open Finset Real Drift Iteration
noncomputable section

structure Track (a : Rates) (s : History) (ρ : ℕ → ℝ) (t : ℕ) : Prop where
  init : ρ 0 = 1
  step : ∀ i < t, ∃ q : ℝ, 0 ≤ q ∧ q ≤ a.θ ∧ a.θ-q ≤ 4*a.θ*s.A i ∧
    ρ (i+1) = ρ i*(1-q)

variable {a : Rates} {s : History} {ρ : ℕ → ℝ} {r η X : ℝ} {T t : ℕ}

theorem Track.bound (h : Track a s ρ t) (ht : a.θ ≤ 1/2) (hr : 0 < r)
    (hb : a.β = a.θ*r^5) :
    survival a.θ t ≤ ρ t ∧ ρ t ≤ 1 ∧
    ρ t ≤ survival a.θ t * exp (8/r^5*(∑ i ∈ range t, a.β*s.A i)) := by
  induction t with
  | zero => simp [survival,h.init]
  | succ t ih =>
    obtain ⟨lo,hi,up⟩ := ih ⟨h.init,fun i hi => h.step i (by omega)⟩
    obtain ⟨q,hq,hl,hs,eq⟩ := h.step t t.lt_succ_self
    have hp : 0 ≤ survival a.θ t := pow_nonneg (by linarith) _
    have hv : 0 ≤ 1-q := by linarith
    have h0 : 0 ≤ ρ t := hp.trans lo
    have hm : 1-q ≤ (1-a.θ)*exp (8/r^5*(a.β*s.A t)) := by
      have he : 8/r^5*(a.β*s.A t) = 8*a.θ*s.A t := by rw [hb];field_simp
      have le := add_one_le_exp (8*a.θ*s.A t)
      have hn : 0 ≤ 8*a.θ*s.A t := by linarith
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left le (by linarith : 0 ≤ 1-a.θ),
        mul_le_mul_of_nonneg_right ht hn,hs]
    rw [eq,show survival a.θ (t+1) = survival a.θ t * (1-a.θ) from pow_succ _ _,
      sum_range_succ,mul_add (8/r^5),exp_add]
    refine ⟨mul_le_mul lo (by linarith) (by linarith) h0,
      (mul_le_of_le_one_right h0 (by linarith)).trans hi,?_⟩
    exact (mul_le_mul up hm hv (by positivity)).trans_eq (by ring)

theorem Window.skipped_rate (h : Window a X η T) (hr : r = X^(64:ℤ)) :
    8/r^5*(3*a.R/a.U) ≤ η/200 := by
  have := h.pos
  have eight : PowerBound X 1 8 := .constant h.large (by norm_num) (by norm_num)
  have three : PowerBound X 1 3 := .constant h.large (by norm_num) (by norm_num)
  have g : 1 ≤ a.U := (one_le_zpow₀ (by linarith only [h.large] : 1 ≤ X)
    (by decide : (0:ℤ) ≤ 16)).trans h.gain_lo
  have inv : PowerBound X (-320) (r^5)⁻¹ := by
    rw [hr,← zpow_natCast (X^(64:ℤ)) 5,← zpow_mul,← zpow_neg]
    exact .exact_pow h.large _
  rw [div_eq_mul_inv 8]
  exact ((eight.mul inv).mul ((three.mul h.load_bound).div g)).lower
    (lower_div h.large h.eta (.constant h.large (by norm_num) (by norm_num)) (by norm_num))
    (by decide)

theorem Track.close (h : Track a s ρ t) (ht : a.θ ≤ 1/2) (hr : r = X^(64:ℤ))
    (hb : a.β = a.θ*r^5) (m : Window a X η T) (p : Prefix a s t) (le : t ≤ T) :
    survival a.θ t ≤ ρ t ∧ ρ t ≤ 1 ∧ ρ t ≤ (1+η/100)*survival a.θ t := by
  have := m.pos
  have hp : 0 < r := hr.symm ▸ (by positivity : 0 < X^(64:ℤ))
  obtain ⟨lo,hi,up⟩ := h.bound ht hp hb
  have he := (mul_le_mul_of_nonneg_left (p.skipped (m.margins.restrict le))
    (by positivity : 0 ≤ 8/r^5)).trans (m.skipped_rate hr)
  have hη := m.eta_pos
  have hx := m.small
  have hv : exp (η/200) ≤ 1+η/100 := by
    refine (exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [hη,mul_le_mul_of_nonneg_left hx hη.le]
  refine ⟨lo,hi,up.trans ?_⟩
  rw [mul_comm (1+η/100)]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr he).trans hv) (pow_nonneg (by linarith) _)

end
end CliqueFreePacking.Sharp
