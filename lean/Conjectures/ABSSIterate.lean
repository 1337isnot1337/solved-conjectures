import Conjectures.ABSSProgress
import Conjectures.ABSSStart

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

variable {B d Q K H θ τ γ t r : ℝ}

theorem schedule {ρ : ℝ} {T : ℕ} (rho : 0 < ρ) (high : ρ ≤ 1)
    (lo : ρ ≤ (1-θ)^T) (small : (T:ℝ)*(100*γ*K^2) ≤ ρ^3/100000)
    (all : ∀ p : ℝ, ρ ≤ p → p ≤ 1 → Regime B d Q p K H θ τ γ t r)
    {i : ℕ} (hi : i ≤ T) :
    Regime B d Q ((1-θ)^i) K H θ τ γ t r ∧
    Room B ((1-θ)^i) K ((i:ℝ)*(100*γ*K^2)) := by
  have a := all 1 high le_rfl
  have non : 0 ≤ 1-θ := by linarith [le_mul_of_one_le_right a.ht.le a.h1,a.tiny]
  have low : 1-θ ≤ 1 := sub_le_self _ a.ht.le
  have li : ρ ≤ (1-θ)^i := lo.trans (pow_le_pow_of_le_one non low hi)
  have u := all _ li (pow_le_one₀ non low)
  have e := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) u.γ0) (sq_nonneg K)
  refine ⟨u,u.pb,u.pp,u.pu,u.k1,mul_nonneg (Nat.cast_nonneg i) e,?_⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) e).trans
    (small.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ rho.le li 3) (by norm_num)))

theorem rounds {ρ : ℝ} {T : ℕ} (rho : 0 < ρ) (high : ρ ≤ 1)
    (lo : ρ ≤ (1-θ)^T) (small : (T:ℝ)*(100*γ*K^2) ≤ ρ^3/100000)
    (all : ∀ p : ℝ, ρ ≤ p → p ≤ 1 → Regime B d Q p K H θ τ γ t r)
    (sh : Shape G B d Q)
    (matrix : ∀ {S : State G} {p ε : ℝ}, Window S B d Q p K ε → Room B p K ε →
      ∃ P, Matrix S (p*B/2) P) :
    ∃ S : State G, Window S B d Q ((1-θ)^T) K ((T:ℝ)*(100*γ*K^2)) ∧
      (S.solved → G.initialState.solved) := by
  suffices ∀ i : ℕ, i ≤ T →
      ∃ S : State G, Window S B d Q ((1-θ)^i) K ((i:ℝ)*(100*γ*K^2)) ∧
        (S.solved → G.initialState.solved) from this T le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact ⟨G.initialState,start_window sh (all 1 high le_rfl).k1,id⟩
  | succ i ih =>
    intro hi
    have lt := Nat.le_of_succ_le hi
    obtain ⟨u,room⟩ := schedule rho high lo small all lt
    obtain ⟨S,w,back⟩ := ih lt
    obtain ⟨P,law⟩ := matrix w room
    let A := w.makeRound u law
    obtain ⟨ω,h⟩ := w.select u law
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul]
    exact ⟨A.update ω,A.advance w room rfl u.slack h u.square u.d1 u.overlap,back ∘ A.step_back ω⟩

end
end ABSS
