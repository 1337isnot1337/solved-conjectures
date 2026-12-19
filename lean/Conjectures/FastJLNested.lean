import Conjectures.FastJLSide

/-! Comparing nets on two support sizes, including the zero support. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A] {s k N : ℕ} {u ρ : ℝ}

theorem budget_mono (hs : s ≤ k) (hk : 0 < k) (hN : k ≤ N) :
    budget N s ≤ budget N k := by
  rcases Nat.eq_zero_or_pos s with rfl|hp
  · simpa [budget] using (budget_pos hk hN).le
  have hn := hk.trans_le hN
  have hs₁ : (s:ℝ) ≤ k := by exact_mod_cast hs
  have hl := log_nonneg (show 1 ≤ (N:ℝ)/k from
    (one_le_div (by positivity)).mpr (by exact_mod_cast hN))
  have ht := log_le_sub_one_of_pos (show (0:ℝ) < k/(s:ℝ) by positivity)
  have hh := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg s)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)] at hh
  have he : log (N/(s:ℝ)) = log (N/(k:ℝ)) + log (k/(s:ℝ)) := by
    rw [← log_mul (by positivity) (by positivity),div_mul_div_cancel₀ (by positivity)]
  rw [budget,budget,he]
  nlinarith

theorem net_zero (I : Type) [Fintype I] : Net 0 ({0} : Finset (V I)) := by
  refine ⟨by simp [budget],?_,?_⟩
  · intro x hx
    rw [mem_singleton] at hx
    subst x
    exact ball_zero _ _
  intro x hx
  rw [hx.1.zero]
  exact ⟨0,mem_singleton_self _,fun i _ => rfl,by norm_num⟩

theorem net_all (hs : s ≤ Fintype.card I) : ∃ S : Finset (V I), Net s S := by
  rcases Nat.eq_zero_or_pos s with rfl|hp
  · exact ⟨_,net_zero _⟩
  exact exist_net hp hs

theorem Net.pays {S : Finset (V I)} (h : Net s S) {R : Rotation I} {y : V I}
    (hu : 0 ≤ u) (hh : ∀ x ∈ S, Test R x y u) : Pays R s y (2*u) := by
  have he : Cap s (R.rev y) (2*u) := by
    apply h.cap hu
    intro x hx
    rw [ip_comm,← R.adj]
    exact hh _ hx
  intro x hx
  rw [Test,R.adj,ip_comm]
  exact he.test hx

omit [Fintype I] in
theorem risk.two_nets {L : ℝ} {S T : Finset (V I)}
    (hS : (S.card:ℝ) ≤ exp L) (hT : (T.card:ℝ) ≤ exp L) (hu : 0 ≤ u)
    (P : V I → V I → A → Prop)
    (h : ∀ x ∈ S, ∀ y ∈ T, risk (P x y) ≤ u) :
    risk (fun a => ∀ x ∈ S, ∀ y ∈ T, P x y a) ≤ exp (2*L) * u := by
  refine (union S (fun x a => ∀ y ∈ T, P x y a)
    (fun x hx => union T (P x) (h x hx))).trans ?_
  rw [two_mul,exp_add,mul_assoc]
  gcongr

end
end FastJL
