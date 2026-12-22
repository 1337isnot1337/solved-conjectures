import Conjectures.PCFSurviveFlow

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}

variable [NeZero R]

omit [NeZero R] in
theorem Scale.total_error (z : Scale a α ε R q m r J) (hi : i ≤ r) :
    i * (ε/(R:ℝ)) ≤ ε := by
  have p : (0:ℝ) < R := by exact_mod_cast z.rpos
  rw [← mul_div_assoc,div_le_iff₀ p,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hi.trans z.rR)) z.pos.le

theorem survive_block (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C)
    (ok : ∀ l < r, stepOK N A f σ T (ε/R) l ω)
    (good : (T.card:ℝ)/20 ≤ countAt N A f σ T ω q) :
    25*ε*T.card ≤ countAt N A f σ T ω r := by
  have ep := z.pos
  have p := z.alpha_pos
  have h' := iterate_steps z (b:=1+10*α) (by positivity) (by positivity) ok z.qr le_rfl
    (fun _ _ hi => h.initial_flow z degree lists hq hs ω hi)
  have gain : 30*ε ≤ factor R q r (1+10*α) * (1/20) := by
    unfold factor remain
    rw [z.r_time,z.q_time]
    exact z.blocks_end
  have start := mul_le_mul_of_nonneg_left good
    (show 0 ≤ factor R q r (1+10*α) from (exp_pos _).le)
  have t := Nat.cast_nonneg (α:=ℝ) T.card
  linarith only [h',start,mul_le_mul_of_nonneg_right gain t,
    mul_le_mul_of_nonneg_right (z.total_error le_rfl) t,mul_nonneg ep.le t]

theorem survive_flex (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C)
    (ok : ∀ l < r, stepOK N A f σ T (ε/R) l ω)
    (blocks : Blocks N A Q a I B)
    (few : 100*((T ∩ I.biUnion B).card:ℝ) ≤ 99*(T.card:ℝ)) :
    25*ε*T.card ≤ countAt N A f σ T ω r := by
  have ep := z.pos
  have p := z.alpha_pos
  have e := iterate_steps z (b:=1+10*α) (by positivity) (by positivity) ok
    (Nat.zero_le _) z.mr (fun _ _ hi => h.initial_flow z degree lists hq hs ω (hi.trans_le z.mr))
  have d := iterate_steps z (b:=998/1000) (by norm_num) (by positivity) ok z.mr le_rfl
    (fun _ hm hi => h.flex_flow z degree lists hq hs ω hi hm blocks few)
  let A₀ := factor R 0 m (1+10*α)
  let A₁ := factor R m r (998/1000)
  have gain : 30*ε ≤ A₁*(A₀*(α/4)) := by
    simp only [A₀,A₁,factor,remain,z.r_time,z.m_time,Nat.cast_zero,zero_div,sub_zero]
    exact z.flex_end
  have start := (mul_le_mul_of_nonneg_left
    (show α/4*T.card ≤ countAt N A f σ T ω 0 from h.singles)
    (show 0 ≤ A₀ from (exp_pos _).le)).trans e
  have a' := mul_le_mul_of_nonneg_left start (show 0 ≤ A₁ from (exp_pos _).le)
  have t := Nat.cast_nonneg (α:=ℝ) T.card
  have loss := (mul_le_of_le_one_left (show 0 ≤ m*(ε/(R:ℝ)) by positivity)
    (show A₁ ≤ 1 from factor_le z (by norm_num) z.mr le_rfl)).trans (z.total_error z.mr)
  rw [mul_add] at a'
  dsimp only [A₀,A₁] at a' gain loss
  linarith only [d,a',mul_le_mul_of_nonneg_right loss t,mul_le_mul_of_nonneg_right gain t,
    mul_le_mul_of_nonneg_right (z.total_error le_rfl) t,mul_nonneg ep.le t]

end
end PCF
