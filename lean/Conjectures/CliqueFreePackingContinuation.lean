import Conjectures.CliqueFreePackingInitial

/-!
# Iteration from an available local extension

The input concerns one finite step at an arbitrary time before T.
It only needs to handle a present state with the established prefix
bounds. The induction keeps a history long enough to reconstruct
those bounds after the new step, for exactly the surviving resources.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Iteration
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {parts : B → Finset V} {K θ Λ μ g E δ : ℝ} {T n : ℕ}

structure State (G : SimpleGraph V) (parts : B → Finset V) (D : B → Board k V)
    (x : Cell B k V → ℝ) (θ Λ μ g E : ℝ) (n : ℕ) : Prop where
  parts_eq : ∀ t, (D t).part = parts t
  safe : SafeOld G D
  cells : ∀ i, 0 ≤ x i ∧ (i ∈ support D i.1 ↔ 0 < x i) ∧
    (0 < x i → x i ≤ μ ∧ load (boardNeighbors G D) x i ≤ Λ)
  history : ∀ t, Nonempty (Prefix (2*(g+1)) Λ θ E n D x t)

def Extends (G : SimpleGraph V) (parts : B → Finset V) (k : ℕ)
    (θ Λ μ g E : ℝ) (T : ℕ) :=
  ∀ n < T, ∀ (D : B → Board k V) (x : Cell B k V → ℝ),
    State G parts D x θ Λ μ g E n →
    ∃ D' y, Step G D D' x y k θ (survival θ n) Λ μ g E

theorem History.extend {D : ℕ → B → Board k V} {x : ℕ → Cell B k V → ℝ}
    {D' : B → Board k V} {y : Cell B k V → ℝ}
    (h : History G D x K θ Λ μ g E n)
    (step : Step G (D n) D' (x n) y K θ (survival θ n) Λ μ g E) :
    History G (fun j => if j ≤ n then D j else D')
      (fun j => if j ≤ n then x j else y) K θ Λ μ g E (n+1) := by
  refine ⟨?_,?_⟩
  · simpa only [ite_eq_left (Nat.zero_le n)] using h.start
  intro j hj
  rw [ite_eq_left (Nat.le_of_lt_succ hj),ite_eq_left (Nat.le_of_lt_succ hj)]
  by_cases hn : j < n
  · rw [ite_eq_left (show j+1 ≤ n from hn),ite_eq_left (show j+1 ≤ n from hn)]
    exact h.step j hn
  have eq : j = n := by omega
  subst j
  rw [ite_eq_right (Nat.not_succ_le_self n),ite_eq_right (Nat.not_succ_le_self n)]
  exact step

theorem histories (parts_ok : ∀ v, ∃! t, v ∈ parts t) (deg : Degree G δ)
    (hk : 0 < k) (size : ∀ t, (parts t).card = k)
    (scale : 1000*exp (2*(g+1))*δ ≤ (k:ℝ)*Λ) (ht : θ < 1)
    (hμ : 1/(k:ℝ) ≤ μ) (hΛ : δ/(k:ℝ) ≤ Λ)
    (advance : Extends G parts k θ Λ μ g E T) (hn : n ≤ T) :
    ∃ (D : ℕ → B → Board k V) (x : ℕ → Cell B k V → ℝ),
      History G D x k θ Λ μ g E n ∧ State G parts (D n) (x n) θ Λ μ g E n := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  induction n with
  | zero =>
    let D := full parts size
    have hp : ∀ v, ∃! t, v ∈ (D t).part := parts_ok
    have h : History G (fun _ => D) (fun _ => uniform D) k θ Λ μ g E 0 :=
      ⟨uniform_start parts_ok deg hk size scale,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
    exact ⟨_,_,h,fun _ => rfl,full_safe G size,
      fun i => ⟨(uniform_bounds D i).1,uniform_active hk D i,fun _ =>
        ⟨(uniform_bounds D i).2.trans hμ,(uniform_load hp deg i).trans hΛ⟩⟩,
      h.prefixOfSteps hK ht⟩
  | succ n ih =>
    obtain ⟨D,x,h,state⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨D',y,step⟩ := advance n hn (D n) (x n) state
    have next := h.extend step
    refine ⟨_,_,next,?_,?_,?_,next.prefixOfSteps hK ht⟩
    · rw [ite_eq_right (Nat.not_succ_le_self n)]
      exact fun t => (step.parts t).trans (state.parts_eq t)
    · rw [ite_eq_right (Nat.not_succ_le_self n)]
      exact step.safe
    simp only [ite_eq_right (Nat.not_succ_le_self n)]
    exact step.cells

theorem exists_finished (parts_ok : ∀ v, ∃! t, v ∈ parts t) (deg : Degree G δ)
    (hk : 0 < k) (size : ∀ t, (parts t).card = k)
    (scale : 1000*exp (2*(g+1))*δ ≤ (k:ℝ)*log δ) (ht : θ < 1)
    (hμ : 1/(k:ℝ) ≤ μ) (hΛ : δ/(k:ℝ) ≤ log δ)
    (hδ : 0 ≤ δ) (hcap : δ^(3/4:ℝ)*μ ≤ 1)
    (advance : Extends G parts k θ (log δ) μ g E T) :
    ∃ (D : B → Board k V) (x : Cell B k V → ℝ), Finished (2*(g+1)) δ θ E T G parts D x := by
  obtain ⟨D,x,_,st⟩ := histories parts_ok deg hk size scale ht hμ hΛ advance le_rfl
  refine ⟨D T,x T,st.parts_eq,st.safe,fun i => (st.cells i).1,?_,?_,st.history⟩
  · intro i
    obtain ⟨nn,_,cap⟩ := st.cells i
    rcases nn.eq_or_lt with e|e
    · rw [← e,mul_zero]
      exact zero_le_one
    exact le_trans (mul_le_mul_of_nonneg_left (cap e).1 (by positivity)) hcap
  exact fun _ i _ hi => ((st.cells i).2.2 hi).2

end
end CliqueFreePacking.Drift
