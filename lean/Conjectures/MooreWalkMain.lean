import Conjectures.MooreWalkChoice

/-! A single exponent and degree threshold work for both inequalities
once sequences with subpower error have been ruled out. -/

namespace MooreGap.Walk
open Filter SimpleGraph Real

theorem gap {k : ℕ} (hk : 2 ≤ k) (no : Excludes k) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ d : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      ((∀ v, d ≤ G.degree v) → ↑(2*k+1:ℕ) ≤ G.egirth →
        (M d k:ℝ) + (d:ℝ)^η ≤ Fintype.card V) ∧
      ((∀ v, G.degree v ≤ d) → G.ediam ≤ ↑k →
        (Fintype.card V:ℝ) + (d:ℝ)^η ≤ M d k) := by
  classical
  change ∃ η : ℝ, 0 < η ∧ ∀ᶠ d : ℕ in atTop, Assert k d η
  by_contra fail
  have bad (n : ℕ) : ∃ d, max 9 n ≤ d ∧ ¬ Assert k d (exponent n) := by
    by_contra! all
    exact fail ⟨exponent n,exponent_pos n,eventually_atTop.mpr ⟨max 9 n,all⟩⟩
  choose d high counter using bad
  have hd (n : ℕ) : 9 ≤ d n := (le_max_left _ _).trans (high n)
  have grows : Tendsto d atTop atTop := tendsto_atTop_mono
    (fun n => (le_max_right _ _).trans (high n)) tendsto_id
  choose V ft dec ne G adj data tiny large using
    fun n => witness hk (hd n) n (counter n)
  refine @no d V ft dec ne G adj data grows ?_ (Eventually.of_forall large)
  intro ε he
  filter_upwards [exponent_lim.eventually (gt_mem_nhds he)] with n hn
  have one : (1:ℝ) ≤ d n := by exact_mod_cast (show 1 ≤ d n by have := hd n; omega)
  exact (tiny n).trans (rpow_le_rpow_of_exponent_le one hn.le)

end MooreGap.Walk
