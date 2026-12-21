import Conjectures.MooreGapChoice

namespace MooreGap.EvenWalk
open Filter SimpleGraph Real

theorem gap {m : ℕ} (hm : 2 ≤ m) (no : Excludes m) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ d : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      ((∀ v, d ≤ G.degree v) → ↑(2*(m+1):ℕ) ≤ G.egirth →
        2*(T d m:ℝ) + (d:ℝ)^η ≤ Fintype.card V) ∧
      ((∀ v, G.degree v ≤ d) → G.IsBipartite → G.ediam ≤ ↑(m+1:ℕ) →
        (Fintype.card V:ℝ) + (d:ℝ)^η ≤ 2*T d m) := by
  classical
  change ∃ η : ℝ, 0 < η ∧ ∀ᶠ d : ℕ in atTop, Assert m d η
  by_contra fail
  have bad (n : ℕ) : ∃ d, max (4*m+5) n ≤ d ∧ ¬ Assert m d (Walk.exponent n) := by
    by_contra! all
    exact fail ⟨Walk.exponent n,Walk.exponent_pos n,eventually_atTop.mpr ⟨max (4*m+5) n,all⟩⟩
  choose d high counter using bad
  have hd (n : ℕ) : 4*m+5 ≤ d n := (le_max_left _ _).trans (high n)
  have pos (n : ℕ) : 0 < d n := by have := hd n; omega
  have grows : Tendsto d atTop atTop := tendsto_atTop_mono
    (fun n => (le_max_right _ _).trans (high n)) tendsto_id
  choose V ft dec ne G adj c σ sign data tiny large using
    fun n => witness hm (hd n) n (counter n)
  refine @no d V ft dec ne G adj c σ pos sign data grows ?_ (Eventually.of_forall large)
  intro ε he
  filter_upwards [Walk.exponent_lim.eventually (gt_mem_nhds he)] with n hn
  have one : (1:ℝ) ≤ d n := Nat.one_le_cast.mpr (pos n)
  exact (tiny n).trans (rpow_le_rpow_of_exponent_le one hn.le)

end MooreGap.EvenWalk
