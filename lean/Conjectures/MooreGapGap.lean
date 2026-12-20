import Conjectures.MooreGapCore

namespace MooreGap.EvenWalk
open SimpleGraph Real Filter

theorem log_gap {m : ℕ} (hm : 2 ≤ m) (no : NoSmall m) :
    ∀ᶠ d : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
      ((∀ v, d ≤ G.degree v) → ↑(2*(m+1):ℕ) ≤ G.egirth →
        2*T d m ≤ Fintype.card V ∧
        ((m = 4 ∨ Fintype.card V ≠ 2*T d m) →
          2*(T d m:ℝ) + logBound d < Fintype.card V)) ∧
      ((∀ v, G.degree v ≤ d) → G.IsBipartite → G.ediam ≤ ↑(m+1:ℕ) →
        Fintype.card V ≤ 2*T d m ∧
        ((m = 4 ∨ Fintype.card V ≠ 2*T d m) →
          (Fintype.card V:ℝ) + logBound d < 2*T d m)) := by
  filter_upwards [no,eventually_ge_atTop (4*m+5)] with d exclude hd
  have one : 1 ≤ d := by omega
  have small := logBound_le (d:=d) (by omega)
  intro V ft dec ne G adj
  constructor
  · intro mind girth
    have moore := moore_girth one mind girth
    refine ⟨moore,?_⟩
    intro allowed
    by_contra! fail
    have near : Fintype.card V < 2*T d m + (d-2) := by
      exact_mod_cast fail.trans_lt (add_lt_add_right small (2*(T d m:ℝ)))
    obtain ⟨c,data⟩ := (of_girth hd hm mind girth near).2
    apply exclude G c 1 abs_one data (size_of_gap hm (by omega)) allowed
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast moore))]
    linarith only [fail]
  · intro maxd bip diam
    have moore := moore_diam one maxd bip diam
    refine ⟨moore,?_⟩
    intro allowed
    by_contra! fail
    have near : 2*T d m < Fintype.card V + (d-2) := by
      exact_mod_cast fail.trans_lt (add_lt_add_right small (Fintype.card V:ℝ))
    obtain ⟨c,data⟩ := (of_diam hd hm maxd bip diam near).2
    apply exclude G c (-1) (by simp) data (size_of_gap hm near) allowed
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast moore))]
    linarith only [fail]

end MooreGap.EvenWalk
