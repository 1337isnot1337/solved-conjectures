import StarFirstAnyValue
import StarFirstAnyEligible
import StarFirstAnyReach
import StarFirstAnyCount
import StarFirstAnyPairs

/-!
# Generalized stars splitting at 1 and b

Upper bound on the size of an obstructing relation when b ≥ 3 and
the second split is at or after the middle, with c ≥ 2 points left.
The fourth term is needed only for c = b with b odd.
-/

namespace Stars.FirstAny
open Finset

variable {r n b c : ℕ} {R : Finset (Fin r → Fin n)} {d : ℕ → ℕ}

theorem obstruction_bound (size : r = b+c) (low : 3 ≤ b) (two : 2 ≤ c) (cb : c ≤ b)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : d 1 * d b < n) (obs : Obstructing R d) :
    R.card ≤ bound r n b c (d 1) (d b) := by
  by_contra! large
  unfold bound at large
  simp only [max_lt_iff] at large
  obtain ⟨⟨ld, la⟩, lb, last⟩ := large
  have ha := ((active 1).mp (by simp)).2.2
  have hb := ((active b).mp (by simp)).2.2
  have h : Hyp R b c (d 1) (d b) := ⟨size, low, two, cb, ha, hb, small, ld, la, lb⟩
  have f := first_facts h pos active obs
  rcases cb.eq_or_lt with eq | lt
  · subst c
    obtain ⟨odd, estimate⟩ := middle_bound h f (no_two_steps h f)
    rw [ite_eq_left ⟨rfl, odd⟩] at last
    exact last.not_ge estimate
  exact late_bound h f lt (target_bound h f)

end Stars.FirstAny
