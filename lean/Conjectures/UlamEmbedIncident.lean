import Conjectures.UlamEmbedRows

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Embed
variable [Fintype V] [DecidableEq V] {R Q : System V} {N t L z W b a A : ℝ}

def meetRows (R : System V) (H : Finset V) := R.filter fun e => ∃ x ∈ H, x ∈ e

theorem incident_bound (r : Pairs R) (H : Finset V) :
    ∑ x ∈ H, (degree R x:ℝ) ≤ 2*((meetRows R H).card:ℝ) := by
  have q : Pairs (meetRows R H) := r.mono (filter_subset _ _)
  have e (x) (hx : x ∈ H) : degree R x = degree (meetRows R H) x := by
    unfold degree meetRows
    congr 1
    ext a
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1,x,hx,h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have h : ∑ x ∈ H, degree R x ≤ 2*(meetRows R H).card := by
    rw [sum_congr rfl e,← q.total]
    exact sum_le_sum_of_subset (subset_univ _)
  exact_mod_cast h

omit [DecidableEq V] in
theorem incident_pad (s : Scale V N t L z W b) :
    N^980 ≤ (↑⌈N^980⌉₊:ℝ) ∧ (↑⌈N^980⌉₊:ℝ) ≤ 2*N^980 ∧ ⌈N^980⌉₊ ≤ Fintype.card V := by
  have e := Nat.ceil_lt_add_one (show 0 ≤ N^980 by positivity)
  have h : 1 ≤ N^980 := one_le_pow₀ s.one
  have f : (↑⌈N^980⌉₊:ℝ) ≤ 2*N^980 := by linarith
  refine ⟨Nat.le_ceil _,f,?_⟩
  have g : (↑⌈N^980⌉₊:ℝ) ≤ Fintype.card V := by
    rw [s.card]
    linarith only [f,h,s.room (by decide : 980 < 1000)]
  exact_mod_cast g

theorem heavy_many (s : Scale V N t L z W b) (r : Pairs R) {H : Finset V}
    (many : N^980 ≤ (H.card:ℝ)) (heavy : ∀ x ∈ H, N^690 ≤ (degree R x:ℝ)) :
    N^1658 ≤ ((meetRows R H).card:ℝ) := by
  have h := (sum_le_sum heavy).trans (incident_bound r H)
  rw [sum_const,nsmul_eq_mul] at h
  have g := (mul_le_mul_of_nonneg_right many (show 0 ≤ N^690 by positivity)).trans h
  rw [← pow_add] at g
  linarith only [g,s.room (by decide : 1658 < 980+690),show 0 ≤ N^1658 by positivity]

end Embed

end
end Ulam
