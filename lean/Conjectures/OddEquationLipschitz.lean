import Conjectures.OddEquationStatistic

namespace OddEquation.Law
open Finset
noncomputable section

open scoped Classical
variable (e : Law) {r n : ℕ} {p q : Paint r n}

def loss (r : ℕ) := (r:ℝ)*(e.d+1)
def slack (r : ℕ) := (r:ℝ)*(e.d+1)^2

theorem loss_nonneg (r : ℕ) : 0 ≤ e.loss r := by unfold loss;positivity

theorem slack_nonneg (r : ℕ) : 0 ≤ e.slack r := by unfold slack;positivity

theorem stat_le (hp : Distribution p) (hq : Distribution q) {j : Fin n}
    (ho : Off j p q) : |e.stat p - e.stat q| ≤ e.loss r := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  rw [stat,stat,← sub_div,abs_div,abs_of_pos (pow_pos hn _),div_le_iff₀ (by positivity)]
  have hb (c : Fin r) : |(∑ x ∈ e.simple n, e.ticket x c p) -
      (∑ x ∈ e.simple n, e.ticket x c q)| ≤ ((e.d:ℝ)+1)*n^(e.d-1) := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun x _ => e.ticket_change hp hq ho x c).trans
    rw [sum_boole]
    have hs : ((e.simple n).filter fun x => ∃ i, x i = j) ⊆ e.hits j :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    exact_mod_cast (card_le_card hs).trans (e.hits_le j)
  rw [tally,tally,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun c _ => hb c).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,loss,mul_assoc]

theorem tally_range (hp : Distribution p) (s : Finset (e.Tuple n)) :
    0 ≤ e.tally s p ∧ e.tally s p ≤ (r:ℝ)*s.card := by
  constructor
  · exact sum_nonneg fun c _ => sum_nonneg fun x _ => (e.ticket_unit hp x c).1
  · apply (sum_le_sum fun c _ => sum_le_sum fun x _ => (e.ticket_unit hp x c).2).trans
    simp

theorem tally_repeats (hp : Distribution p) :
    0 ≤ e.tally (e.repeats n) p / (n:ℝ)^(e.d-1) ∧
      e.tally (e.repeats n) p / (n:ℝ)^(e.d-1) ≤ e.slack r := by
  obtain ⟨hl,hu⟩ := e.tally_range hp (e.repeats n)
  refine ⟨by positivity,?_⟩
  by_cases hn : n = 0
  · have hd : e.d-1 ≠ 0 := by have := e.lower;omega
    simpa only [hn,Nat.cast_zero,zero_pow hd,div_zero] using e.slack_nonneg r
  rw [div_le_iff₀ (by positivity),slack,mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast e.repeats_le n) (by positivity))

end
end OddEquation.Law
