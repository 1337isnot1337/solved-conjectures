import Conjectures.MooreGapLaw

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

omit [DecidableEq V] in
theorem balanced (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (c : G.Coloring (Fin 2))
    (i : Fin 2) : 2 * (univ.filter fun v => c v = i).card = Fintype.card V := by
  have a : ∑ u, ∑ v ∈ G.neighborFinset u, (if c v = i then 1 else 0 : ℕ) =
      ∑ u, ∑ _v ∈ G.neighborFinset u, (if c u = i then 1 else 0 : ℕ) := by
    simp_rw [neighborFinset_eq_filter,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    simp only [adj_comm]
  have b (u : V) : ∑ v ∈ G.neighborFinset u, (if c v = i then 1 else 0 : ℕ) =
      ∑ _v ∈ G.neighborFinset u, (if c u ≠ i then 1 else 0 : ℕ) := by
    apply sum_congr rfl
    intro v hv
    simp only [toggle c ((G.mem_neighborFinset _ _).mp hv)]
  simp_rw [b,sum_const,card_neighborFinset_eq_degree] at a
  have count : ∑ x, (if c x ≠ i then 1 else 0 : ℕ) = ∑ x, (if c x = i then 1 else 0 : ℕ) := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [mul_sum,mul_sum]
    refine Eq.trans ?_ (a.trans ?_) <;> apply sum_congr rfl <;> intro x _ <;> rw [reg x,smul_eq_mul]
  simp only [sum_boole,Nat.cast_id,ne_eq] at count
  have total := card_filter_add_card_filter_not (s := univ) (fun v => c v = i)
  rw [card_univ] at total
  omega

omit [DecidableEq V] in
theorem sector_card (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (c : G.Coloring (Fin 2)) (m : ℕ) (u : V) :
    2*(sector c m u).card = Fintype.card V := by
  have h := balanced hd reg c (c u)
  by_cases e : Even m
  · simpa [sector,e,eq_comm] using h
  · have total := card_filter_add_card_filter_not (s := univ) (fun v => c v = c u)
    rw [card_univ] at total
    have eq : sector c m u = univ.filter fun v => ¬ (c v = c u) := by
      ext v
      simp [sector,e,eq_comm]
    rw [eq]
    omega

end
end MooreGap.EvenWalk
