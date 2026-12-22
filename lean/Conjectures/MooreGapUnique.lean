import Conjectures.MooreGapCard
import Conjectures.MooreGapMatrix

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

theorem inflate (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    {u v : V} {j : ℕ} (many : 1 < (row G j u v).card) :
    ∃ S : Finset V, d-2 ≤ S.card ∧ ∀ w ∈ S, 1 < (row G (j+1) v w).card := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp many
  let S := ((G.neighborFinset u).erase p.snd).erase q.snd
  refine ⟨S,?_,?_⟩
  · rw [← reg u,← card_neighborFinset_eq_degree,show 2 = 1+1 from rfl,← Nat.sub_sub]
    apply le_trans _ pred_card_le_card_erase
    exact Nat.sub_le_sub_right pred_card_le_card_erase _
  intro w hw
  obtain ⟨lp,rp,ep⟩ := mem_row.mp hp
  obtain ⟨lq,rq,eq⟩ := mem_row.mp hq
  obtain ⟨qdiff,hw⟩ := mem_erase.mp hw
  obtain ⟨pdiff,adj⟩ := mem_erase.mp hw
  have e := ((G.mem_neighborFinset _ _).mp adj).symm
  rw [row_symm hd reg (j+1) v w]
  refine one_lt_card.mpr ⟨p.cons e,mem_row.mpr ⟨?_,⟨pdiff.symm,rp⟩,?_⟩,
    q.cons e,mem_row.mpr ⟨?_,⟨qdiff.symm,rq⟩,?_⟩,?_⟩
  · exact Nat.succ_le_succ lp
  · rw [SimpleGraph.Walk.length_cons,Nat.even_add_one,Nat.even_add_one,ep]
  · exact Nat.succ_le_succ lq
  · rw [SimpleGraph.Walk.length_cons,Nat.even_add_one,Nat.even_add_one,eq]
  · simpa using ne

theorem penalty (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (c : G.Coloring (Fin 2)) (diam : G.ediam ≤ ↑(m+1:ℕ))
    (near : 2*T d m < Fintype.card V + (d-2)) (v : V)
    (S : Finset V) (twice : ∀ w ∈ S, 1 < (row G m v w).card) : S.card < d-2 := by
  have low : (sector c m v).card + S.card ≤ volume G m v := calc
    _ = ∑ w : V, ((if Even m ↔ c v = c w then 1 else 0 : ℕ) +
        (if w ∈ S then 1 else 0 : ℕ)) := by simp [sector,sum_add_distrib]
    _ ≤ _ := by
      apply sum_le_sum
      intro w _
      by_cases h : w ∈ S
      · have := twice w h
        simp only [ite_eq_left h]
        split <;> omega
      · simp only [ite_eq_right h,add_zero]
        split
        · exact cover c diam ‹_›
        · exact Nat.zero_le _
  rw [regular_volume hd reg] at low
  have sz := sector_card hd reg c m v
  omega

theorem diam_unique (hd : 3 ≤ d) (reg : G.IsRegularOfDegree d)
    (c : G.Coloring (Fin 2)) (diam : G.ediam ≤ ↑(m+1:ℕ))
    (near : 2*T d m < Fintype.card V + (d-2)) {j : ℕ} (hj : j < m) (u v : V) :
    (row G j u v).card ≤ 1 := by
  by_contra! many
  have one : 1 ≤ d := by omega
  obtain ⟨S,sz,twice⟩ := inflate one reg many
  by_cases eq : j+1 = m
  · rw [eq] at twice
    exact sz.not_gt (penalty one reg c diam near v S twice)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by omega)
  exact (twice w hw).not_ge (diam_unique hd reg c diam near (by omega : j+1 < m) v w)
termination_by m-j

end
end MooreGap.EvenWalk
