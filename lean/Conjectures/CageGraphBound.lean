import Conjectures.CageGraphCount
import Conjectures.CageGraphGrowth

namespace MooreGap.Cage.Graph
open Finset SimpleGraph EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

theorem repeats (hd : 3 ≤ d) (reg : G.IsRegularOfDegree d)
    (c : G.Coloring (Fin 2)) (diam : G.ediam ≤ ↑(m+1:ℕ))
    {u v : V} {j n : ℕ} (len : m = j+n+1) (many : 1 < (row G j u v).card) :
    Fintype.card V + 2*(d-1)^n ≤ 2*T d m := by
  have one : 1 ≤ d := by omega
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp many
  let S := ((G.neighborFinset u).erase p.snd).erase q.snd
  have enough : d-2 ≤ S.card := by
    rw [← reg u,← card_neighborFinset_eq_degree,show 2 = 1+1 from rfl,← Nat.sub_sub]
    apply le_trans _ pred_card_le_card_erase
    exact Nat.sub_le_sub_right pred_card_le_card_erase _
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨qdiff,hw⟩ := mem_erase.mp hw
  obtain ⟨pdiff,adj⟩ := mem_erase.mp hw
  have e := (G.mem_neighborFinset _ _).mp adj
  have low : (sector c m v).card + (∑ x, Walk.tailCount G n u w x) ≤ volume G m v := calc
    _ = ∑ x : V, ((if Even m ↔ c v = c x then 1 else 0 : ℕ) +
        Walk.tailCount G n u w x) := by simp [sector,sum_add_distrib]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      by_cases pos : (Walk.away G n u w x).Nonempty
      · rw [row_symm one reg m v x]
        have h := prepend_count e.symm hp hq ne pdiff.symm qdiff.symm len pos
        split <;> omega
      · rw [Walk.tailCount, not_nonempty_iff_eq_empty.mp pos, card_empty, add_zero]
        split
        · exact cover c diam ‹_›
        · exact Nat.zero_le _
  rw [regular_volume one reg] at low
  have sz := sector_card one reg c m v
  have b := Walk.tail_min (d:=d) (fun x => (reg x).ge) n e
  omega

theorem unique_half (hd : 3 ≤ d) (hm : 8 ≤ m) (reg : G.IsRegularOfDegree d)
    (c : G.Coloring (Fin 2)) (diam : G.ediam ≤ ↑(m+1:ℕ))
    (near : 2*(T d m:ℝ) < Fintype.card V + slack d m) {j : ℕ}
    (hj : 2*j ≤ m) (u v : V) : (row G j u v).card ≤ 1 := by
  by_contra! many
  let n := m-j-1
  have small := slack_le hd hm (n:=n) (by unfold n; omega)
  have big : 2*T d m < Fintype.card V + (d-1)^n := by
    exact_mod_cast near.trans_le (add_le_add_right small (Fintype.card V:ℝ))
  have low := repeats hd reg c diam (n:=n) (by unfold n; omega) many
  omega

end
end MooreGap.Cage.Graph
