import Conjectures.MooreGapEdge

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

theorem overlap (hd : 3 ≤ d) (hm : 2 ≤ m)
    (reg : G.IsRegularOfDegree d) (girth : ↑(2*(m+1):ℕ) ≤ G.egirth)
    (near : Fintype.card V < 2*T d m + (d-2)) (u v : V) :
    ∃ p : G.Walk u v, p.length ≤ 2*m := by
  by_contra fail
  have uniq := girth_le_one (k:=m) (G:=G)
    ((Nat.cast_le.mpr (show 2*m+1 ≤ 2*(m+1) by omega)).trans girth)
  have each (w : V) : (ball G m u w).card + (ball G m v w).card ≤ 1 := by
    have a := uniq u w
    have b := uniq v w
    by_contra! h
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (ball G m u w).card by omega)
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (ball G m v w).card by omega)
    have lp := (MooreGap.Walk.mem_ball.mp hp).1
    have lq := (MooreGap.Walk.mem_ball.mp hq).1
    refine fail ⟨p.append q.reverse,?_⟩
    rw [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse]
    omega
  have pair : MooreGap.Walk.volume G m u + MooreGap.Walk.volume G m v ≤ Fintype.card V := by
    simpa [MooreGap.Walk.volume,sum_add_distrib] using sum_le_sum (s:=univ) (fun w _ => each w)
  have sum (x : V) : MooreGap.Walk.volume G m x = T d m + T d (m-1) := by
    obtain _|n := m
    · omega
    have eq : MooreGap.Walk.volume G (n+1) x = volume G (n+1) x + volume G n x := by
      simp only [MooreGap.Walk.volume,volume,row_pair,sum_add_distrib]
    rw [eq,regular_volume (by omega) reg,regular_volume (by omega) reg,Nat.add_sub_cancel]
  rw [sum u,sum v] at pair
  have big := term_le d (show 1 ≤ m-1 by omega)
  rw [pow_one] at big
  omega

theorem budget (hd : 4*m+5 ≤ d) (hm : 2 ≤ m)
    {e : ℕ} (small : e < d-2) : (4*m+1)*e < T d m := by
  have l := term_le d (show 2 ≤ m from hm)
  rw [sq] at l
  have left : 4*m+1 ≤ d-1 := by omega
  have right : e < d-1 := by omega
  exact (lt_of_le_of_lt (Nat.mul_le_mul_right _ left)
    (Nat.mul_lt_mul_of_pos_left right (by omega))).trans_le l

theorem bipartite [Nonempty V] (hd : 4*m+5 ≤ d) (hm : 2 ≤ m)
    (reg : G.IsRegularOfDegree d) (girth : ↑(2*(m+1):ℕ) ≤ G.egirth)
    (near : Fintype.card V < 2*T d m + (d-2)) : G.IsBipartite := by
  obtain ⟨o⟩ := ‹Nonempty V›
  have pos : 1 ≤ d := by omega
  have bound := moore_girth pos (fun v => (reg v).ge) girth
  let e := Fintype.card V - 2*T d m
  have eq : Fintype.card V = 2*T d m + e := by unfold e; omega
  have tiny := budget hd hm (show e < d-2 by omega)
  have size (u : V) : (reach G m u).card = T d m :=
    (reach_size girth u).trans (regular_volume pos reg m u)
  choose p hp using overlap (by omega) hm reg girth near o
  refine ⟨Coloring.mk (fun u => if Even (p u).length then 0 else 1) ?_⟩
  intro u v huv
  have lim : ((p u).append ((p v).reverse.cons huv)).length * e < Fintype.card V := by
    rw [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_reverse]
    exact (Nat.mul_le_mul_right e (by have := hp u; have := hp v; omega :
      (p u).length + ((p v).length+1) ≤ 4*m+1)).trans_lt (by omega)
  have parity := closed_even (reach G m) size (fun _ _ => disjoint_reach girth) eq _ lim
  rw [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_reverse] at parity
  simp only [Nat.even_iff] at parity ⊢
  split_ifs <;> omega

end
end MooreGap.EvenWalk
