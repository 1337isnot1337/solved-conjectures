import Conjectures.CageGraphGrowth

namespace MooreGap.Cage.Graph
open Finset SimpleGraph EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

theorem regular_of_girth (hd : 3 ≤ d) (hm : 8 ≤ m)
    (mind : ∀ v, d ≤ G.degree v) (girth : ↑(2*(m+1):ℕ) ≤ G.egirth)
    (near : (Fintype.card V:ℝ) < 2*T d m + slack d m) : G.IsRegularOfDegree d := by
  have small : Fintype.card V < 2*T d m + (d-1)^(m-1) := by
    exact_mod_cast near.trans_le (add_le_add_right (slack_le hd hm (n:=m-1) (by omega)) (2*(T d m:ℝ)))
  intro u
  by_contra ne
  obtain ⟨v,hv⟩ := neighbor (by omega) mind u
  have l := pair_le girth hv
  have a := grow_girth hd (m:=m) (by omega) mind ((mind u).lt_of_ne (Ne.symm ne))
  have b := lower (by omega) mind m v
  omega

theorem regular_of_diam (hd : 3 ≤ d) (hm : 8 ≤ m) (maxd : ∀ v, G.degree v ≤ d)
    (c : G.Coloring (Fin 2)) (diam : G.ediam ≤ ↑(m+1:ℕ))
    (near : 2*(T d m:ℝ) < Fintype.card V + slack d m) : G.IsRegularOfDegree d := by
  have small : 2*T d m < Fintype.card V + (d-1)^(m-1) := by
    exact_mod_cast near.trans_le (add_le_add_right (slack_le hd hm (n:=m-1) (by omega)) (Fintype.card V:ℝ))
  have ge := term_le d (show 0 ≤ m by omega)
  rw [pow_zero] at ge
  have le := term_le d (show m-1 ≤ m by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have conn := G.preconnected_of_ediam_ne_top (diam.trans_lt (ENat.natCast_lt_top _)).ne
  intro u
  by_contra ne
  obtain ⟨v,hv⟩ := conn.exists_adj_of_nontrivial u
  have l := diam_sum c diam hv
  have a := shrink_diam hd (m:=m) (by omega) maxd ((maxd u).lt_of_ne ne)
  have b := upper (by omega) maxd m v
  omega

end
end MooreGap.Cage.Graph
