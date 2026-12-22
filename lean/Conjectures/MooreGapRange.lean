import Conjectures.MooreGapLaw
import Conjectures.MooreGapLarge

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

theorem diam_sum (c : G.Coloring (Fin 2)) (diam : G.ediam ≤ ↑(m+1:ℕ))
    {u v : V} (h : G.Adj u v) : Fintype.card V ≤ volume G m u + volume G m v :=
  (sector_pair c h m).symm.trans_le (Nat.add_le_add (sector_le c diam u) (sector_le c diam v))

theorem moore_diam (hd : 1 ≤ d) (maxd : ∀ v, G.degree v ≤ d)
    (bip : G.IsBipartite) (diam : G.ediam ≤ ↑(m+1:ℕ)) : Fintype.card V ≤ 2*T d m := by
  obtain ⟨c⟩ := bip
  by_cases h : Nontrivial V
  · obtain ⟨u⟩ := (inferInstance : Nonempty V)
    have conn := G.preconnected_of_ediam_ne_top (diam.trans_lt (ENat.natCast_lt_top _)).ne
    obtain ⟨v,hv⟩ := conn.exists_adj_of_nontrivial u
    have h := diam_sum c diam hv
    have a := upper hd maxd m u
    have b := upper hd maxd m v
    omega
  · have one := Fintype.card_le_one_iff_subsingleton.mpr (not_nontrivial_iff_subsingleton.mp h)
    have ge := term_le d (show 0 ≤ m from Nat.zero_le m)
    rw [pow_zero] at ge
    omega

theorem regular_diam (hd : 3 ≤ d) (hm : 2 ≤ m) (maxd : ∀ v, G.degree v ≤ d)
    (c : G.Coloring (Fin 2)) (diam : G.ediam ≤ ↑(m+1:ℕ))
    (near : 2*T d m < Fintype.card V + (d-2)) : G.IsRegularOfDegree d := by
  have ge := term_le d (show 1 ≤ m by omega)
  rw [pow_one] at ge
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have conn := G.preconnected_of_ediam_ne_top (diam.trans_lt (ENat.natCast_lt_top _)).ne
  intro u
  by_contra ne
  obtain ⟨v,hv⟩ := conn.exists_adj_of_nontrivial u
  have l := diam_sum c diam hv
  have a := below hd hm maxd ((maxd u).lt_of_ne ne)
  have b := upper (by omega) maxd m v
  omega

end
end MooreGap.EvenWalk
