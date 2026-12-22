import Conjectures.MooreGapEntry
import Conjectures.MooreGapRange
import Conjectures.MooreGapSmall

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

theorem of_girth [Nonempty V] (hd : 4*m+5 ≤ d) (hm : 2 ≤ m)
    (mind : ∀ v, d ≤ G.degree v) (girth : ↑(2*(m+1):ℕ) ≤ G.egirth)
    (near : Fintype.card V < 2*T d m + (d-2)) :
    2*T d m ≤ Fintype.card V ∧ ∃ c : G.Coloring (Fin 2), Data G d m c 1 := by
  have one : 1 ≤ d := by omega
  have moore := moore_girth one mind girth
  have reg := regular_girth (by omega) hm mind girth near
  obtain ⟨c⟩ := bipartite hd hm reg girth near
  have uniq (j : ℕ) (hj : j < m) (u v : V) := single girth u v j hj.le
  refine ⟨moore,c,reg,balanced one reg c,E_girth one reg c girth,?_,
    diagonal one reg c uniq,binary one reg uniq,commute reg c m⟩
  intro u
  rw [sum_E one reg,one_mul,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast moore))]

theorem of_diam (hd : 4*m+5 ≤ d) (hm : 2 ≤ m) (maxd : ∀ v, G.degree v ≤ d)
    (bip : G.IsBipartite) (diam : G.ediam ≤ ↑(m+1:ℕ))
    (near : 2*T d m < Fintype.card V + (d-2)) :
    Fintype.card V ≤ 2*T d m ∧ ∃ c : G.Coloring (Fin 2), Data G d m c (-1) := by
  have one : 1 ≤ d := by omega
  have moore := moore_diam one maxd bip diam
  obtain ⟨c⟩ := bip
  have reg := regular_diam (by omega) hm maxd c diam near
  have uniq (j : ℕ) (hj : j < m) (u v : V) := diam_unique (by omega) reg c diam near hj u v
  refine ⟨moore,c,reg,balanced one reg c,E_diam one reg c diam,?_,
    diagonal one reg c uniq,binary one reg uniq,commute reg c m⟩
  intro u
  rw [sum_E one reg,neg_one_mul,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast moore))]

end
end MooreGap.EvenWalk
