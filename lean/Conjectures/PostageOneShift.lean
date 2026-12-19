import Conjectures.PostageBuckets
import Conjectures.PostageAverage

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def bump (a : T) (z : G.LowDigit) : G.Ω := (fun b => if b = a then z else 0,0)

theorem raised (ω : G.Ω) (u : S) (d : Fin h → Fin m) (i : Fin h) (z : G.LowDigit) :
    G.lowSum (ω+G.bump (G.P.team u i) z).1 u d = G.lowSum ω.1 u d + z := by
  simp only [lowSum,Prod.fst_add,Pi.add_apply,bump,sum_add_distrib,← add_assoc]
  congr 1
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  exact ite_eq_right fun he => hj ((G.P.team u).injective he)

theorem unchanged (ω : G.Ω) (v : S) (d : Fin h → Fin m) (a : T)
    (ha : ∀ j, a ≠ G.P.team v j) (z : G.LowDigit) :
    G.lowSum (ω+G.bump a z).1 v d = G.lowSum ω.1 v d := by
  simp [lowSum,bump,fun j => (ha j).symm]

def matchLow (e : G.Edge) (u : S) (d : Fin h → Fin m) (r : Fin n × Fin n) (ω : G.Ω) :=
  G.lowSum ω.1 u d + r.1.val = G.lowSum ω.1 e.1 e.2.1 + r.2.val

theorem coincides (hn : 0 < n) (ω : G.Ω) {e f : G.Edge}
    (he : G.bucket ω f = G.bucket ω e) :
    ∃ r, G.matchLow e f.1 f.2.1 r ω := by
  obtain ⟨i,hi⟩ := G.remainder hn ω e
  obtain ⟨j,hj⟩ := G.remainder hn ω f
  rw [he] at hj
  have hz : G.value ω f + i.val = G.value ω e + j.val := by omega
  refine ⟨(i,j),?_⟩
  unfold matchLow
  rw [← G.low,← G.low,← Nat.cast_add,← Nat.cast_add,hz]

variable [Fintype T]

theorem match_bound (e : G.Edge) (u : S) (d : Fin h → Fin m) (r : Fin n × Fin n)
    (hu : u ≠ e.1) : num (G.matchLow e u d r) * G.M.q ≤ Fintype.card G.Ω := by
  obtain ⟨i,hi⟩ := G.fresh hu
  conv_lhs => rhs; rw [← ZMod.card G.M.q]
  apply shift_bound (G.bump (G.P.team u i))
  intro ω j k hj hk
  unfold matchLow at hj hk
  rw [G.raised,G.unchanged _ _ _ _ hi] at hj hk
  exact add_left_cancel (add_right_cancel (hj.trans hk.symm))

end
end Postage.Place.Stage
