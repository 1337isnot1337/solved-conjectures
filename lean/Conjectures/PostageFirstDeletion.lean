import Conjectures.PostageOneShift

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


abbrev CaseOne (e : G.Edge) :=
  S × {d : Fin h → Fin m // Meet e.2.1 d} × (Fin n × Fin n)

def arises (e : G.Edge) (ω : G.Ω) (c : G.CaseOne e) :=
  c.1 ≠ e.1 ∧ G.matchLow e c.1 c.2.1.val c.2.2 ω

theorem first_witness (hn : 0 < n) (e : G.Edge) (ω : G.Ω) (he : ¬G.Alone ω e) :
    ∃ c ∈ univ, G.arises e ω c := by
  unfold Alone at he
  push Not at he
  obtain ⟨f,hb,hm,hf⟩ := he
  obtain ⟨r,hr⟩ := G.coincides hn ω hb
  have hd := G.different hn ω hf hb hm
  obtain ⟨i,j,hj⟩ := hm
  have hv : Meet e.2.1 f.2.1 := ⟨i,j,congrArg Prod.snd hj⟩
  exact ⟨(f.1,⟨f.2.1,hv⟩,r),mem_univ _,hd,hr⟩

def RoomOne := n * (Fintype.card S * (h^2 * m^(h-1) * n^2)) ≤ G.M.q

theorem cases_one (hr : G.RoomOne) (e : G.Edge) :
    n * Fintype.card (G.CaseOne e) ≤ G.M.q := by
  refine le_trans ?_ hr
  have hm := meets_bound e.2.1
  rw [num_card] at hm
  simp only [CaseOne,Fintype.card_prod,Fintype.card_fin,sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by
    simpa only [sq] using hm)))

variable [Fintype T]

theorem arises_bound (e : G.Edge) (c : G.CaseOne e) :
    G.M.q * num (fun ω => G.arises e ω c) ≤ Fintype.card G.Ω := by
  by_cases hc : c.1 = e.1
  · rw [num_none (fun _ h => h.1 hc),mul_zero]
    exact Nat.zero_le _
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (num_mono fun _ h => h.2)).trans
    (G.match_bound _ _ _ _ hc)

theorem first_deletion (hn : 0 < n) (hr : G.RoomOne) (e : G.Edge) :
    n * num (fun ω => ¬G.Alone ω e) ≤ Fintype.card G.Ω := by
  have ha := union_cost univ (G.arises e) (G.first_witness hn e)
    (fun c _ => G.arises_bound e c)
  rw [card_univ] at ha
  apply Nat.le_of_mul_le_mul_left _ (Low.positive G.M)
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left n ha).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (G.cases_one hr e)

end
end Postage.Place.Stage
