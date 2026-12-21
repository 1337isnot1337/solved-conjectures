import Conjectures.MooreGapPair

/-! A degree error in the first layer propagates through all levels. -/

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

theorem size_step (hd : 3 ≤ d) (m : ℕ) : d-2 ≤ (d-1)^(m+1) := by
  rw [pow_succ']
  have h := Nat.one_le_pow m (d-1) (by omega)
  exact le_trans (by omega : d-2 ≤ d-1) (Nat.le_mul_of_pos_right _ h)

theorem above (hd : 3 ≤ d) (hm : 2 ≤ m) (mind : ∀ v, d ≤ G.degree v)
    {u : V} (h : d < G.degree u) :
    T d m + (d-2) ≤ volume G m u := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have one : 1 ≤ d := by omega
  rw [T_two one,vstep]
  have b := lower one mind j u
  have c := (Nat.mul_le_mul_right _ h).trans (count_min mind (j+1) u)
  rw [Nat.succ_mul] at c
  have l := size_step hd j
  rw [show j+1+1 = j+2 by omega] at c
  omega

theorem below (hd : 3 ≤ d) (hm : 2 ≤ m) (maxd : ∀ v, G.degree v ≤ d)
    {u : V} (h : G.degree u < d) :
    volume G m u + (d-2) ≤ T d m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have one : 1 ≤ d := by omega
  rw [T_two one,vstep]
  have b := upper one maxd j u
  have c := Nat.mul_le_mul_right ((d-1)^(j+1)) h
  rw [Nat.succ_mul] at c
  have l := size_step hd j
  have low := count_max maxd (j+1) u
  rw [show j+1+1 = j+2 by omega] at low
  omega

omit [DecidableEq V] in
theorem neighbor (hd : 1 ≤ d) (mind : ∀ v, d ≤ G.degree v) (u : V) :
    ∃ v, G.Adj u v := by
  have sz : 0 < (G.neighborFinset u).card :=
    (hd.trans (mind u)).trans_eq (card_neighborFinset_eq_degree _ _).symm
  obtain ⟨v,hv⟩ := card_pos.mp sz
  exact ⟨v,(G.mem_neighborFinset _ _).mp hv⟩

theorem moore_girth [Nonempty V] (hd : 1 ≤ d) (mind : ∀ v, d ≤ G.degree v)
    (girth : ↑(2*(m+1):ℕ) ≤ G.egirth) : 2*T d m ≤ Fintype.card V := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨v,hv⟩ := neighbor hd mind u
  have l := pair_le girth hv
  have a := lower hd mind m u
  have b := lower hd mind m v
  omega

theorem regular_girth (hd : 3 ≤ d) (hm : 2 ≤ m)
    (mind : ∀ v, d ≤ G.degree v) (girth : ↑(2*(m+1):ℕ) ≤ G.egirth)
    (near : Fintype.card V < 2*T d m + (d-2)) : G.IsRegularOfDegree d := by
  intro u
  by_contra ne
  have one : 1 ≤ d := by omega
  obtain ⟨v,hv⟩ := neighbor one mind u
  have l := pair_le girth hv
  have a := above hd hm mind ((mind u).lt_of_ne (Ne.symm ne))
  have b := lower one mind m v
  omega

end
end MooreGap.EvenWalk
