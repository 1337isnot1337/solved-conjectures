import Conjectures.PostagePattern

namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

omit [Fintype T]

omit [DecidableEq T] in
theorem Pattern.deficit (hp : Pattern h s) : ∑ a ∈ s, (h - a.card) = h := by
  calc
    _ = s.card*h - h*(s.card-1) := by
      have hs : ∑ a ∈ s, (h-a.card+a.card) = s.card*h := by
        rw [sum_congr rfl (fun i hi => Nat.sub_add_cancel (hp.small i hi).le),sum_const,nsmul_eq_mul,Nat.cast_id]
      rw [sum_add_distrib,hp.size] at hs
      omega
    _ = h := by
      have ht : s.card-1+1 = s.card := by have := hp.many;omega
      have he := congrArg (· * h) ht
      rw [add_mul,one_mul,mul_comm (s.card-1)] at he
      omega

theorem Pattern.large (hp : Pattern h s) (hm : 3 ≤ s.card)
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : h < a.card + b.card := by
  have hu : b ∈ s.erase a := mem_erase.mpr ⟨hne.symm,hb⟩
  have hs := hp.deficit
  rw [← add_sum_erase _ _ ha,← add_sum_erase _ _ hu] at hs
  have ht : 0 < ∑ u ∈ (s.erase a).erase b, (h-u.card) := by
    apply sum_pos
    · intro i hi
      exact Nat.sub_pos_of_lt (hp.small i (mem_erase.mp (mem_erase.mp hi).2).2)
    rw [← card_pos,card_erase_of_mem hu,card_erase_of_mem ha]
    omega
  omega

theorem Pattern.only (hp : Pattern h s) (hm : 3 ≤ s.card)
    {L : Finset T} (hc : L.card = h) (ha : a ∈ s) (hb : b ∈ s)
    (hu : a ⊆ L) (hv : b ⊆ L) : a = b := by
  by_contra hn
  have he := card_le_card (union_subset hu hv)
  rw [card_union_of_disjoint (show Disjoint a b from hp.disjoint ha hb hn),hc] at he
  exact (hp.large hm ha hb hn).not_ge he

theorem Pattern.constant (hp : Pattern h s) (hm : 3 ≤ s.card)
    {L : Finset T} (hc : L.card = h) (f : T → ℤ) :
    ∃ c : ℤ, ∀ a ∈ s, a ⊆ L → ∑ v ∈ a, f v = c := by
  by_cases hh : ∃ a ∈ s, a ⊆ L
  · obtain ⟨b,hb,hu⟩ := hh
    exact ⟨_,fun a ha hv => congrArg (fun t : Finset T => ∑ v ∈ t, f v)
      (hp.only hm hc ha hb hv hu)⟩
  exact ⟨0,fun a ha hu => (hh ⟨a,ha,hu⟩).elim⟩

end
end Postage.Joint
