import GPPairDefs

/-! # Initial segments after deleting the first vertex of a Hamilton path -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}

/-- The first i vertices after the initial vertex q. -/
def leftEnd (r : V → ℕ) (q : V) (i : ℕ) := (front r (i+1)).erase q

theorem mem_leftEnd (ord : PathOrder U univ r) (q : V) (first : r q = 0) {i : ℕ} {x : V} :
    x ∈ leftEnd r q i ↔ 1 ≤ r x ∧ r x < i+1 := by
  have same : x = q ↔ r x = r q := ⟨congrArg r, ord.inj x (mem_univ _) q (mem_univ _)⟩
  rw [leftEnd, mem_erase, mem_front, Ne, same, first]
  omega

theorem leftEnd_order (ord : PathOrder U univ r) (q : V) (first : r q = 0)
    {i : ℕ} (size : i+1 ≤ Fintype.card V) :
    PathOrder U (leftEnd r q i) (fun x => r x - 1) :=
  middle_order ord _ 1 (i+1) (by omega) size (fun _ => mem_leftEnd ord q first)

theorem card_leftEnd (ord : PathOrder U univ r) (q : V) (first : r q = 0)
    {i : ℕ} (size : i+1 ≤ Fintype.card V) : (leftEnd r q i).card = i := by
  have h : q ∈ front r (i+1) := mem_front.mpr (by omega)
  rw [leftEnd, card_erase_of_mem h, card_front ord _ size, Nat.add_sub_cancel]

end GPInterval.Rank.Pair
