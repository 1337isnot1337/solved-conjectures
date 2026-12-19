import Conjectures.Erdos866Labels

/-!
The example at n = 12. The recursion selects the smallest unused
summand, keeping larger candidates compatible with every earlier one.
Only a small closed Boolean computation is reduced by the kernel.
-/
namespace E866
open Finset

def search (labels : List ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | k+1, xs => xs.any fun x =>
      search labels k (xs.filter fun y => decide (x < y) && labels.contains (x+y))

theorem complete {labels xs : List ℕ} {S : Finset ℕ} {k : ℕ}
    (hs : S.card = k) (hx : ∀ x ∈ S, x ∈ xs)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ labels) : search labels k xs = true := by
  induction k generalizing S xs with
  | zero => rfl
  | succ k ih =>
    have hpos : S.Nonempty := card_pos.mp (by omega)
    let x := S.min' hpos
    have hxm : x ∈ S := min'_mem _ _
    rw [search, List.any_eq_true]
    refine ⟨x, hx x hxm, ih (S:=S.erase x) ?_ ?_ ?_⟩
    · rw [card_erase_of_mem hxm,hs,Nat.add_sub_cancel]
    · intro y hy
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      have hlt : x < y := lt_of_le_of_ne (min'_le S y hy) hne.symm
      exact List.mem_filter.mpr ⟨hx y hy, by simp [hlt,hp x hxm y hy hne.symm]⟩
    intro a ha b hb hne
    exact hp a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hne

def boundary : List ℕ :=
  [1,2,4,5,6,7,8,10,13,14,16,18,19,20,21,22,23,24]

set_option maxHeartbeats 2000000 in
private theorem checked : search boundary 5 ((List.range 25).filter (fun x => decide (0 < x))) = false := by decide +kernel

theorem sharpness :
    ∃ A ⊆ Icc 1 24, A.card = 18 ∧ ¬Witness A := by
  have hn : boundary.toFinset ⊆ Icc 1 24 := by decide +kernel
  refine ⟨_,hn, by decide +kernel, ?_⟩
  rintro ⟨S,hs,hpos,hp⟩
  apply Bool.false_ne_true
  rw [← checked]
  apply complete (S:=S) hs
  · intro x hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.erase x).card by
      rw [card_erase_of_mem hx,hs]
      decide)
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    have := (mem_Icc.mp (hn (hp y hy x hx hne))).2
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true (hpos x hx)⟩
  intro x hx y hy hne
  exact List.mem_toFinset.mp (hp x hx y hy hne)

end E866
