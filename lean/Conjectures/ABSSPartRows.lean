import Conjectures.ABSSDefs

namespace ABSS
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

theorem group_subsets {B : ℕ} (hb : 0 < B) (S : Finset V) (big : B ≤ S.card) :
    ∃ g : V → V, (∀ x ∈ S, g x ∈ S) ∧
      ∀ x ∈ S, B ≤ (S.filter fun i => g i = g x).card ∧
        (S.filter fun i => g i = g x).card ≤ 2*B := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  by_cases small : S.card ≤ 2*B
  · obtain ⟨x,m⟩ := card_pos.mp (hb.trans_le big)
    exact ⟨fun _ => x,fun _ _ => m,fun _ _ => by simpa using And.intro big small⟩
  obtain ⟨U,sub,size⟩ := exists_subset_card_eq big
  obtain ⟨u,mu⟩ := card_pos.mp (show 0 < U.card by omega)
  have lt : S \ U ⊂ S := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (sub mu))).2 mu⟩
  obtain ⟨f,inside,c⟩ := ih _ lt (by rw [card_sdiff_of_subset sub]; omega)
  let g := fun x => if x ∈ U then u else f x
  have left (x) (m : x ∈ U) : g x = u := ite_eq_left m
  have right (x) (m : x ∈ S) (o : x ∉ U) : g x = f x ∧ f x ≠ u := by
    have no := (mem_sdiff.mp (inside x (mem_sdiff.mpr ⟨m,o⟩))).2
    exact ⟨ite_eq_right o,fun e => no (e ▸ mu)⟩
  refine ⟨g,?_,?_⟩
  · intro x m
    by_cases z : x ∈ U
    · rw [left x z]; exact sub mu
    rw [(right _ m z).1]
    exact sdiff_subset (inside x (mem_sdiff.mpr ⟨m,z⟩))
  intro x m
  by_cases z : x ∈ U
  · have eq : (S.filter fun i => g i = g x) = U := by
      ext i
      rw [mem_filter,left x z]
      constructor
      · rintro ⟨l,h⟩
        by_contra o
        exact (right _ l o).2 ((right _ l o).1.symm.trans h)
      exact fun h => ⟨sub h,left _ h⟩
    rw [eq,size]
    omega
  have eq : (S.filter fun i => g i = g x) = ((S \ U).filter fun i => f i = f x) := by
    ext i
    rw [mem_filter,mem_filter,mem_sdiff,(right _ m z).1]
    constructor
    · rintro ⟨l,h⟩
      have o : i ∉ U := fun a => (right _ m z).2 (h.symm.trans (left _ a))
      exact ⟨⟨l,o⟩,(right _ l o).1.symm.trans h⟩
    rintro ⟨⟨l,o⟩,h⟩
    exact ⟨l,(right _ l o).1.trans h⟩
  rw [eq]
  exact c _ (mem_sdiff.mpr ⟨m,z⟩)

/-- Repeatedly take blocks of B rows and leave the remainder with the
last block, allowing unused group names. -/
theorem grouping [Fintype V] {B : ℕ} (hb : 0 < B) (hn : B ≤ Fintype.card V) :
    ∃ g : V → V, (∀ A, ((univ.filter fun x => g x = A).card:ℝ) ≤ 2*B) ∧
      (∀ x, (B:ℝ) ≤ (univ.filter fun y => g y = g x).card) := by
  obtain ⟨g,_,w⟩ := group_subsets (V:=V) hb univ (by rw [card_univ]; exact hn)
  refine ⟨g,?_,fun x => by exact_mod_cast (w x (mem_univ _)).1⟩
  intro A
  rcases (univ.filter fun x => g x = A).eq_empty_or_nonempty with e|⟨x,h⟩
  · rw [e,card_empty,Nat.cast_zero]; positivity
  rw [← (mem_filter.mp h).2]
  exact_mod_cast (w x (mem_univ _)).2
end
end ABSS
