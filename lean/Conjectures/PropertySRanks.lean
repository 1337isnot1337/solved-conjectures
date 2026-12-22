import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-! # Compatible ranks for singleton intersections

A positive regular bipartite relation has a perfect matching by Hall's
theorem. Removing a matching gives a rank assignment by induction.
-/

noncomputable section
namespace PropertyS
open Finset
open scoped Classical

variable {α : Type} [Fintype α]

theorem factor (n : ℕ) (R : α → α → Prop)
    (hl : ∀ x, #{y | R x y} = n) (hr : ∀ y, #{x | R x y} = n) :
    ∃ rank : α → α → ℕ, (∀ x y, R x y → rank x y < n) ∧
      (∀ x k, k ≤ n → #{y | R x y ∧ rank x y < k} = k) ∧
      (∀ y k, k ≤ n → #{x | R x y ∧ rank x y < k} = k) := by
  induction n generalizing R with
  | zero =>
    refine ⟨fun _ _ => 0,?_,?_,?_⟩
    · intro x y h
      have hp := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      rw [hl] at hp
      exact hp
    · intro x k hk
      simp [Nat.eq_zero_of_le_zero hk]
    · intro y k hk
      simp [Nat.eq_zero_of_le_zero hk]
  | succ n ih =>
    let N (x : α) := univ.filter (R x)
    have hall : ∀ U : Finset α, U.card ≤ (U.biUnion N).card := by
      intro U
      apply le_of_mul_le_mul_right _ (by omega : 0 < n+1)
      apply Finset.card_mul_le_card_mul R
      · intro x hx
        rw [← hl x]
        exact card_le_card (fun y hy => mem_filter.mpr
          ⟨mem_biUnion.mpr ⟨x,hx,hy⟩,(mem_filter.mp hy).2⟩)
      · intro y _
        rw [← hr y]
        exact card_le_card (filter_subset_filter _ (subset_univ _))
    obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,rfl⟩)
    have he (x : α) : R x (e x) := (mem_filter.mp (hs x)).2
    let S := fun x y => R x y ∧ e x ≠ y
    have hl' (x) : #{y | S x y} = n := by
      have h : univ.filter (S x) = (N x).erase (e x) := by
        ext y
        simp [N,S,ne_comm,and_comm]
      rw [h,card_erase_of_mem (show e x ∈ N x from hs x),show (N x).card = n+1 from hl x]
      rfl
    have hr' (y) : #{x | S x y} = n := by
      have h : ({x | S x y} : Finset α) = ({x | R x y} : Finset α).erase (e.symm y) := by
        ext x
        simp [S,Equiv.eq_symm_apply,and_comm]
      have hmem : e.symm y ∈ ({x | R x y} : Finset α) :=
        mem_filter.mpr ⟨mem_univ _,by simpa using he (e.symm y)⟩
      rw [h,card_erase_of_mem hmem,hr]
      rfl
    obtain ⟨g,hg,hgl,hgr⟩ := ih S
      (fun x => Eq.trans (congrArg Finset.card (by ext; simp)) (hl' x))
      (fun y => Eq.trans (congrArg Finset.card (by ext; simp)) (hr' y))
    let rank := fun x y => if e x = y then n else g x y
    have hb (x y) (h : R x y) : rank x y < n+1 := by
      unfold rank
      split
      · omega
      · exact (hg x y ⟨h,by assumption⟩).trans (Nat.lt_succ_self n)
    have hh (k : ℕ) (hk : k ≤ n) (x y) :
        R x y ∧ rank x y < k ↔ S x y ∧ g x y < k := by
      unfold S rank
      split <;> grind
    refine ⟨rank,hb,?_,?_⟩
    · intro x k hk
      by_cases h : k ≤ n
      · refine Eq.trans (congrArg Finset.card ?_) (hgl x k h)
        ext
        simp only [mem_filter, hh k h]
      · rw [show k = n+1 by omega,← hl x] -- compare the underlying sets
        apply congrArg Finset.card
        ext y
        simp only [mem_filter,hl]
        exact and_congr_right fun _ => and_iff_left_of_imp (hb x y)
    · intro y k hk
      by_cases h : k ≤ n
      · refine Eq.trans (congrArg Finset.card ?_) (hgr y k h)
        ext
        simp only [mem_filter, hh k h]
      · rw [show k = n+1 by omega,← hr y]
        apply congrArg Finset.card
        ext x
        simp only [mem_filter,hr]
        exact and_congr_right fun _ => and_iff_left_of_imp (hb x y)

end PropertyS
