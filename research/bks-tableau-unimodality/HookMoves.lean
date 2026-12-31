import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

/-!
# Distinct sums of edge lengths in a bipartite matching

Each source p can use some of the targets b below p. Its edge to b
has weight p - b. A matching assigns each used target its source
label and leaves every other target at its initial label.
-/

namespace HookAudit.Moves
open Finset

variable {P H : Finset ℕ} {A : ℕ → Finset ℕ} {f : ℕ → ℕ}

structure Board (P H : Finset ℕ) (A : ℕ → Finset ℕ) : Prop where
  apart : Disjoint P H
  edge : ∀ p ∈ P, ∀ b ∈ A p, b ∈ H ∧ b < p

structure Matching (P H : Finset ℕ) (A : ℕ → Finset ℕ) (f : ℕ → ℕ) : Prop where
  inj : Set.InjOn f H
  ok : ∀ b ∈ H, f b = b ∨ f b ∈ P ∧ b ∈ A (f b)

def score (H : Finset ℕ) (f : ℕ → ℕ) := ∑ b ∈ H, (f b - b)

private theorem stays {p : ℕ} (m : Matching P H A f) : Matching (insert p P) H A f := by
  refine ⟨m.inj,fun b hb => ?_⟩
  exact (m.ok b hb).imp_right fun e => ⟨mem_insert_of_mem e.1,e.2⟩

private theorem extend {p b : ℕ} (d : Board (insert p P) H A)
    (top : ∀ x ∈ P, x < p) (m : Matching P H A f) (e : b ∈ A p) :
    Matching (insert p P) H A (Function.update f b p) := by
  have ne (y : ℕ) (hy : y ∈ H) : f y ≠ p := by
    rcases m.ok y hy with h|h
    · rw [h]
      exact fun z => disjoint_left.mp d.apart (mem_insert_self _ _) (z ▸ hy)
    exact (top _ h.1).ne
  constructor
  · intro x hx y hy h
    by_cases i : x = b
    · subst x
      by_contra t
      rw [Function.update_self,Function.update_of_ne (Ne.symm t)] at h
      exact ne y hy h.symm
    by_cases j : y = b
    · subst y
      rw [Function.update_of_ne i,Function.update_self] at h
      exact (ne x hx h).elim
    rw [Function.update_of_ne i,Function.update_of_ne j] at h
    exact m.inj hx hy h
  · intro y hy
    by_cases i : y = b
    · subst y
      rw [Function.update_self]
      exact Or.inr ⟨mem_insert_self _ _,e⟩
    rw [Function.update_of_ne i]
    exact (stays m).ok y hy

private theorem increase {p b : ℕ} (d : Board (insert p P) H A)
    (top : ∀ x ∈ P, x < p) (m : Matching P H A f) (e : b ∈ A p) :
    f b < p ∧ score H (Function.update f b p) + f b = score H f + p := by
  obtain ⟨hb,h⟩ := d.edge p (mem_insert_self _ _) b e
  have x : b ≤ f b ∧ f b < p := by
    rcases m.ok b hb with r|r
    · exact ⟨r.ge,r.trans_lt h⟩
    exact ⟨(d.edge _ (mem_insert_of_mem r.1) _ r.2).2.le,top _ r.1⟩
  have eq : (∑ y ∈ H.erase b, (Function.update f b p y - y)) =
      ∑ y ∈ H.erase b, (f y - y) := by
    refine sum_congr rfl fun y hy => ?_
    rw [Function.update_of_ne (mem_erase.mp hy).1]
  refine ⟨x.2,?_⟩
  unfold score
  rw [← add_sum_erase H _ hb,← add_sum_erase H (fun y => f y - y) hb,eq,
    Function.update_self]
  omega

/-- A prescribed set of E edges gives at least E+1 distinct matching
scores, including the score of the empty matching. -/
theorem scores (d : Board P H A) :
    ∃ S : Finset ℕ, (∑ p ∈ P, (A p).card) < S.card ∧
      ∀ x ∈ S, ∃ f, Matching P H A f ∧ score H f = x := by
  induction P using Finset.induction_on_max with
  | empty =>
    refine ⟨{0},by simp,?_⟩
    intro x hx
    obtain rfl : x = 0 := mem_singleton.mp hx
    exact ⟨id,⟨fun _ _ _ _ e => e,fun _ _ => Or.inl rfl⟩,by simp [score]⟩
  | insert p P top ih =>
    have d₀ : Board P H A := ⟨Disjoint.mono_left (subset_insert _ _) d.apart,
      fun x h => d.edge x (mem_insert_of_mem h)⟩
    obtain ⟨S,big,get⟩ := ih d₀
    have non := card_pos.mp (Nat.zero_le _ |>.trans_lt big)
    obtain ⟨f,m,eq⟩ := get _ (max'_mem S non)
    let g := fun b => score H (Function.update f b p)
    have key (b) (h : b ∈ A p) : f b < p ∧ g b + f b = S.max' non + p :=
      eq ▸ increase d top m h
    have inj : Set.InjOn g ↑(A p) := by
      intro a ha b hb e
      apply m.inj (d.edge p (mem_insert_self _ _) _ ha).1 (d.edge p (mem_insert_self _ _) _ hb).1
      have sa := (key a ha).2
      have sb := (key b hb).2
      omega
    have sep : Disjoint S ((A p).image g) := by
      apply disjoint_left.mpr
      intro y hy h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      have := le_max' S _ hy
      have := key b hb
      omega
    refine ⟨S ∪ (A p).image g,?_,?_⟩
    · have no : p ∉ P := fun hp => (top _ hp).false
      rw [card_union_of_disjoint sep,card_image_of_injOn inj,sum_insert no]
      omega
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨t,u,v⟩ := get x h
      exact ⟨t,stays u,v⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact ⟨_,extend d top m hb,rfl⟩

end HookAudit.Moves
