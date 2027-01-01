import HookGaps

/-!
# Swapping the labels of a marked matching

Delete the top pivot N and the bottom hole 0. In the interior
record a matching by the involution swapping its pairs.
-/

namespace HookAudit.Gaps
open Finset Moves

def marks (G H : Finset ℕ) (p : ℕ) :=
  H.filter fun b => b < p ∧ p-b ∉ G

structure Core (P H : Finset ℕ) (N : ℕ) : Prop where
  apart : Disjoint P H
  piv : ∀ p ∈ P, 0 < p ∧ p < N
  vac : ∀ b ∈ H, 0 < b ∧ b < N

structure Swap (G P H : Finset ℕ) (N : ℕ) (f : ℕ → ℕ) : Prop extends Core P H N where
  inv : Function.Involutive f
  left : ∀ b ∈ H, f b = b ∨ f b ∈ P ∧ b < f b ∧ f b-b ∉ G
  right : ∀ p ∈ P, f p = p ∨ f p ∈ H ∧ f p < p ∧ p-f p ∉ G

variable {G P H : Finset ℕ} {N : ℕ} {f : ℕ → ℕ}

theorem Core.board (a : Core P H N) (G : Finset ℕ) : Board P H (marks G H) :=
  ⟨a.apart,fun _ _ _ h => ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩⟩

theorem Core.swap (a : Core P H N) (m : Matching P H (marks G H) f) :
    ∃ g, Swap G P H N g ∧ score H g = score H f := by
  classical
  let g := fun x => if x ∈ H then f x
    else if h : ∃ b ∈ H, f b = x then h.choose else x
  have same (b : ℕ) (hb : b ∈ H) : g b = f b := by simp [g,hb]
  have other (b : ℕ) (hb : b ∈ H) : g (f b) = b := by
    rcases m.ok b hb with e|e
    · rw [e,same b hb,e]
    have ne : f b ∉ H := disjoint_left.mp a.apart e.1
    have hit : ∃ y ∈ H, f y = f b := ⟨b,hb,rfl⟩
    rw [show g (f b) = hit.choose by simp [g,ne,hit]]
    exact m.inj hit.choose_spec.1 hb hit.choose_spec.2
  have get (x) (h : x ∉ H) : g x = x ∨ ∃ b ∈ H, f b = x ∧ g x = b := by
    by_cases k : ∃ y ∈ H, f y = x
    · obtain ⟨y,hy,rfl⟩ := k
      exact Or.inr ⟨y,hy,rfl,other y hy⟩
    exact Or.inl (by simp [g,h,k])
  refine ⟨g,⟨a,?_,?_,?_⟩,?_⟩
  · intro x
    by_cases h : x ∈ H
    · rw [same x h,other x h]
    rcases get x h with e|⟨y,hy,rfl,t⟩
    · rw [e,e]
    rw [t,same y hy]
  · intro b hb
    rw [same b hb]
    rcases m.ok b hb with e|e
    · exact Or.inl e
    exact Or.inr ⟨e.1,(mem_filter.mp e.2).2⟩
  · intro p hp
    have ne : p ∉ H := disjoint_left.mp a.apart hp
    rcases get p ne with e|⟨b,hb,rfl,t⟩
    · exact Or.inl e
    rw [t]
    have e := (m.ok b hb).resolve_left fun h => ne (h.symm ▸ hb)
    exact Or.inr ⟨hb,(mem_filter.mp e.2).2⟩
  exact sum_congr rfl fun b hb => by rw [same b hb]

theorem Swap.hole (a : Swap G P H N f) (b : ℕ) (hb : b ∈ H) :
    b ≤ f b ∧ f b < N := by
  rcases a.left b hb with e|e
  · rw [e]
    exact ⟨le_rfl,(a.vac b hb).2⟩
  exact ⟨e.2.1.le,(a.piv _ e.1).2⟩

theorem Swap.pivot (a : Swap G P H N f) (p : ℕ) (hp : p ∈ P) :
    0 < f p ∧ f p ≤ p := by
  rcases a.right p hp with e|e
  · rw [e]
    exact ⟨(a.piv p hp).1,le_rfl⟩
  exact ⟨(a.vac _ e.1).1,e.2.1.le⟩

theorem Swap.disjoint (a : Swap G P H N f) :
    Disjoint (P.image f) (H.image f) := by
  apply disjoint_left.mpr
  intro x h k
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨b,hb,e⟩ := mem_image.mp k
  exact disjoint_left.mp a.apart hp (a.inv.injective e ▸ hb)

theorem Swap.balance (a : Swap G P H N f) :
    mass (P.image f) + score H f = mass P := by
  have sub : (P ∪ H).image f ⊆ P ∪ H := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rcases mem_union.mp hi with h|h
    · rcases a.right i h with t|t
      · exact t.symm ▸ hi
      exact mem_union_right _ t.1
    rcases a.left i h with t|t
    · exact t.symm ▸ hi
    exact mem_union_left _ t.1
  have eq := eq_of_subset_of_card_le sub (card_image_of_injective _ a.inv.injective).ge
  rw [image_union] at eq
  have total := congrArg mass eq
  rw [mass,mass,sum_union a.disjoint,sum_union a.apart] at total
  have h : mass (H.image f) = score H f + mass H := by
    rw [mass,score,mass,sum_image a.inv.injective.injOn,← sum_add_distrib]
    exact sum_congr rfl fun i hi => (Nat.sub_add_cancel (a.hole i hi).1).symm
  unfold mass at *
  omega

theorem Swap.good (a : Swap G P H N f) (sem : Closed G) {J : Finset ℕ} (sub : J ⊆ H) :
    score J f ∉ G := by
  induction J using Finset.induction_on with
  | empty => simpa [score] using sem.zero
  | @insert b J h ih =>
    obtain ⟨hb,s⟩ := insert_subset_iff.mp sub
    rw [score,sum_insert h]
    refine sem.add _ ?_ _ (ih s)
    rcases a.left _ hb with e|e
    · simpa [e] using sem.zero
    exact e.2.2

end HookAudit.Gaps
