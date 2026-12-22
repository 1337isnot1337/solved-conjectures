import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! # Directed hypergraphs and Properties S and B

There is only one tail set per underlying edge. Heads are the remaining
vertices. All edges in our examples have nonempty heads and tails.
-/

noncomputable section
namespace PropertyS
open Finset
open scoped Classical

variable {α : Type}

structure Graph (α : Type) where
  edges : Finset (Finset α)
  tails : Finset α → Finset α
  sub : ∀ e ∈ edges, tails e ⊆ e

def Graph.heads (H : Graph α) (e : Finset α) := e \ H.tails e

/-- Definition 6 of arXiv:2205.11271. -/
def Graph.S (H : Graph α) : Prop :=
  (∀ e ∈ H.edges, (H.heads e).card < (H.tails e).card) ∧
  ∀ e ∈ H.edges, ∀ f ∈ H.edges, ∀ x, e ∩ f = {x} → x ∈ H.heads e ∨ x ∈ H.heads f

def Graph.B (H : Graph α) : Prop :=
  ∃ c : α → Bool, ∀ e ∈ H.edges, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

structure Edge (α : Type) where
  verts : Finset α
  tails : Finset α

def Valid (e : Edge α) (p : ℕ → Prop) : Prop :=
  e.tails ⊆ e.verts ∧ e.tails.card < e.verts.card ∧
    e.verts.card < 2*e.tails.card ∧ p e.verts.card

def Safe (e f : Edge α) : Prop :=
  ∀ x ∈ e.tails, x ∈ f.tails → ∃ y, x ≠ y ∧ y ∈ e.verts ∧ y ∈ f.verts

def Witness (α : Type) (p : ℕ → Prop) : Prop :=
  ∃ E : (α → Bool) → Edge α,
    (∀ c, Valid (E c) p ∧ ∃ b, ∀ x ∈ (E c).verts, c x = b) ∧
    ∀ c d, Safe (E c) (E d)

theorem realize [Fintype α] {p : ℕ → Prop} (h : Witness α p) :
    ∃ H : Graph α, H.S ∧ ¬ H.B ∧ ∀ e ∈ H.edges, (H.heads e).Nonempty ∧ p e.card := by
  obtain ⟨E,hE,hs⟩ := h
  let A := univ.image fun c => (E c).verts
  have hA : ∀ e ∈ A, ∃ c, (E c).verts = e := by
    intro e he
    obtain ⟨c,_,hh⟩ := mem_image.mp he
    exact ⟨c,hh⟩
  let F (e : Finset α) := if he : e ∈ A then (hA e he).choose else fun _ => false
  have hF (e : Finset α) (he : e ∈ A) : (E (F e)).verts = e := by
    simp only [F,dite_eq_left he]
    exact (hA e he).choose_spec
  have hV (e : Finset α) (he : e ∈ A) :
      (E (F e)).tails ⊆ e ∧ (E (F e)).tails.card < e.card ∧
        e.card < 2*(E (F e)).tails.card ∧ p e.card := by
    have hv := (hE (F e)).1
    unfold Valid at hv
    rwa [hF e he] at hv
  let H : Graph α := ⟨A,fun e => (E (F e)).tails,fun e he => (hV e he).1⟩
  refine ⟨H,⟨?_,?_⟩,?_,?_⟩
  · intro e he
    have hv := (hV e he).2.2.1
    rw [Graph.heads,card_sdiff_of_subset (H.sub e he)]
    change e.card - (E (F e)).tails.card < (E (F e)).tails.card
    omega
  · intro e he f hf x hx
    have hm : x ∈ e ∩ f := by rw [hx]; simp
    obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hm
    by_cases h₁ : x ∈ H.tails e
    · right
      refine mem_sdiff.mpr ⟨hx₂,fun h₂ => ?_⟩
      obtain ⟨y,hxy,hye,hyf⟩ := hs (F e) (F f) x h₁ h₂
      rw [hF e he] at hye
      rw [hF f hf] at hyf
      have hy := mem_inter.mpr ⟨hye,hyf⟩
      rw [hx,mem_singleton] at hy
      exact hxy hy.symm
    · exact .inl (mem_sdiff.mpr ⟨hx₁,h₁⟩)
  · rintro ⟨c,hc⟩
    have he : (E c).verts ∈ A := mem_image.mpr ⟨c,mem_univ _,rfl⟩
    obtain ⟨x,hx,y,hy,hne⟩ := hc _ he
    obtain ⟨b,hb⟩ := (hE c).2
    exact hne ((hb x hx).trans (hb y hy).symm)
  · intro e he
    refine ⟨card_pos.mp ?_,(hV e he).2.2.2⟩
    rw [Graph.heads,card_sdiff_of_subset (H.sub e he)]
    exact Nat.sub_pos_of_lt (hV e he).2.1

theorem pigeon [Fintype α] {β : Type} [Fintype β] (f : α → β) {n : ℕ}
    (h : Fintype.card β * n < Fintype.card α) :
    ∃ b, ∃ s : Finset α, s.card = n+1 ∧ ∀ x ∈ s, f x = b := by
  obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := univ) (t := univ)
    (f := f) (n := n) (fun _ _ => mem_univ _) (by simpa)
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq hb
  exact ⟨b,s,he,fun x hx => (mem_filter.mp (hs hx)).2⟩

end PropertyS
