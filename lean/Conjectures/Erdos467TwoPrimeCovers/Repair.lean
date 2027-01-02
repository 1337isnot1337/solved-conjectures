import Conjectures.Erdos467TwoPrimeCovers.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.Finset.Prod

/-!
# Repairing misses with unused primes

If a system leaves `m` missed colour hits on `[1,y]` using the primes of `A`, and `R` is a set
of at least `m` primes disjoint from `A`, then the classes of the primes of `R` can repair every
miss individually: each miss `(n, c)` gets its own prime `p ∈ R`, coloured `c`, with the class
of `n`.  An integer missed in both colours receives two distinct primes.
-/

namespace Erdos467TwoPrimeCovers

open Finset

/-- The missed pairs `(n, c)`. -/
noncomputable def missPairs (S : System) (A : Finset ℕ) (y : ℕ) : Finset (ℕ × Bool) :=
  (missSet S A true y ×ˢ {true}) ∪ (missSet S A false y ×ˢ {false})

theorem card_missPairs (S : System) (A : Finset ℕ) (y : ℕ) :
    (missPairs S A y).card = missIn S A y := by
  unfold missPairs missIn
  rw [card_union_of_disjoint]
  · simp
  · rw [disjoint_left]
    intro a h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    rw [h1.2] at h2; exact Bool.noConfusion h2.2

theorem mem_missPairs {S : System} {A : Finset ℕ} {y : ℕ} {n : ℕ} {c : Bool} :
    (n, c) ∈ missPairs S A y ↔ n ∈ missSet S A c y := by
  unfold missPairs
  cases c <;> simp

/-- **Repair lemma.** Unused primes, at least as many as the misses, complete the double
cover. -/
theorem repair (S : System) (A R : Finset ℕ) (y : ℕ) (hdisj : Disjoint A R)
    (hcard : missIn S A y ≤ R.card) : ∃ S' : System, DoubleCoverIn S' (A ∪ R) y ∧
      ∀ p ∉ R, S'.colour p = S.colour p ∧ S'.res p = S.res p := by
  classical
  set M := missPairs S A y
  have hc : Fintype.card M ≤ Fintype.card R := by
    simp only [Fintype.card_coe]; rw [card_missPairs]; exact hcard
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  let pre : ℕ → Option M := fun p =>
    if h : ∃ d : M, (g d : ℕ) = p then some (Classical.choose h) else none
  have pre_g : ∀ d : M, pre (g d) = some d := by
    intro d
    have h : ∃ d' : M, (g d' : ℕ) = g d := ⟨d, rfl⟩
    simp only [pre, h, ↓reduceDIte]
    congr 1
    exact g.injective (Subtype.ext (Classical.choose_spec h))
  have pre_R : ∀ p ∉ R, pre p = none := by
    intro p hp
    have hne : ¬ ∃ d : M, (g d : ℕ) = p := by
      rintro ⟨d, hd⟩
      exact hp (hd ▸ (g d).2)
    simp only [pre, hne, ↓reduceDIte]
  have pre_A : ∀ p ∈ A, pre p = none := fun p hp => pre_R p (disjoint_left.1 hdisj hp)
  let S' : System :=
    { colour := fun p => match pre p with
        | some d => d.1.2
        | none => S.colour p
      res := fun p => match pre p with
        | some d => (d.1.1 : ℤ)
        | none => S.res p }
  refine ⟨S', fun n h1 h2 c => ?_, fun p hp => ?_⟩
  swap
  · simp only [S', pre_R p hp]; exact ⟨trivial, trivial⟩
  by_cases hhit : HitIn S A c n
  · obtain ⟨p, hp, hcol, hres⟩ := hhit
    refine ⟨p, mem_union_left _ hp, ?_, ?_⟩
    · simp only [S', pre_A p hp]; exact hcol
    · simp only [S', pre_A p hp]; exact hres
  · have hmem : (n, c) ∈ M := mem_missPairs.2 (mem_missSet.2 ⟨⟨h1, h2⟩, hhit⟩)
    refine ⟨g ⟨(n, c), hmem⟩, mem_union_right _ (g _).2, ?_, ?_⟩
    · simp only [S', pre_g]
    · simp only [S', pre_g]; exact Int.ModEq.refl _

end Erdos467TwoPrimeCovers
