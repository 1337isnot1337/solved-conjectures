import Conjectures.UlamPrepareDefs

/-! Remove every triple on a high-codegree pair in one target. -/

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

variable {H R : Fin k → System (Fin n)}

def safeEdges (Q : System (Fin n)) (z : ℝ) := Q.filter fun e => ¬largePair Q z e

theorem safe_sub (Q : System (Fin n)) (z : ℝ) : safeEdges Q z ⊆ Q := filter_subset _ _

theorem safe_large (size : 5*m ≤ 8*Q.card) (few : 8*(Q.filter (largePair Q z)).card < m) :
    m ≤ 2*(safeEdges Q z).card := by
  have eq : (Q.filter (largePair Q z)).card + (safeEdges Q z).card = Q.card :=
    card_filter_add_card_filter_not _
  omega

theorem safe_bound (Q : System (Fin n)) (hz : 0 ≤ z) (p : Finset (Fin n))
    (hp : p.card = 2) : (codegree (safeEdges Q z) p : ℝ) ≤ z := by
  by_cases h : z ≤ (codegree Q p:ℝ)
  · have empty : (safeEdges Q z).filter (fun e => p ⊆ e) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨a,g⟩ := mem_filter.mp he
      exact (mem_filter.mp a).2 ⟨p,g,hp,h⟩
    rw [codegree,empty,card_empty,Nat.cast_zero]
    exact hz
  exact (Nat.cast_le.mpr (codegree_mono (safe_sub Q z) p)).trans (lt_of_not_ge h).le

theorem remove_pairs (i j : Fin k) (ne : j ≠ i)
    (many : m ≤ 2*(R i).card) (size : ∀ l, l ≠ i → 5*m ≤ 8*(R l).card)
    (few : 8*((R j).filter (largePair (R j) z)).card < m) (hz : 0 ≤ z) :
    ∃ T : Fin k → System (Fin n), (∀ l, T l ⊆ R l) ∧ T i = R i ∧
      (∀ l, m ≤ 2*(T l).card) ∧ ∀ p : Finset (Fin n), p.card = 2 →
        (codegree (T j) p:ℝ) ≤ z := by
  refine ⟨update R j (safeEdges (R j) z),?_,update_of_ne ne.symm _ _,?_,?_⟩
  · intro l
    by_cases eq : l = j
    · subst l
      rw [update_self]
      exact safe_sub _ _
    rw [update_of_ne eq]
  · intro l
    by_cases eq : l = j
    · subst l
      rw [update_self]
      exact safe_large (size j ne) few
    rw [update_of_ne eq]
    by_cases a : l = i
    · subst l
      exact many
    have := size l a
    omega
  rw [update_self]
  exact safe_bound _ hz

end
end Ulam.Moment
