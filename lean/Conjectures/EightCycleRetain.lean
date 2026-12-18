import Conjectures.EightCycleHeavy
import Conjectures.EightCycleBipartite
import Conjectures.EightCycleAverage
import Conjectures.EightCycleRouting

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
variable {d₀ N₀ δ ℓ : ℝ}

def retained (G : SimpleGraph α) (A B : Finset α) (w : α) (S : Finset α) :=
  (A.erase w).filter fun u => 2 ≤ (nbr G B u).card ∧ ∃ x ∈ nbr G B u, x ∈ S

theorem retained_sub : retained G A B w S ⊆ A.erase w := filter_subset _ _

theorem keep_weight (G : SimpleGraph α) (A B : Finset α) (w z : α) (S : Finset α)
    (hℓ : 2 ≤ ℓ) :
    score (nbr G B) (heavy G A B w ℓ) S ≤
      vol G (insert w (retained G A B w (insert z S))) B := by
  apply vol_mono
  intro u hu
  obtain ⟨hu,x,hx,hs⟩ := mem_filter.mp hu
  obtain ⟨he,hg⟩ := mem_filter.mp hu
  have hh : (2:ℝ) ≤ (nbr G B u).card := hℓ.trans hg
  exact mem_insert_of_mem
    (mem_filter.mpr ⟨he,by exact_mod_cast hh,x,hx,mem_insert_of_mem hs⟩)

theorem two_neighbors (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b)
    (hua : G.Adj u a) (hub : G.Adj u b) : 2 ≤ (nbr G B u).card := by
  have h : ({a,b} : Finset α) ⊆ nbr G B u := by
    exact insert_subset (mem_nbr.mpr ⟨ha,hua⟩)
      (singleton_subset_iff.mpr (mem_nbr.mpr ⟨hb,hub⟩))
  simpa [hne] using card_le_card h

theorem extra_edge (h : 2 ≤ (nbr G B u).card) (b : α) :
    ∃ c ∈ B, b ≠ c ∧ G.Adj u c := by
  by_contra! he
  have hs : nbr G B u ⊆ {b} := by
    intro c hc
    obtain ⟨hc,hh⟩ := mem_nbr.mp hc
    exact mem_singleton.mpr (by by_contra hn;exact he c hc (Ne.symm hn) hh)
  have hs' := card_le_card hs
  rw [card_singleton] at hs'
  omega

theorem witness (hne : a ≠ b) (hg : ¬ bad G A a b) (w t : α) :
    ∃ p ∈ A.erase w, p ≠ t ∧ G.Adj p a ∧ G.Adj p b := by
  have h : 3 ≤ (common G A a b).card :=
    le_of_not_gt (fun he => hg ⟨hne,he⟩)
  by_contra! he
  have hs : common G A a b ⊆ {w,t} := by
    intro x hx
    obtain ⟨hx,h1,h2⟩ := mem_filter.mp hx
    by_cases hw : x = w
    · exact mem_insert.mpr (Or.inl hw)
    by_cases ht : x = t
    · simp [ht]
    exact False.elim (he _ (mem_erase.mpr ⟨hw,hx⟩) ht h1 h2)
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_singleton] at hc
  omega

end
end EightCycle
