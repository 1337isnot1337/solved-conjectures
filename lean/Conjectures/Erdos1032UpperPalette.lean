import Conjectures.Erdos1032UpperCost

namespace Erdos1032.Upper
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {n d k : ℕ} {G : SimpleGraph (Fin n)}

variable {I J K : Finset (ID n)} {f : ID n → Paint n}
    {S A : Finset (Fin n)} {p : Paint n} {x y : Fin n}
    {D : Finset (ID n) → Prop}


def affected (G : SimpleGraph (Fin n)) (I : Finset (ID n)) (f : ID n → Paint n)
    (x : Fin n) (a : Fin 3) : Finset (Fin n) :=
  (G.neighborFinset x).filter fun y => a ∈ palette I f y

def Preferred (G : SimpleGraph (Fin n)) (I : Finset (ID n)) (f : ID n → Paint n)
    (p : Paint n) (k : ℕ) : Prop :=
  ∀ x, (palette I f x).card = 3 → ∀ b : Fin 3, b ≠ p x → k ≤ (affected G I f x b).card

theorem two_colors {s : Finset (Fin 3)} (h : 2 ≤ s.card) {a b : Fin 3}
    (ne : b ≠ a) : a ∈ s ∨ b ∈ s := by
  by_contra! z
  have d : Disjoint ({b,a} : Finset (Fin 3)) s := by
    simp [disjoint_insert_left,z.1,z.2]
  have m := at_most ({b,a} ∪ s)
  rw [card_union_of_disjoint d,card_pair ne] at m
  omega

theorem preferred_exists (s : Stable G I f) (ne : I.Nonempty)
    (deg : ∀ x, 2*k ≤ G.degree x) :
    ∃ p, (∀ x, p x ∈ palette I f x) ∧ Preferred G I f p k := by
  have choice (x : Fin n) : ∃ a ∈ palette I f x, (palette I f x).card = 3 →
      ∀ b : Fin 3, b ≠ a → k ≤ (affected G I f x b).card := by
    obtain ⟨a,m,minimal⟩ := exists_min_image (palette I f x)
      (fun a => (affected G I f x a).card) (by
        obtain ⟨i,u⟩ := ne
        exact ⟨_,avail u f x⟩)
    refine ⟨a,m,?_⟩
    intro h b hb
    have full : palette I f x = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [h,card_univ,Fintype.card_fin])
    have low := minimal b (by rw [full]; exact mem_univ _)
    have cover : G.neighborFinset x ⊆ affected G I f x a ∪ affected G I f x b := by
      intro y hy
      rcases two_colors (s x h y ((G.mem_neighborFinset x y).mp hy)) hb with l|r
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,l⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hy,r⟩)
    have bound := (card_le_card cover).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at bound
    have := deg x
    omega
  choose p ok good using choice
  exact ⟨p,ok,good⟩
end
end Erdos1032.Upper
