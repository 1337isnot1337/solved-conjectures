import Conjectures.YanPengCoreDefs
import Mathlib.Data.Nat.Choose.Bounds

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q : ℕ} {G H : Graph V} {U e : Finset V}
  {x y z : V} {F : Graph (Fin t)} {φ : Fin t → V}

@[simp] theorem mem_restrict : e ∈ restrict G U ↔ e ∈ G ∧ e ⊆ U := mem_filter
@[simp] theorem mem_star : e ∈ star G x ↔ e ∈ G ∧ x ∈ e := mem_filter
@[simp] theorem mem_pairStar : e ∈ pairStar G x y ↔ (e ∈ G ∧ x ∈ e) ∧ y ∈ e := by
  rw [pairStar,mem_filter,mem_star]

theorem restrict_on (G : Graph V) (U : Finset V) : On (restrict G U) U :=
  fun _ h => (mem_restrict.mp h).2

theorem restrict_uniform (h : IsUniform r G) (U : Finset V) : IsUniform r (restrict G U) :=
  fun _ a => h _ (mem_restrict.mp a).1

theorem Free.mono (h : Free F G) (sub : H ⊆ G) : Free F H := by
  rintro ⟨f,⟨i,g⟩,d,u,a⟩
  exact h ⟨f,⟨i,fun e he => sub (g e he)⟩,d,fun p hp => ⟨sub (u p hp).1,(u p hp).2⟩,a⟩

theorem WeakFree.mono (h : WeakFree F G) (sub : H ⊆ G) : WeakFree F H := by
  intro f m a
  apply h f ⟨m.1,fun e he => sub (m.2 e he)⟩
  intro i j ne
  obtain ⟨e,he,ij⟩ := a i j ne
  exact ⟨e,sub he,ij⟩

omit [DecidableEq V] in
theorem missing_pair {p : Finset (Fin t)} (hp : p ∈ missing F) :
    ∃ i j : Fin t, i ≠ j ∧ p = {i,j} :=
  card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp hp).1).2

omit [DecidableEq V] in
theorem missing_card (F : Graph (Fin t)) : (missing F).card ≤ t*t := by
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [card_powersetCard,card_univ,Fintype.card_fin,← sq]
  exact Nat.choose_le_pow _ _

theorem Extended.covered (h : Extended F G) :
    ∃ φ, Core F G φ ∧ ∀ i j, i ≠ j → Covered G (φ i) (φ j) := by
  obtain ⟨f,m,d,s,_⟩ := h
  refine ⟨f,m,?_⟩
  intro i j ne
  by_cases p : ∃ e ∈ F, {i,j} ⊆ e
  · obtain ⟨e,he,sub⟩ := p
    exact ⟨_,m.2 e he,mem_image_of_mem _ (sub (by simp)),mem_image_of_mem _ (sub (by simp))⟩
  have a : ({i,j} : Finset _) ∈ missing F := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [ne]⟩,p⟩
  obtain ⟨u,v⟩ := s _ a
  have c : ({i,j} : Finset _).image f ⊆ d {i,j} := v ▸ inter_subset_left
  exact ⟨_,u,c (mem_image_of_mem _ (by simp)),c (mem_image_of_mem _ (by simp))⟩

theorem WeakFree.free (h : WeakFree F G) : Free F G := by
  intro e
  obtain ⟨f,m,a⟩ := e.covered
  exact h f m a

end
end YanPengSparsePerfection.Turan
