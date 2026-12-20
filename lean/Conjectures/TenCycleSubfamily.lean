import Conjectures.DukeErdosRodlTenCycles

/-! Inheriting the four sampling properties when lines are dropped
and isolated points are added. -/

namespace DukeErdosRodlTenCycles.Sample
open Finset
open scoped Classical
noncomputable section

variable {Λ P : Type} [Fintype Λ] [Fintype P] [DecidableEq P]

structure Sparse (pts : Λ → Finset P) (r D C : ℕ) : Prop extends LineHyp pts r where
  degree : ∀ a, (univ.filter fun ℓ => a ∈ pts ℓ).card ≤ 2*D
  routes : ∀ a b, a ≠ b → ((Zset pts a b).card : ℝ) < (D:ℝ)/r^12
  pair : ∀ L L', ¬ Meets pts L L' →
    (univ.filter fun R => Meets pts R L ∧ Meets pts R L').card ≤ C
  pack : ∀ Fam : Finset Λ, Fam.card = r^3 →
    (∀ L ∈ Fam, ∀ L' ∈ Fam, L ≠ L' → ¬ Meets pts L L') →
    ∃ L ∈ Fam, ∃ L' ∈ Fam, L ≠ L' ∧ ¬ ∃ R, Meets pts R L ∧ Meets pts R L'

variable {r D C : ℕ} {pts : Λ → Finset P} {I : Type} [Fintype I]

omit [Fintype Λ] [Fintype P] [DecidableEq P] [Fintype I] in
theorem restrict_lines (h : LineHyp pts r) (e : I ↪ Λ) :
    LineHyp (fun i => pts (e i)) r := by
  refine ⟨fun i => h.card _,?_,?_⟩
  · exact fun _ _ a b ne ha hb hc hd => e.injective (h.linear _ _ a b ne ha hb hc hd)
  exact fun _ _ _ a b c f g k => h.tri _ _ _ a b c
    (e.injective.ne f) (e.injective.ne g) (e.injective.ne k)

theorem count_emb (e : I ↪ Λ) {A : I → Prop} {B : Λ → Prop}
    [DecidablePred A] [DecidablePred B] (h : ∀ i, A i → B (e i)) :
    (univ.filter A).card ≤ (univ.filter B).card := by
  rw [← card_map e]
  apply card_le_card
  intro _ hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  exact mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp hi).2⟩

theorem Sparse.restrict (s : Sparse pts r D C) (e : I ↪ Λ) :
    Sparse (fun i => pts (e i)) r D C := by
  refine ⟨restrict_lines s.toLineHyp e,fun a =>
    (count_emb e (fun _ h => h)).trans (s.degree a),?_,fun L L' h =>
    (count_emb e (fun _ h => h)).trans (s.pair (e L) (e L') h),?_⟩
  · intro a b h
    refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) (s.routes a b h)
    intro z hz
    obtain ⟨ha,hb,i,j,ne,hi,hi',hj,hj'⟩ := mem_Zset.mp hz
    exact mem_Zset.mpr ⟨ha,hb,e i,e j,e.injective.ne ne,hi,hi',hj,hj'⟩
  intro F size disj
  have d : ∀ L ∈ F.map e, ∀ L' ∈ F.map e, L ≠ L' → ¬ Meets pts L L' := by
    intro _ hx _ hy ne
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    exact disj i hi j hj (ne ∘ congrArg e)
  obtain ⟨_,hx,_,hy,ne,h⟩ := s.pack _ ((card_map _).trans size) d
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
  exact ⟨i,hi,j,hj,ne ∘ congrArg e,fun ⟨R,hR⟩ => h ⟨e R,hR⟩⟩

end
end DukeErdosRodlTenCycles.Sample
