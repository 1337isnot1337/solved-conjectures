import Conjectures.BermondThomassenDigons
import Mathlib.Combinatorics.Hall.Finite

/-!
# Choosing missing directions by a capacity bound

We use Hall's theorem in the orientation argument of Hakimi. For each
unordered pair required not to be a digon, assign one endpoint at which
to omit the outgoing arc. The slots at each endpoint count omissions.
-/

namespace BermondThomassenDigons
open Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- One representative per unordered pair. -/
def upper (X : Finset V) (P : V → V → Prop) [DecidableRel P] : Finset (V × V) :=
  X.offDiag.filter fun e => P e.1 e.2 ∧ e.1 < e.2

omit [Fintype V] in
theorem twice_upper (X : Finset V) (P : V → V → Prop) [DecidableRel P]
    (sym : ∀ x y, P x y → P y x) :
    2 * (upper X P).card = (X.offDiag.filter fun e => P e.1 e.2).card := by
  let U := X.offDiag.filter fun e => P e.1 e.2
  have e : U.filter (fun p => p.1 < p.2) = upper X P := by rw [upper,← filter_filter]
  have h : (U.filter fun p => ¬p.1 < p.2).card = (upper X P).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ hm
      simp only [U,upper,mem_filter,mem_offDiag,Prod.swap_prod_mk] at hm ⊢
      obtain ⟨⟨⟨hx,hy,ne⟩,hp⟩,hl⟩ := hm
      exact ⟨⟨hy,hx,ne.symm⟩,sym _ _ hp,lt_of_le_of_ne (le_of_not_gt hl) ne.symm⟩
    · rintro ⟨x,y⟩ hm
      simp only [U,upper,mem_filter,mem_offDiag,Prod.swap_prod_mk] at hm ⊢
      obtain ⟨⟨hx,hy,ne⟩,hp,hl⟩ := hm
      exact ⟨⟨⟨hy,hx,ne.symm⟩,sym _ _ hp⟩,hl.not_gt⟩
    all_goals intros; rfl
  have t := card_filter_add_card_filter_not (s := U) (fun p => p.1 < p.2)
  rw [e,h,← two_mul] at t
  exact t

/-- An orientation can avoid all digons in a symmetric relation if every
induced set contains at most b pairs per vertex. -/
theorem avoid_pairs (P : V → V → Prop) [DecidableRel P]
    (sym : ∀ x y, P x y → P y x) (b : ℕ)
    (limit : ∀ X : Finset V,
      (X.offDiag.filter fun e => P e.1 e.2).card ≤ 2 * (X.card * b)) :
    ∃ (adj : V → V → Prop) (_ : DecidableRel adj),
      (∀ v, ¬ adj v v) ∧ (∀ v, Fintype.card V ≤ outDeg adj v + b + 1) ∧
      ∀ x y, adj x y → adj y x → ¬ P x y := by
  classical
  let E := upper univ P
  let choices (e : ↥E) := ({e.val.1,e.val.2} : Finset V) ×ˢ (univ : Finset (Fin b))
  have hall (S : Finset ↥E) : S.card ≤ (S.biUnion choices).card := by
    let X := S.biUnion fun e => ({e.val.1,e.val.2} : Finset V)
    have eq : S.biUnion choices = X ×ˢ (univ : Finset (Fin b)) := by
      ext p
      simp [choices,X]
    have sub : S.image Subtype.val ⊆ upper X P := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      have u := mem_filter.mp e.property
      have t : ({e.val.1,e.val.2} : Finset V) ⊆ X :=
        fun _ h => mem_biUnion.mpr ⟨e,he,h⟩
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨t (by simp),t (by simp),u.2.2.ne⟩,u.2⟩
    rw [eq, card_product, card_univ, Fintype.card_fin]
    have le := card_le_card sub
    rw [card_image_of_injective _ Subtype.val_injective] at le
    have le' := limit X
    rw [← twice_upper X P sym] at le'
    omega
  obtain ⟨f,inj,slot⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  let missing (x y : V) := ∃ e : ↥E, (f e).1 = x ∧ (e.val = (x,y) ∨ e.val = (y,x))
  let adj (x y : V) := x ≠ y ∧ ¬missing x y
  let _ : DecidableRel adj := Classical.decRel _
  refine ⟨adj,inferInstance,fun x h => h.1 rfl,?_,?_⟩
  · intro x
    let T := univ.filter (fun e : ↥E => (f e).1 = x)
    have small : T.card ≤ b := by
      have u : Set.InjOn (fun e => (f e).2) (T : Set ↥E) := by
        intro e he g hg eq
        exact inj (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hg).2.symm) eq)
      rw [← card_image_iff.mpr u]
      simpa using card_le_univ (T.image fun e => (f e).2)
    let other (e : ↥E) := if e.val.1 = x then e.val.2 else e.val.1
    have sub : univ.erase x ⊆ (univ.filter (adj x)) ∪ T.image other := by
      intro y hy
      obtain ⟨ne,_⟩ := mem_erase.mp hy
      by_cases m : missing x y
      · obtain ⟨e,hf,hv⟩ := m
        refine mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hf⟩,?_⟩)
        rcases hv with h|h <;> simp [other,h,ne]
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ne.symm,m⟩)
    have c := (card_le_card sub).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_univ x),card_univ] at c
    have e := card_image_le (s := T) (f := other)
    unfold outDeg
    omega
  · intro x y xy yx hp
    obtain ⟨e,h⟩ : ∃ e : ↥E, e.val = (x,y) ∨ e.val = (y,x) := by
      rcases lt_or_gt_of_ne xy.1 with l|l
      · exact ⟨⟨(x,y),mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,xy.1⟩,hp,l⟩⟩,Or.inl rfl⟩
      exact ⟨⟨(y,x),mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,yx.1⟩,
        sym x y hp,l⟩⟩,Or.inr rfl⟩
    have hslot := (mem_product.mp (slot e)).1
    have or : (f e).1 = x ∨ (f e).1 = y := by
      rcases h with eq|eq <;> simpa [eq,or_comm] using hslot
    exact or.elim (fun t => xy.2 ⟨e,t,h⟩) (fun t => yx.2 ⟨e,t,h.symm⟩)

end BermondThomassenDigons
