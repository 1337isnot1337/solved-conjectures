import Tags

/-!
# Quantitative mixed representations on intervals

Use the extraction and reflection lemmas of Farzan Ahmed Hossain (#2691).
A single set works for every translate of every scale and every input set.
-/

namespace ErdosTuranReflectedPatterns.Quantitative
open Finset

theorem choose_pattern {h a : ℕ} {A : Finset ℕ}
    (loc : ∀ x ∈ A, a ≤ x ∧ x < a + radix^h) (size : 2048^h < A.card) :
    ∃ (S : Pattern) (c : ℕ) (Y : Finset ℕ), S.h = h ∧ c < radix^h ∧
      Y ⊆ A ∧ Y.card = h ∧ ∀ x ∈ Y, x ≤ a+c ∧ a+c-x ∈ S.raw.val := by
  classical
  obtain ⟨c,hc,W,sub,many,pay⟩ := large_fiber loc size
  have e : radix^h = 2^(24*h) := by rw [pow_mul]; rfl
  have pick : ∃ Y ⊆ W, DecGaps Y ∧ h < Y.card := by
    by_contra! no
    have lt (x) (hx : x ∈ W) : a ≤ x ∧ x < a + 2^(24*h) := by
      rw [← e]
      exact loc x (sub hx)
    have b := extraction h (24*h) a W lt no
    exact many.not_ge (b.trans (pascal_bound h))
  obtain ⟨Y',hs,dec,gt⟩ := pick
  obtain ⟨Y,hY,card⟩ := exists_subset_card_eq gt.le
  have inA := hY.trans (hs.trans sub)
  have low (x) (hx : x ∈ Y) : x ≤ a+c := by
    obtain ⟨_,he⟩ := pay x (hs (hY hx))
    omega
  let B := Y.image fun x => a+c-x
  have inc : IncGaps B := incGaps_reflect (dec.mono hY) _ low
  have hb : B ∈ family h := by
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have := (loc x (inA hx)).1
      exact mem_range.mpr (by omega)
    have inj : Set.InjOn (fun x => a+c-x) (Y : Set ℕ) := by
      intro x hx y hy eq
      have := low x hx
      have := low y hy
      dsimp at eq
      omega
    exact (card_image_iff.mpr inj).trans card
  have good (y) (hy : y ∈ B) : ∃ u, y = spread width u := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨u,he⟩ := pay x (hs (hY hx))
    exact ⟨u,by omega⟩
  refine ⟨⟨h,⟨B,hb⟩,inc,good⟩,c,Y,rfl,hc,inA,card,fun x hx => ⟨low x hx,?_⟩⟩
  exact mem_image_of_mem (fun x => a+c-x) hx

/-- The interval may start anywhere. The set A need not be a basis. -/
theorem interval_transfer (A : Set ℕ) {h a : ℕ}
    (many : 2048^h < (A ∩ Set.Ico a (a + radix^h)).ncard) :
    ∃ s, a ≤ s ∧ s < a + budget h ∧ h ≤ rep pool A s := by
  classical
  let F := (Ico a (a+radix^h)).filter (· ∈ A)
  have eq : A ∩ Set.Ico a (a+radix^h) = ↑F := by ext; simp [F]; tauto
  rw [eq,Set.ncard_coe_finset] at many
  obtain ⟨S,c,Y,sh,hc,inF,card,good⟩ := choose_pattern
    (fun x hx => mem_Ico.mp (mem_filter.mp hx).1) many
  have lt := stamp_bound (S := S) (by rw [sh]; exact hc : c < radix^S.h)
  rw [sh] at lt
  let t := stamp (label S)
  let s := a + (t + c)
  refine ⟨s,by dsimp [s]; omega,Nat.add_lt_add_left lt a,?_⟩
  rw [← card,← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun x => (t+(a+c-x),x)) ?_ ?_
    (rep_set_finite pool A s)
  · intro x hx
    obtain ⟨le,mem⟩ := good x hx
    refine ⟨⟨S,mem_image_of_mem _ mem⟩,(mem_filter.mp (inF hx)).2,?_⟩
    dsimp [s]
    omega
  intro x _ y _ he
  exact congrArg Prod.snd he

end ErdosTuranReflectedPatterns.Quantitative
