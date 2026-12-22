import Conjectures.JointWordBlockChoice
import Mathlib.Data.List.Rotate

/-!
For cyclically reduced words the group condition can be read directly
on the circular strings. Strip a letter of the conjugator whenever a
boundary cancels. If neither side cancels, the two strings agree as
lists and we can move the common first letter to the end.
-/

namespace FerayNonpower.Joint

open FreeGroup
open scoped Classical
noncomputable section

variable {α : Type} {u v : List (α × Bool)}

theorem cyclic_double_iff : IsCyclicallyReduced u ↔ FreeGroup.IsReduced (u ++ u) := by
  rw [isCyclicallyReduced_iff, FreeGroup.IsReduced, FreeGroup.IsReduced, List.isChain_append]
  exact ⟨fun h => ⟨h.1,h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem cyclic_swap (h : IsCyclicallyReduced (u ++ v)) : IsCyclicallyReduced (v ++ u) := by
  apply cyclic_double_iff.mpr
  have h3 := (h.flatten_replicate 3).isReduced
  exact h3.infix ⟨u,v,by simp [List.replicate_succ]⟩

theorem cyclic_invRev (h : IsCyclicallyReduced u) : IsCyclicallyReduced (invRev u) := by
  apply cyclic_double_iff.mpr
  rw [← invRev_append, isReduced_iff_reduce_eq, reduce_invRev,
    (cyclic_double_iff.mp h).reduce_eq]

theorem boundary_cancel (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) (h : ¬ FreeGroup.IsReduced (u ++ v)) :
    ∃ (l r : List (α × Bool)) (a b : α × Bool), u = l ++ [a] ∧ v = b :: r ∧
      mk [a] = (mk [b])⁻¹ := by
  rw [FreeGroup.IsReduced, List.isChain_append] at h
  have hn : ¬ ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, a.1 = b.1 → a.2 = b.2 :=
    fun he => h ⟨hu,hv,he⟩
  push Not at hn
  obtain ⟨a,ha,b,hb,hab,hs⟩ := hn
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hb
  refine ⟨l,r,a,b,rfl,rfl,?_⟩
  have he : a = (b.1,!b.2) := Prod.ext hab (by cases ha' : a.2 <;> cases hb' : b.2 <;> simp [ha',hb'] at hs ⊢)
  rw [he,inv_mk]
  rfl

theorem rotation_of_intertwine (n : ℕ) {g : List (α × Bool)}
    (hn : g.length ≤ n) (hg : FreeGroup.IsReduced g)
    (hu : IsCyclicallyReduced u) (hv : IsCyclicallyReduced v)
    (he : mk g * mk u = mk v * mk g) : List.IsRotated u v := by
  induction n generalizing g u v with
  | zero =>
    have hg0 : g = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hg0,← one_eq_mk,one_mul,mul_one] at he
    have he' := reduce.sound he
    rw [hu.isReduced.reduce_eq,hv.isReduced.reduce_eq] at he'
    exact he' ▸ List.IsRotated.refl _
  | succ n ih =>
    by_cases hl : FreeGroup.IsReduced (g ++ u)
    · by_cases hr : FreeGroup.IsReduced (v ++ g)
      · rw [mul_mk,mul_mk] at he
        have he' := reduce.sound he
        rw [hl.reduce_eq,hr.reduce_eq] at he'
        cases g with
        | nil => simp at he'; rw [he']
        | cons a p =>
          cases v with
          | nil =>
            have h := congrArg List.length he'
            simp at h
            simp [h]
          | cons b q =>
            simp only [List.cons_append,List.cons.injEq] at he'
            obtain ⟨rfl,h⟩ := he'
            apply List.IsRotated.trans _ (List.isRotated_concat a q)
            apply ih (g := p) (by simpa using hn) (hg.infix ⟨[a],[],by simp⟩) hu
              (cyclic_swap (u := [a]) (v := q) hv)
            rw [mul_mk,mul_mk,h]
            simp
      obtain ⟨l,r,a,b,rfl,rfl,hab⟩ := boundary_cancel hv.isReduced hg hr
      apply List.IsRotated.trans _ List.IsRotated.cons_append_singleton
      apply ih (g := r) (by simpa using hn) (hg.infix ⟨[b],[],by simp⟩) hu (cyclic_swap hv)
      change mk ([b] ++ r) * mk u = mk (l ++ [a]) * mk ([b] ++ r) at he
      simp only [← mul_mk,hab,mul_assoc,inv_mul_cancel_left] at he ⊢
      rw [← he,inv_mul_cancel_left]
    obtain ⟨l,r,a,b,rfl,rfl,hab⟩ := boundary_cancel hg hu.isReduced hl
    apply List.IsRotated.trans List.IsRotated.cons_append_singleton
    apply ih (g := l) (by simpa using hn) (hg.infix ⟨[],[a],by simp⟩)
      (cyclic_swap (u := [b]) (v := r) hu) hv
    change mk (l ++ [a]) * mk ([b] ++ r) = mk v * mk (l ++ [a]) at he
    simp only [← mul_mk,hab,mul_assoc,inv_mul_cancel_left] at he ⊢
    rw [← mul_assoc,he,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]


theorem conj_iff_rotation (hu : IsCyclicallyReduced u) (hv : IsCyclicallyReduced v) :
    IsConj (mk u) (mk v) ↔ List.IsRotated u v := by
  constructor
  · intro h
    obtain ⟨g,he⟩ := isConj_iff.mp h
    apply rotation_of_intertwine g.toWord.length le_rfl isReduced_toWord hu hv
    rw [mk_toWord,← he, mul_assoc _ g⁻¹,inv_mul_cancel,mul_one]
  intro h
  obtain ⟨n,hn,rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hn]
  nth_rw 1 [← List.take_append_drop n u]
  rw [← mul_mk,← mul_mk]
  exact isConj_iff.mpr ⟨mk (u.drop n),by rw [← mul_assoc,mul_assoc _ (mk (u.drop n)),mul_inv_cancel,mul_one]⟩

theorem sameRoot_iff_rotation (hu : IsCyclicallyReduced u) (hv : IsCyclicallyReduced v) :
    SameRoot (mk u) (mk v) ↔ List.IsRotated u v ∨ List.IsRotated u (invRev v) := by
  rw [SameRoot,inv_mk,conj_iff_rotation hu hv,conj_iff_rotation hu (cyclic_invRev hv)]

/-- Reading a representative from the usual cyclic reduction gives its
circular string or its reverse with every sign inverted. -/
theorem cyclic_word_rotation [DecidableEq α] {x : FreeGroup α}
    (hv : IsCyclicallyReduced v) (h : SameRoot x (mk v)) :
    List.IsRotated (reduceCyclically x.toWord) v ∨
      List.IsRotated (reduceCyclically x.toWord) (invRev v) := by
  apply (sameRoot_iff_rotation (reduceCyclically.isCyclicallyReduced isReduced_toWord) hv).mp
  refine SameRoot.trans (y := x) (Or.inl (isConj_iff.mpr
    ⟨mk (reduceCyclically.conjugator x.toWord),?_⟩)) h
  rw [inv_mk,mul_mk,mul_mk,reduceCyclically.conj_conjugator_reduceCyclically,mk_toWord]

end
end FerayNonpower.Joint
