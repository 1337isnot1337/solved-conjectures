import Conjectures.TutteGrowth.Geometry

/-!
# Moving the marked boundary

Each vertex either has the ordinary weight, is pinned at zero or carries the
multiplier produced by an earlier deletion. We track the marked vertices explicitly.
Vertices away from the distinguished component must have access to a pin or mark.
After deleting a root edge, any newly separated component contains an endpoint.
-/

namespace TutteGrowth

open Finset

variable {V : Type*} {v u x : V} {E : Finset (Sym2 V)} {S : Finset V}
  {w c z : ℝ} {ζ : V → ℝ} {L M d h : ℕ}

structure Marks (w c z : ℝ) (E : Finset (Sym2 V)) (ζ : V → ℝ)
    (S : Finset V) (v : V) (M L : ℕ) : Prop where
  count : S.card ≤ M
  marked : ∀ x ∈ S, ζ x = (c + w) / c * z
  plain : ∀ x ∉ S, ζ x = 0 ∨ ζ x = z
  apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Within E L x y
  clear : ∀ x, Within E L v x → x ∉ S ∧ ζ x = z
  access : ∀ x, join ⊥ E v x ∨ ∃ g, join ⊥ E g x ∧ (ζ g = 0 ∨ g ∈ S)

namespace Marks

theorem budget {K : ℝ} (m : Marks w c z E ζ S v M L) (hz : 0 ≤ z)
    (hK : 1 ≤ K) (ha : |(c + w) / c| ≤ K) : Budget ζ z K M := by
  have small : ∀ x ∉ S, |ζ x| ≤ z := by
    intro x hx
    rcases m.plain x hx with h | h
    · rwa [h, abs_zero]
    · rw [h, abs_of_nonneg hz]
  refine ⟨S, m.count, fun x => ?_, small⟩
  by_cases hx : x ∈ S
  · rw [m.marked x hx, abs_mul, abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_right ha hz
  · exact (small x hx).trans (le_mul_of_one_le_left hz hK)

variable [DecidableEq V]

theorem split (m : Marks w c z E ζ S v M L) (e : s(v, u) ∈ E) (x : V) :
    join ⊥ (E.erase s(v, u)) v x ∨ join ⊥ (E.erase s(v, u)) u x ∨
      ∃ g, join ⊥ (E.erase s(v, u)) g x ∧ (ζ g = 0 ∨ g ∈ S) := by
  rcases m.access x with h | ⟨g, h, hg⟩
  · rcases (join_erase_iff e).mp h with h | h | h
    · exact .inl h
    · exact .inr (.inl h.2)
    · exact .inl h.2
  · rcases (join_erase_iff e).mp h with h | h | h
    · exact .inr (.inr ⟨g, h, hg⟩)
    · exact .inr (.inl h.2)
    · exact .inl h.2

variable [Fintype V]

/-- Keep the root and give the opposite endpoint the multiplier. -/
theorem stay (m : Marks w c z E ζ S v M (L + 1)) (g : Geometry E v d h (L + 1))
    (e : s(v, u) ∈ E) :
    Marks w c z (E.erase s(v, u)) (mark w c ζ u) (insert u S) v (M + 1) L := by
  have hu := (m.clear u (.step e .refl)).2
  have far : ∀ x ∈ S, ¬ Within (E.erase s(v, u)) L u x :=
    fun x hx hr => (m.clear x (.step e (hr.weaken (erase_subset _ _) le_rfl))).1 hx
  refine ⟨(card_insert_le ..).trans (Nat.add_le_add_right m.count 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases he : x = u
    · rw [mark, he, Function.update_self, hu]
    · rw [mark, Function.update_of_ne he]
      exact m.marked x ((mem_insert.mp hx).resolve_left he)
  · intro x hx
    have he : x ≠ u := fun h => hx (h ▸ mem_insert_self ..)
    rw [mark, Function.update_of_ne he]
    exact m.plain x fun h => hx (mem_insert_of_mem h)
  · intro x hx y hy hxy hr
    rcases mem_insert.mp hx with rfl | hxS <;> rcases mem_insert.mp hy with rfl | hyS
    · exact hxy rfl
    · exact far y hyS hr
    · exact far x hxS hr.symm
    · exact m.apart x hxS y hyS hxy (hr.weaken (erase_subset _ _) (by omega))
  · intro x hx
    have he : x ≠ u := by
      rintro rfl
      exact g.after_delete e (hx.weaken (by rfl) (by omega))
    have ho := m.clear x (hx.weaken (erase_subset _ _) (by omega))
    exact ⟨fun h => (mem_insert.mp h).elim he ho.1, by rw [mark, Function.update_of_ne he, ho.2]⟩
  · intro x
    rcases m.split e x with h | h | ⟨y, h, hy⟩
    · exact .inl h
    · exact .inr ⟨u, h, .inr (mem_insert_self ..)⟩
    · refine .inr ⟨y, h, ?_⟩
      by_cases he : y = u
      · exact .inr (mem_insert.mpr (.inl he))
      · rw [mark, Function.update_of_ne he]
        exact hy.imp_right mem_insert_of_mem

/-- Move to the opposite endpoint and pin the old root. -/
theorem move (m : Marks w c z E ζ S v M (L + 1)) (g : Geometry E v d h (L + 1))
    (e : s(v, u) ∈ E) :
    Marks w c z (E.erase s(v, u)) (Function.update ζ v 0) S u M L := by
  have hv := (m.clear v .refl).1
  refine ⟨m.count, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have he : x ≠ v := fun h => hv (h ▸ hx)
    rw [Function.update_of_ne he, m.marked x hx]
  · intro x hx
    by_cases he : x = v
    · exact .inl (by rw [he, Function.update_self])
    · rw [Function.update_of_ne he]
      exact m.plain x hx
  · intro x hx y hy hxy hr
    exact m.apart x hx y hy hxy (hr.weaken (erase_subset _ _) (by omega))
  · intro x hx
    have he : x ≠ v := by
      rintro rfl
      exact g.after_delete e (hx.symm.weaken (by rfl) (by omega))
    rw [Function.update_of_ne he]
    exact m.clear x (.step e (hx.weaken (erase_subset _ _) le_rfl))
  · intro x
    rcases m.split e x with h | h | ⟨y, h, hy⟩
    · exact .inr ⟨v, h, .inl (Function.update_self ..)⟩
    · exact .inl h
    · refine .inr ⟨y, h, ?_⟩
      by_cases he : y = v
      · exact .inl (by rw [he, Function.update_self])
      · rwa [Function.update_of_ne he]

end Marks

end TutteGrowth
