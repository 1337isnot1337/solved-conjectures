import HookFree
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Sequences of distinct variables
-/

namespace HookAudit.Forms
open MvPolynomial

variable {ι : Type}

abbrev Poly (ι : Type) := MvPolynomial ι ℚ

theorem of_vars (l : List ι) :
    Ideal.ofList (l.map (X : ι → Poly ι)) = Ideal.span (X '' {i | i ∈ l}) := by
  unfold Ideal.ofList
  congr 1
  exact Set.ext fun _ => List.mem_map

theorem var_free {l : List ι} (h : l.Nodup) : Free (l.map (X : ι → Poly ι)) := by
  classical
  induction l using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l a ih =>
    rw [List.nodup_append] at h
    rw [List.map_append,List.map_singleton]
    refine .snoc (ih h.1) ?_
    rw [of_vars]
    intro y hy
    rw [mem_ideal_span_X_image,support_X_mul] at hy
    rw [mem_ideal_span_X_image]
    intro m hm
    obtain ⟨i,hi,nz⟩ := hy _ (Finset.mem_map.mpr ⟨m,hm,rfl⟩)
    refine ⟨i,hi,?_⟩
    have diff := (h.2.2 i hi a (by simp)).symm
    change (Finsupp.single a (1 : ℕ) + m : ι →₀ ℕ) i ≠ 0 at nz
    simpa [Finsupp.single_apply,diff] using nz

end HookAudit.Forms
