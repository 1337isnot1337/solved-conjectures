import Conjectures.CompoundTracePacking

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

def admissible (E : I → I → ℝ) (e : Equiv.Perm I) :=
  ∀ j, e j = j ∨ 0 < E (e j) j

def supported (E : I → I → ℝ) (e : Equiv.Perm I) :=
  univ.filter (fun j => 0 < E (e j) j)

omit [DecidableEq I] in
theorem supported_iff (E : I → I → ℝ) (e : Equiv.Perm I) (j : I) :
    j ∈ supported E e ↔ 0 < E (e j) j := by simp [supported]

omit [DecidableEq I] in
theorem invariant {e : Equiv.Perm I} (he : admissible E e) (i : I) :
    e i ∈ supported E e ↔ i ∈ supported E e := by
  by_cases hi : e i = i
  · rw [hi]
  rw [supported_iff,supported_iff]
  exact iff_of_true ((he (e i)).resolve_left (fun h => hi (e.injective h))) ((he i).resolve_left hi)

/-- Test positivity by an assignment with one point for a supported
position and zero for an unsupported diagonal position. -/
theorem assignment (hE : Positive E) (k : Degree I) :
    0 < rho E k ↔ ∃ e : Equiv.Perm I, admissible E e ∧ k.val ≤ (supported E e).card := by
  rw [cycles hE]
  constructor
  · rintro ⟨S,hs,e,he⟩
    let g : Equiv.Perm I := Equiv.Perm.ofSubtype (p:=(· ∈ S)) e
    have h (j : I) (hj : j ∈ S) : 0 < E (g j) j := by
      unfold g
      rw [Equiv.Perm.ofSubtype_apply_of_mem e hj]
      exact he ⟨j,hj⟩
    refine ⟨g,?_,hs.trans (card_le_card (fun j hj => (supported_iff E g j).mpr (h j hj)))⟩
    intro j
    by_cases hj : j ∈ S
    · exact .inr (h j hj)
    exact .inl (Equiv.Perm.ofSubtype_apply_of_not_mem e hj)
  rintro ⟨e,he,hs⟩
  refine ⟨supported E e,hs,e.subtypePerm (p:=(· ∈ supported E e)) (invariant he),?_⟩
  exact fun j => (supported_iff E e j.val).mp j.property

/-- Exact stopping rule for a maximum-weight assignment. -/
theorem zero (hE : Positive E) (k : Degree I) {e : Equiv.Perm I} (he : admissible E e)
    (hmax : ∀ f : Equiv.Perm I, admissible E f → (supported E f).card ≤ (supported E e).card) :
    rho E k = 0 ↔ (supported E e).card < k.val := by
  have hz : rho E k = 0 ↔ ¬0 < rho E k := by
    rw [not_lt]
    exact ⟨fun h => h.le,fun h => le_antisymm h (rho_nn E k)⟩
  rw [← not_le,hz,assignment hE]
  exact not_congr ⟨by rintro ⟨f,hf,hle⟩; exact hle.trans (hmax f hf),fun h => ⟨e,he,h⟩⟩

end
end CompoundTrace
