import Conjectures.ABSSDrawDefs

namespace ABSS.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {X I T A : Finset V} {p : (V → V) → ℝ}

omit [Fintype V] in
private theorem some_match (eq : X.card = I.card) :
    ∃ f : V → V, Set.BijOn f ↑X ↑I := by
  let e : X ≃ I := Fintype.equivOfCardEq (by simpa using eq)
  let f (x : V) := if h : x ∈ X then (e ⟨x,h⟩).val else x
  have onX (x) (hx : x ∈ X) : f x = e ⟨x,hx⟩ := by simp [f,hx]
  refine ⟨f,fun x hx => ?_,?_,?_⟩
  · rw [onX x hx]
    exact (e ⟨x,hx⟩).property
  · intro x hx y hy h
    rw [onX x hx,onX y hy] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · intro i hi
    obtain ⟨x,hx⟩ := e.surjective ⟨i,hi⟩
    exact ⟨x,x.property,(onX x x.property).trans (congrArg Subtype.val hx)⟩

theorem matching (eq : X.card = I.card) : ∃ p, Matching X I p := by
  let F := univ.filter fun f : V → V => Set.BijOn f ↑X ↑I
  have mem (f : V → V) : f ∈ F ↔ Set.BijOn f ↑X ↑I := by simp [F]
  obtain ⟨f,hf⟩ := some_match eq
  have ne : 0 < F.card := card_pos.mpr ⟨f,(mem f).mpr hf⟩
  let p (f : V → V) := if f ∈ F then (F.card:ℝ)⁻¹ else 0
  refine ⟨p,fun g => by unfold p; split <;> positivity,?_,?_,?_⟩
  · unfold p
    rw [← sum_filter,show univ.filter (· ∈ F) = F by ext; simp,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  · intro g hg
    by_contra h
    exact hg (by simp [p,mem,h])
  intro x hx y hy g
  have s : Set.BijOn (Equiv.swap x y) ↑X ↑X :=
    Equiv.swap_bijOn_self (iff_of_true hx hy)
  have e : g ∘ Equiv.swap x y ∈ F ↔ g ∈ F := by
    rw [mem,mem]
    refine ⟨fun h => ?_,fun h => h.comp s⟩
    have r := h.comp s
    rwa [show (g ∘ Equiv.swap x y) ∘ Equiv.swap x y = g by ext; simp] at r
  simp [p,e]

end
end ABSS.Draw
