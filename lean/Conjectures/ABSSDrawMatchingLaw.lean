import Conjectures.ABSSDrawMatchingExist
import Conjectures.ABSSDrawProduct

namespace ABSS.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {X I T A : Finset V} {p : (V → V) → ℝ}

namespace Matching

theorem total (h : Matching X I p) (a : V → ℝ) (f : V → V) (hf : p f ≠ 0) :
    ∑ z ∈ X, a (f z) = ∑ i ∈ I, a i := by
  have b := h.bij f hf
  exact sum_bij (fun z _ => f z) (fun z hz => b.mapsTo hz)
    (fun _ hx _ hy e => b.injOn hx hy e) (fun _ hi => by obtain ⟨z,hz,h⟩ := b.surjOn hi; exact ⟨z,hz,h⟩) (fun _ _ => rfl)

theorem size (h : Matching X I p) : X.card = I.card := by
  obtain ⟨f,hf⟩ : ∃ f, p f ≠ 0 := by
    by_contra! eq
    have e := h.one
    simp [eq] at e
  have b := h.bij f hf
  exact card_bij (fun z _ => f z) (fun z hz => b.mapsTo hz)
    (fun _ hx _ hy e => b.injOn hx hy e) (fun _ hi => by obtain ⟨z,hz,h⟩ := b.surjOn hi; exact ⟨z,hz,h⟩)

theorem conditional (h : Matching X I p) (A : Finset V) (a : (V → V) → V → ℝ)
    (locality : ∀ f g, (∀ x ∈ A, f x = g x) → a f = a g) :
    Exchange (X \ A) p (fun f z => a f (f z)) := by
  refine ⟨h.nn,h.one,fun x hx y hy => ?_⟩
  let e (f : V → V) := f ∘ Equiv.swap x y
  have inv : Function.Involutive e := fun f => by ext z; simp [e]
  refine ⟨inv.toPerm,h.swap x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1,fun f _ z _ => ?_⟩
  have eq : a (e f) = a f := by
    refine locality _ _ fun w hw => ?_
    have ne := ne_of_mem_of_not_mem hw (mem_sdiff.mp hx).2
    have ne' := ne_of_mem_of_not_mem hw (mem_sdiff.mp hy).2
    simp [e,Equiv.swap_apply_of_ne_of_ne ne ne']
  exact congrFun eq (f (Equiv.swap x y z))

theorem exchange (h : Matching X I p) (a : V → ℝ) :
    Exchange X p (fun f z => a (f z)) := by
  simpa using h.conditional ∅ (fun _ => a) (fun _ _ _ => rfl)

end Matching

end
end ABSS.Draw
