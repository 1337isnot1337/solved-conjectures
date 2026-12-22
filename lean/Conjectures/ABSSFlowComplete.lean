import Conjectures.ABSSFlowAssignment

/-! Assemble the sampled bijections into a conflict-free bijection of all active rows onto their active labels. -/

namespace ABSS
open Finset
open scoped Classical
noncomputable section

open Flow

theorem assign_blocks {V : Type} [Fintype V] [DecidableEq V] (X I : Finset V)
    (g h : V → V) (R L : V → V → Prop) (w : V → V → ℝ)
    {b K : ℝ} (pb : 0 < b)
    (rs : ∀ ⦃x y⦄, R x y → R y x) (ls : ∀ ⦃i j⦄, L i j → L j i)
    (apart : ∀ x ∈ X, ∀ y ∈ X, R x y → g x ≠ g y)
    (ok : ∀ z, Block (fiber X g z) (fiber I h z) w b K)
    (small : ∀ z, ∑ t, (pairs R (fiber X g z) (fiber X g t):ℝ) *
      pairs L (fiber I h z) (fiber I h t) ≤ b^2/(100000*K^2)) :
    ∃ f : V → V, Set.BijOn f ↑X ↑I ∧
      (∀ x ∈ X, h (f x) = g x ∧ 0 < w x (f x)) ∧
      ∀ x ∈ X, ∀ y ∈ X, R x y → ¬L (f x) (f y) := by
  obtain ⟨u,bij,pos,good⟩ := assign pb rs ls ok small
  let f (x : V) := u (g x) x
  have src (x) (hx : x ∈ X) : x ∈ fiber X g (g x) := mem_fiber.mpr ⟨hx,rfl⟩
  have map (x) (hx : x ∈ X) : f x ∈ I ∧ h (f x) = g x :=
    mem_fiber.mp ((bij (g x)).mapsTo (src x hx))
  refine ⟨f,⟨fun x hx => (map x hx).1,?_,?_⟩,
    fun x hx => ⟨(map x hx).2,pos _ x (src x hx)⟩,
    fun x hx y hy xy => good _ _ (apart x hx y hy xy) x (src x hx) y (src y hy) xy⟩
  · intro x hx y hy eq
    have same : g x = g y := (map x hx).2.symm.trans ((congrArg h eq).trans (map y hy).2)
    have mem : x ∈ fiber X g (g y) := mem_fiber.mpr ⟨hx,same⟩
    unfold f at eq
    rw [same] at eq
    exact (bij _).injOn mem (src y hy) eq
  intro i hi
  obtain ⟨x,hx,eq⟩ := (bij (h i)).surjOn
    (show i ∈ fiber I h (h i) from mem_fiber.mpr ⟨hi,rfl⟩)
  obtain ⟨a,e⟩ := mem_fiber.mp hx
  exact ⟨x,a,by unfold f; rw [e]; exact eq⟩

end
end ABSS
