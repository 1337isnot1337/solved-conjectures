import Mathlib

namespace Prove2MeHajnalSingularCardinalThreshold

abbrev Ground (μ : Cardinal.{0}) := (Order.succ μ).ord.ToType

noncomputable def ordinalThreshold (μ : Cardinal.{0}) : Ordinal.{0} :=
  μ.ord * μ.ord.cof.ord

noncomputable def subsetOrderType {α : Type} [LinearOrder α] [WellFoundedLT α]
    (S : Set α) : Ordinal.{0} :=
  Ordinal.type (α := S) (· < ·)

def IsAlmostDisjointFamily (μ : Cardinal.{0}) (F : Set (Set (Ground μ))) : Prop :=
  (∀ A ∈ F, Cardinal.mk A = μ) ∧
    ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Cardinal.mk (A ∩ B : Set (Ground μ)) < μ

end Prove2MeHajnalSingularCardinalThreshold
