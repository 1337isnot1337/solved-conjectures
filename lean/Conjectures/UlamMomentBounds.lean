import Conjectures.UlamMomentSecondBound

namespace Ulam.Moment

/-- The ordered matching test samples edges independently and drops every
list with a repeated endpoint. The normalizing factors use the original
row sizes, including the discarded lists in the sample space. -/
theorem moments : MomentBound := by
  intro n r K A R u₀ v₀ u v γ β b
  exact ⟨first b,b.second,b.marginal⟩

end Ulam.Moment
