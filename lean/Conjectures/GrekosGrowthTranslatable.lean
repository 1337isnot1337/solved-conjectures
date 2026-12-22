import Conjectures.GrekosGrowthUniform

/-! In the group of differences, it suffices to check translations
by elements of the semigroup. If g = a − b and n − a lies in T, then
n − g also lies in T by closure under addition of b. -/

namespace GrekosOrderGrowth.Uniform
open Pointwise

theorem translatable {G : Type*} [AddCommGroup G] {T : Set G}
    (closed : ∀ a ∈ T, ∀ b ∈ T, a+b ∈ T)
    (diff : T - T = Set.univ) (shift : ∀ a ∈ T, (T \ (T + {a})).Finite)
    (g : G) : {n | n ∈ T ∧ n - g ∉ T}.Finite := by
  have hg : g ∈ T - T := by rw [diff]; exact Set.mem_univ _
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_sub.mp hg
  apply (shift a ha).subset
  rintro n ⟨hn,he⟩
  refine ⟨hn,fun h => he ?_⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp h
  rw [Set.mem_singleton_iff] at hy
  rw [hy,show x+a-(a-b) = x+b by abel]
  exact closed x hx b hb

end GrekosOrderGrowth.Uniform
