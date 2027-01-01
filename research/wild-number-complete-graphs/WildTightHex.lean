import WildTightSets

/-! # Stable squares and the points they miss -/

namespace WildFour.Factorization.Rooted.Design.Tight
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {P : Finset C} {Q : Finset V}

theorem piece_iff :
    Q ∈ pieces F P ↔ Q.card = 4 ∧ Stable F P Q := by
  constructor
  · intro h
    obtain ⟨m,sub⟩ := mem_filter.mp h
    have four := (mem_powersetCard.mp m).2
    refine ⟨four,fun c hc => ?_⟩
    have dbl := sub hc
    rw [doubles,mem_filter,ends,← four,card_filter_eq_iff] at dbl
    exact dbl.2
  rintro ⟨four,h⟩
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,four⟩,?_⟩
  intro c hc
  rw [doubles,mem_filter,ends,← four,card_filter_eq_iff]
  exact ⟨mem_univ _,h c hc⟩

theorem pieces_stable {A : Finset (Finset V)} (sub : A ⊆ pieces F P) :
    Stable F P (A.biUnion id) := by
  intro c hc x hx
  obtain ⟨Q,q,h⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨Q,q,(piece_iff.mp (sub q)).2 c hc x h⟩

theorem leftover_stable (_p : P.card = 2) : Stable F P (leftover F P) :=
  (show Stable F P univ from fun _ _ _ _ => mem_univ _).diff
    (pieces_stable (A := pieces F P) Subset.rfl)

theorem outside_square {x : V} :
    x ∉ leftover F P ↔ ∃ Q ∈ pieces F P, x ∈ Q := by
  simp [leftover,mem_biUnion]

end WildFour.Factorization.Rooted.Design.Tight
