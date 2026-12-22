import Conjectures.EightCycleBoundaryPower

namespace EightCycle.Boundary.Random
open Finset PCF Quad
open scoped Classical
noncomputable section

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]
    {t : ℕ}

/-- Union bound over arbitrary pairs of sets, charged separately
at each pair of cardinalities. -/
theorem choices (ha : Fintype.card A = t^192) (hb : Fintype.card B = t^192)
    (ht : 400 ≤ t) (E : Finset A → Finset B → Ω → Prop)
    (h : ∀ x y : ℕ, ∃ q : ℝ, 0 ≤ q ∧
      (↑((t^192)^x : ℕ):ℝ) * ((↑((t^192)^y : ℕ):ℝ) * q) ≤ (1/(t:ℝ))^400 ∧
      ∀ (U : Finset A) (V : Finset B), U.card = x → V.card = y → prob (E U V) ≤ q) :
    prob (fun w => ∃ U V, E U V w) ≤ 1/32 := by
  let event x y (w : Ω) :=
    ∃ U ∈ powersetCard x univ, ∃ V ∈ powersetCard y univ, E U V w
  let sizes := range (t^192+1)
  have hs : sizes.card ≤ t^192+1 := (card_range _).le
  have full (w : Ω) : (∃ U V, E U V w) → ∃ x ∈ sizes, ∃ y ∈ sizes, event x y w := by
    rintro ⟨U,V,bad⟩
    exact ⟨U.card,mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ U).trans_eq ha)),
      V.card,mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ V).trans_eq hb)),
      U,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
      V,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,bad⟩
  refine (prob_mono full).trans (le_trans ?_ (sizes_cost ht))
  refine union_le hs (by positivity) ?_
  intro x _
  refine union_le hs (by positivity) ?_
  intro y _
  obtain ⟨q,hq,cost,all⟩ := h x y
  have p : 1 ≤ t^192 := Nat.pow_pos (by omega)
  unfold event
  refine le_trans ?_ cost
  refine union_le (patterns le_rfl ha.le p) (by positivity) ?_
  intro U hu
  refine union_le (patterns le_rfl hb.le p) hq ?_
  intro V hv
  exact all U V (mem_powersetCard.mp hu).2 (mem_powersetCard.mp hv).2

end
end EightCycle.Boundary.Random
