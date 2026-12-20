import Conjectures.PathPairSample

namespace PathPair.Price
open Real PCF Finset
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [Nonempty X]

/-- A union bound over subsets of independent coordinates. -/
theorem many {s b : ℝ} (hb : 0 ≤ b) (E : X → Prop)
    (he : prob E ≤ exp (-b)) :
    prob (fun ω : V → X =>
      s < ((univ.filter fun i => E (ω i)).card : ℝ)) ≤
      2^(Fintype.card V) * exp (-b*s) := by
  let U := (univ : Finset V).powerset.filter fun T => s < (T.card:ℝ)
  let bad (T : Finset V) (ω : V → X) := ∀ i ∈ T, E (ω i)
  have h (T : Finset V) (ht : T ∈ U) : prob (bad T) ≤ exp (-b*s) := by
    rw [show bad T = (fun ω : V → X => ∀ i ∈ T, E (ω i)) from rfl,
      prob_all T (fun _ => E),prod_const]
    refine (pow_le_pow_left₀ (prob_nonneg _) he T.card).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    have hs := (mem_filter.mp ht).2
    linarith only [mul_le_mul_of_nonneg_left hs.le hb]
  refine (prob_mono ?_).trans ((prob_exists U bad).trans ((sum_le_sum h).trans ?_))
  · intro ω hω
    let T := univ.filter fun i => E (ω i)
    exact ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hω⟩,
      fun i hi => (mem_filter.mp hi).2⟩
  · rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have hcard : U.card ≤ 2^(Fintype.card V) := by
      refine (card_le_card (show U ⊆ (univ : Finset V).powerset from filter_subset _ _)).trans_eq ?_
      rw [card_powerset,card_univ]
    exact_mod_cast hcard

end
end PathPair.Price
