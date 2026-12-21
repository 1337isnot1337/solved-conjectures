import Conjectures.EightCycleQuadFail

namespace EightCycle.Quad
open Finset PCF
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R : A → B → Prop} {h k : ℕ}

theorem prob_side [DecidableEq A] [DecidableEq B] (u : GraphBounds R h)
    (hk : 4 ≤ k) (hs : Fintype.card A + Fintype.card B ≤ 2^(k/8)) :
    prob (fun w : A × B → Bool => ∃ c ∈ univ, ¬Bound (keep R c w) h k) ≤ 1/4 := by
  have hc : (univ : Finset Bool).card ≤ 2 := by simp
  refine (union_le hc (by norm_num : (0:ℝ) ≤ 1/8) (E:=fun c w =>
    ¬Bound (keep R c w) h k) (fun c _ => prob_fail u c hk hs)).trans ?_
  norm_num

/-- Color all incidences with two colors. Both colors work on both
sides with positive probability, so retaining a larger color class
loses at most half the incidences. -/
theorem thinning (u : GraphBounds R h) (hk : 4 ≤ k)
    (hs : Fintype.card A + Fintype.card B ≤ 2^(k/8)) :
    ∃ T : A → B → Prop, (∀ ⦃x b⦄, T x b → R x b) ∧
      (arcs R).card ≤ 2*(arcs T).card ∧ Bound T h k ∧ Bound (flip T) h k := by
  let E (w : A × B → Bool) := ∃ c ∈ univ, ¬Bound (keep R c w) h k
  let F (w : A × B → Bool) := ∃ c ∈ univ, ¬Bound (flip (keep R c w)) h k
  have left : prob E ≤ 1/4 := prob_side u hk hs
  have right : prob F ≤ 1/4 := by
    let e := (Equiv.prodComm A B).arrowCongr (Equiv.refl Bool)
    have hi := prob_side (dual_bounds u) hk (by rwa [add_comm])
    rw [← prob_equiv e] at hi
    exact hi
  have ex : ∃ w, ¬ (E w ∨ F w) := by
    by_contra! bad
    have one : prob (fun w => E w ∨ F w) = 1 := by simp [prob,bad,avg_const]
    linarith only [one,prob_or E F,left,right]
  obtain ⟨w,good⟩ := ex
  obtain ⟨c,hc⟩ := half_incidence R w
  exact ⟨keep R c w,keep_sub R c w,hc,
    by_contra fun hc' => good (Or.inl ⟨c,mem_univ _,hc'⟩),
    by_contra fun hc' => good (Or.inr ⟨c,mem_univ _,hc'⟩)⟩

end
end EightCycle.Quad
