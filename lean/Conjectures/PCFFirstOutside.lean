import Conjectures.PCFSlackCount

/-! Expose the proposals outside S. Except for the cost of this
exposure, any lower estimate by a color score has a one-sided tail. -/

namespace PCF.FirstLaw
open Finset Real
noncomputable section

variable {V C W : Type} [DecidableEq V] {N : V → Finset V} {S : Finset V}
  {A : V → Finset C} {Q : ℕ} {α : ℝ} {draw : V → W → Option C}

def Sparse (N : V → Finset V) (S : Finset V) (f : V → Option C) (Q : ℕ) (α : ℝ) :=
  ∀ i ∈ S, ((proposers f (N i \ S)).card:ℝ) ≤ 2*α*Q

variable [Fintype V] [Fintype W] [Nonempty W]

theorem outside_tail (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1)
    (deg : ∀ i, (N i).card ≤ Q) (S : Finset V) :
    prob (fun ω => ¬ Sparse N S (proposals draw ω) Q α) ≤
      S.card * exp (-(α^2/16)*Q) := by
  let F (i : V) (ω : V → W) :=
    2*α*Q < ((proposers (proposals draw ω) (N i \ S)).card:ℝ)
  refine (prob_mono ?_).trans ((prob_exists S F).trans ?_)
  · intro ω he
    by_contra! hh
    exact he fun i hi => le_of_not_gt (hh i hi)
  · rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i _ => h.proposer_tail ha hb _ _ ((card_le_card sdiff_subset).trans (deg i))

variable [DecidableEq C] [Fintype C]

theorem outside_lower (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1)
    (deg : ∀ i, (N i).card ≤ Q) (S : Finset V) (n : ℕ) (hs : S.card ≤ n)
    (E : (V → Option C) → Prop) (t : ℝ) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (local_est : ∀ f, Sparse N S f Q α → ∃ R : C → Finset (Finset V),
      t + δ*n ≤ avg (fun ω => score R S (proposals draw ω)) ∧
      ∀ g, (∀ i, i ∉ S → g i = f i) → E g → score R S g < t) :
    prob (fun ω => E (proposals draw ω)) ≤
      S.card * exp (-(α^2/16)*Q) + exp (-(δ^2/16)*n) := by
  refine le_trans (prob_split S _ (fun ω => ¬ Sparse N S (proposals draw ω) Q α)
    (exp_pos _).le ?_) (add_le_add_left (h.outside_tail ha hb deg S) _)
  intro u hu
  obtain ⟨R,he,hit⟩ := local_est _ (not_not.mp hu)
  refine (prob_mono ?_).trans (prob_lower _ _ (score_changes R S draw) hd hd' n hs)
  intro v hv
  let g := proposals draw (mix S u v)
  have hout : ∀ i, i ∉ S → g i = proposals draw u i := by
    intro i hi
    simp [g,proposals,mix,hi]
  have hh := hit g hout hv
  have eq : score R S g = score R S (proposals draw v) := by
    unfold score hits
    have hf (c : C) : fiber g S c = fiber (proposals draw v) S c := by
      ext i
      rw [fiber,fiber,mem_filter,mem_filter]
      by_cases hi : i ∈ S <;> simp [g,proposals,mix,hi]
    simp only [hf]
  rw [eq] at hh
  exact hh.trans_le (le_sub_iff_add_le.mpr he)

end
end PCF.FirstLaw
