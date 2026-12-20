import Conjectures.PCFFirstCount

/-! Probability that precisely a specified set proposes one color. -/

namespace PCF.FirstLaw
open Finset
open scoped Classical
noncomputable section

variable {V C W : Type} [Fintype W] [Nonempty W]
  {A : V → Finset C} {Q : ℕ} {α : ℝ} {draw : V → W → Option C}

private theorem avoid (h : FirstLaw A Q α draw) (ha : 0 ≤ α) (i : V) (c : C) :
    1 - α/Q ≤ prob (fun w => draw i w ≠ some c) := by
  have ht : prob (fun w => draw i w = some c) ≤ α/Q := by
    by_cases hc : c ∈ A i
    · exact (h.atom i c hc).le
    · have e (w : W) : draw i w ≠ some c := fun he => hc (h.valid i w c he)
      simp [prob,e,avg_const]
      positivity
  have he : prob (fun w => draw i w = some c) + prob (fun w => draw i w ≠ some c) = 1 := by
    unfold prob
    rw [← avg_add]
    refine Eq.trans ?_ (avg_const (S:=W) 1)
    congr 1
    funext w
    by_cases hw : draw i w = some c <;> simp [hw]
  linarith

variable [Fintype V] [DecidableEq V] [DecidableEq C]

theorem exact_color (h : FirstLaw A Q α draw) (ha : 0 ≤ α) (hb : α ≤ 1)
    {S T : Finset V} (hs : S.card ≤ Q) (ht : T ⊆ S) (c : C) (hc : ∀ i ∈ T, c ∈ A i) :
    (1-α)*(α/Q)^T.card ≤ prob (fun ω => fiber (proposals draw ω) S c = T) := by
  let P (i : V) (w : W) := draw i w = some c ↔ i ∈ T
  refine le_trans ?_ (prob_mono (E:=fun ω : V → W => ∀ i ∈ S, P i (ω i)) ?_)
  · rw [prob_all S P,← prod_sdiff ht]
    have he (i : V) (hi : i ∈ T) : prob (P i) = α/Q := by
      simpa [P,hi] using h.atom i c (hc i hi)
    rw [prod_congr rfl he,prod_const]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hQ : (1:ℝ) ≤ Q := by exact_mod_cast h.pos
    have hα : 0 ≤ α/Q := by positivity
    have hα' : α/Q ≤ 1 := div_le_one_of_le₀ (hb.trans hQ) (by positivity)
    have hm : ((S \ T).card:ℝ) ≤ Q :=
      by exact_mod_cast (card_le_card sdiff_subset).trans hs
    calc
      _ ≤ 1 + ((S \ T).card:ℝ) * -(α/Q) := by
        have eq : (Q:ℝ)*(α/Q) = α := by
          have := h.pos
          field_simp
        linarith only [eq,mul_le_mul_of_nonneg_right hm hα]
      _ ≤ (1 + -(α/Q))^(S \ T).card := one_add_mul_le_pow (by linarith) _
      _ ≤ _ := by
        rw [← prod_const]
        apply prod_le_prod₀ (fun _ _ => by linarith)
        intro i hi
        have hn := (mem_sdiff.mp hi).2
        simpa [P,hn,sub_eq_add_neg] using h.avoid ha i c
  · intro ω hω
    ext i
    by_cases hi : i ∈ S
    · rw [fiber,mem_filter,and_iff_right hi]
      exact hω i hi
    · have hn : i ∉ T := fun h => hi (ht h)
      simp [fiber,hi,hn]

variable [Fintype C]

theorem score_mean (h : FirstLaw A Q α draw) (ha : 0 ≤ α) (hb : α ≤ 1)
    {S : Finset V} (hs : S.card ≤ Q) (R : C → Finset (Finset V)) (n : ℕ)
    (good : ∀ c, ∀ T ∈ R c, T ⊆ S ∧ T.card = n ∧ ∀ i ∈ T, c ∈ A i) :
    (∑ c, ((R c).card:ℝ)) * ((1-α)*(α/Q)^n) ≤
      avg (fun ω => score R S (proposals draw ω)) := by
  have e (ω : V → W) : score R S (proposals draw ω) =
      ∑ c, ∑ T ∈ R c, if fiber (proposals draw ω) S c = T then (1:ℝ) else 0 := by
    rw [score_sum]
    simp
  simp only [e]
  rw [sum_mul,avg_sum univ (fun c (ω : V → W) =>
    ∑ T ∈ R c, if fiber (proposals draw ω) S c = T then 1 else 0)]
  apply sum_le_sum
  intro c _
  rw [avg_sum (R c) (fun T (ω : V → W) =>
    if fiber (proposals draw ω) S c = T then 1 else 0),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro T hT
  obtain ⟨sub,card,mem⟩ := good c T hT
  rw [← card]
  refine (h.exact_color ha hb hs sub c mem).trans (le_of_eq ?_)
  unfold prob
  congr 1
  funext ω
  split <;> simp_all only

end
end PCF.FirstLaw
