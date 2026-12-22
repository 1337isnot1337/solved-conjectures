import Conjectures.PCFFirstLaw
import Conjectures.PCFProbTail

/-! A color contributes once if its set of proposers is among the
allowed sets for that color. Changing a trial affects at most two colors. -/

namespace PCF.FirstLaw
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C W : Type} [DecidableEq V] [DecidableEq C] [Fintype C]

def hits (R : C → Finset (Finset V)) (S : Finset V) (f : V → Option C) :=
  univ.filter fun c => fiber f S c ∈ R c

def score (R : C → Finset (Finset V)) (S : Finset V) (f : V → Option C) :=
  ((hits R S f).card:ℝ)

theorem score_sum (R : C → Finset (Finset V)) (S : Finset V) (f : V → Option C) :
    score R S f = ∑ c, if fiber f S c ∈ R c then (1:ℝ) else 0 := by
  simp [score,hits]

private theorem score_one (R : C → Finset (Finset V)) (S : Finset V)
    (f g : V → Option C) (x : V) (h : ∀ i, i ≠ x → f i = g i) :
    score R S f - score R S g ≤ if x ∈ S then 2 else 0 := by
  by_cases hx : x ∈ S
  · let D := (f x).toFinset ∪ (g x).toFinset
    have hd : D.card ≤ 2 := by
      apply le_trans (card_union_le _ _)
      cases f x <;> cases g x <;> simp
    have sub : hits R S f ⊆ hits R S g ∪ D := by
      intro c hc
      by_cases hc' : c ∈ D
      · exact mem_union_right _ hc'
      have ne : f x ≠ some c ∧ g x ≠ some c := by simpa [D] using hc'
      have e : fiber f S c = fiber g S c := by
        ext i
        by_cases hi : i = x
        · simp [fiber,hi,ne]
        · simp [fiber,h i hi]
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e ▸ (mem_filter.mp hc).2⟩)
    rw [ite_eq_left hx, sub_le_iff_le_add']
    unfold score
    exact_mod_cast (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left hd _))
  · have e : hits R S f = hits R S g := by
      ext c
      have he : fiber f S c = fiber g S c := by
        ext i
        by_cases hi : i = x
        · simp [fiber,hi,hx]
        · simp [fiber,h i hi]
      simp [hits,he]
    simp [score,e,hx]

theorem score_changes (R : C → Finset (Finset V)) (S : Finset V)
    (draw : V → W → Option C) :
    Changes (fun x => if x ∈ S then 2 else 0)
      (fun ω => score R S (proposals draw ω)) := by
  intro x u v h
  have e : ∀ i, i ≠ x → proposals draw u i = proposals draw v i :=
    fun i hi => congrArg _ (h i hi)
  rw [abs_sub_le_iff]
  constructor
  · exact score_one R S _ _ x e
  · exact score_one R S _ _ x fun i hi => (e i hi).symm

omit [Fintype C] [DecidableEq C]

variable [Fintype V] [Fintype W] [Nonempty W] {A : V → Finset C}
  {Q : ℕ} {α : ℝ} {draw : V → W → Option C}

theorem proposer_mean (h : FirstLaw A Q α draw) (S : Finset V) :
    avg (fun ω => ((proposers (proposals draw ω) S).card:ℝ)) = α * S.card := by
  have e (ω : V → W) : ((proposers (proposals draw ω) S).card:ℝ) =
      ∑ i ∈ S, if draw i (ω i) ≠ none then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [proposers,proposals]
    congr 1
  simp only [e]
  rw [avg_sum S (fun i (ω : V → W) => if draw i (ω i) ≠ none then 1 else 0)]
  have each (i : V) :
      avg (fun ω : V → W => if draw i (ω i) ≠ none then 1 else 0) = α := by
    have he := (prob_coord i (fun w => draw i w ≠ none)).trans (h.attempt i)
    refine Eq.trans ?_ he
    unfold prob
    congr 1
    funext ω
    by_cases hs : draw i (ω i) = none <;> simp [hs]
  simp only [each,sum_const,nsmul_eq_mul]
  exact mul_comm _ _

theorem proposer_tail (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1)
    (S : Finset V) (n : ℕ) (hs : S.card ≤ n) :
    prob (fun ω => 2*α*n < ((proposers (proposals draw ω) S).card:ℝ)) ≤
      exp (-(α^2/16)*n) := by
  let f (ω : V → W) := ((proposers (proposals draw ω) S).card:ℝ)
  have diff : Changes (fun x => if x ∈ S then 2 else 0) f := by
    intro x u v hv
    have e (ω : V → W) : f ω =
        ∑ i ∈ S, if draw i (ω i) ≠ none then (1:ℝ) else 0 := by
      rw [← sum_filter]
      simp [f,proposers,proposals]
      congr 1
    dsimp only
    rw [e,e,← sum_sub_distrib]
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx,sum_eq_single_of_mem x hx]
      · split <;> split <;> norm_num
      · intro i _ hi
        simp [hv i hi]
    · rw [sum_eq_zero]
      · simp [hx]
      · intro i hi
        simp [hv i (ne_of_mem_of_not_mem hi hx)]
  refine (prob_mono ?_).trans (prob_upper _ _ diff ha hb n hs)
  intro ω hω
  have he : avg f = α*S.card := h.proposer_mean S
  rw [he]
  unfold f
  linarith only [hω,mul_le_mul_of_nonneg_left (show (S.card:ℝ) ≤ n by exact_mod_cast hs) ha.le]

end
end PCF.FirstLaw
