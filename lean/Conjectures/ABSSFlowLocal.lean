import Conjectures.ABSSFlowUnion

/-! An asymmetric local lemma with sum budgets. A successful outcome can be chosen in the support. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

variable {Ω E : Type} [DecidableEq E] [Fintype Ω] {p : Ω → ℝ}
  {bad : E → Ω → Prop} {cost : E → ℝ} {S T : Finset E}

private theorem conditional (nn : ∀ ω, 0 ≤ p ω)
    (N : E → Finset E) (cn : ∀ i, 0 ≤ cost i)
    (budget : ∀ i, ∑ j ∈ N i, cost j ≤ 1/4)
    (rare : ∀ i T, Disjoint T (N i) →
      chance p (fun ω => bad i ω ∧ avoid bad T ω) ≤ cost i * chance p (avoid bad T))
    (S : Finset E) (i : E) :
    chance p (fun ω => bad i ω ∧ avoid bad S ω) ≤ 2 * cost i * chance p (avoid bad S) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let T := S \ N i
    have sub : T ⊆ S := sdiff_subset
    have d : Disjoint T (N i) :=
      disjoint_left.mpr (fun _ ht => (mem_sdiff.mp ht).2)
    have lower : chance p (avoid bad T) ≤ 2 * chance p (avoid bad S) := by
      by_cases same : S ⊆ T
      · rw [Subset.antisymm sub same]
        linarith [chance_nonneg nn (avoid bad S)]
      apply loss nn (N i) (fun _ hs hn => mem_sdiff.mpr ⟨hs,hn⟩)
        (cost:=cost) (fun j _ => ih T ⟨sub,same⟩ j)
      exact (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun j _ _ => cn j)).trans
        (budget i)
    have h := rare i T d
    have upper := mul_le_mul_of_nonneg_left lower (cn i)
    refine (chance_mono nn (F:=fun ω => bad i ω ∧ avoid bad T ω) ?_).trans ?_
    · exact fun _ a => ⟨a.1,fun j hj => a.2 j (sub hj)⟩
    linarith

theorem local_lemma [Fintype E] (one : ∑ ω, p ω = 1)
    (nn : ∀ ω, 0 ≤ p ω)
    (N : E → Finset E) (cn : ∀ i, 0 ≤ cost i)
    (budget : ∀ i, ∑ j ∈ N i, cost j ≤ 1/4)
    (rare : ∀ i T, Disjoint T (N i) →
      chance p (fun ω => bad i ω ∧ avoid bad T ω) ≤ cost i * chance p (avoid bad T)) (self : ∀ i, i ∈ N i) :
    ∃ ω, 0 < p ω ∧ ∀ i, ¬ bad i ω := by
  have pos (S : Finset E) : 0 < chance p (avoid bad S) := by
    induction S using Finset.induction_on with
    | empty => simp [chance_eq,avg,avoid,one]
    | @insert i S _ ih =>
      have sub (ω : Ω) (a : avoid bad S ω) :
          avoid bad (insert i S) ω ∨ (bad i ω ∧ avoid bad S ω) := by
        by_cases b : bad i ω
        · exact Or.inr ⟨b,a⟩
        exact Or.inl (by simpa only [avoid,forall_mem_insert] using And.intro b a)
      have hi := (single_le_sum (f:=cost) (fun j _ => cn j) (self i)).trans (budget i)
      have h := (chance_mono nn sub).trans
        (chance_or nn _ (fun ω => bad i ω ∧ avoid bad S ω))
      linarith [conditional nn N cn budget rare S i,mul_le_mul_of_nonneg_right hi ih.le]
  by_contra no
  apply (pos univ).not_ge
  apply sum_nonpos
  intro ω hω
  exact le_of_not_gt (fun hp => no ⟨ω,hp,fun i => (mem_filter.mp hω).2 i (mem_univ i)⟩)

end
end ABSS.Flow
