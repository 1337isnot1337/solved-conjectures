import Conjectures.CliqueFreePackingSharpLinear

/-! Expected pressure and remaining update budget. The second
endpoint pays its own mark in the budget estimate. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V A S : Type} [Fintype B] [Fintype V] [Fintype A] [Fintype S]
    [DecidableEq B] [DecidableEq V] [DecidableEq A] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {D : B → Board k V}
    {f : Weights B k V} {q d : Cell B k V → ℝ} {G : Finset (Cell B k V)}
    {π : S → ℝ} {M mark : Cell B k V → (A → S) → ℝ} {a : Rates} {ε U : ℝ}
    {b : B} {z : Fin k ⊕ V} {i j : Cell B k V}

def mixedLoad (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (f : Weights B k V) (q : Cell B k V → ℝ) (M : Cell B k V → (A → S) → ℝ)
    (z : Fin k ⊕ V) (c : Cell B k V → (A → S) → ℝ)
    (i : Cell B k V) (ω : (A → S) × (Cell B k V → Bool)) :=
  ∑ j ∈ N i, f.x j * ((M i ω.1 * M j ω.1 * c j ω.1) *
    (testFlag N q D z i ω.2 * cellFlag N q D j ω.2))

namespace LocalData
variable (h : LocalData N D f q d G π M mark a ε U)
include h

theorem mixed_cell (z : Fin k ⊕ V) (i : Cell B k V) (c : Cell B k V → (A → S) → ℝ)
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ j ∈ N i, ∀ σ, 0 ≤ c j σ ∧ c j σ ≤ C) :
    mean (trialLaw π q) (mixedLoad N D f q M z c i) ≤
      (∑ j ∈ N i, f.x j * mean (groupLaw π) (fun σ => M i σ * M j σ * c j σ)) +
      32*a.θ^2*C*a.R := by
  unfold mixedLoad
  rw [expect_tally (trialLaw π q) _ _ (fun j ω =>
    (M i ω.1 * M j ω.1 * c j ω.1) * (testFlag N q D z i ω.2 * cellFlag N q D j ω.2))]
  have aux (j : Cell B k V) (hj : j ∈ N i) :
      mean (trialLaw π q) (fun ω =>
        (M i ω.1 * M j ω.1 * c j ω.1) * (testFlag N q D z i ω.2 * cellFlag N q D j ω.2)) ≤
        mean (groupLaw π) (fun σ => M i σ * M j σ * c j σ) + 32*a.θ^2*C := by
    rw [trialLaw_mul π q (fun σ => M i σ * M j σ * c j σ)
      (fun ω => testFlag N q D z i ω * cellFlag N q D j ω)]
    have nn (σ : A → S) := mul_nonneg (h.moments.bounds i σ).1 (h.moments.bounds j σ).1
    have b0 : 0 ≤ mean (groupLaw π) (fun σ => M i σ * M j σ * c j σ) :=
      expect_nn _ h.moments.nn (fun σ => mul_nonneg (nn σ) (hb j hj σ).1)
    have b1 : mean (groupLaw π) (fun σ => M i σ * M j σ * c j σ) ≤ C := by
      calc
        _ ≤ mean (groupLaw π) (fun σ => C * (M i σ*M j σ)) := by
          apply expect_le _ h.moments.nn
          intro σ
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left (hb j hj σ).2 (nn σ)
        _ ≤ _ := by
          rw [expect_scale _ C (fun σ => M i σ*M j σ)]
          exact mul_le_of_le_one_right hc (h.moments.pair i j hj)
    have he := mul_le_mul_of_nonneg_left (h.rare.pair_mean h.graph z hj).2 b0
    linarith only [he,mul_le_mul_of_nonneg_left b1 (sq_nonneg a.θ)]
  have hu := sum_le_sum (s:=N i) (fun j hj =>
    mul_le_mul_of_nonneg_left (aux j hj) (h.pos j))
  simp only [mul_add,sum_add_distrib,← sum_mul] at hu
  have v := mul_le_mul_of_nonneg_right (h.cap i) (show 0 ≤ 32*a.θ^2*C by positivity)
  unfold mass at v
  linarith only [hu,v]

theorem pressure_cell (z : Fin k ⊕ V) (i : Cell B k V) :
    mean (trialLaw π q) (mixedLoad N D f q M z (fun _ _ => 1) i) +
      (d i + a.β*a.U*(if i ∈ G then 1 else 0))/2 ≤ mass f.x (N i) + 32*a.θ^2*a.R := by
  have he := h.mixed_cell z i (fun _ _ => 1) 1 zero_le_one (by intros; norm_num)
  simp only [mul_one,mean] at he
  unfold mean
  linarith only [he,h.moments.pressure i]

theorem budget_cell (z : Fin k ⊕ V) (i : Cell B k V) :
    mean (trialLaw π q) (mixedLoad N D f q M z
      (fun j σ => a.K-f.counter j-mark j σ) i) + a.β * Sharp.load N f.x i G ≤
        remaining N f a.K i + 32*a.θ^2*a.K*a.R := by
  have he := h.mixed_cell z i (fun j σ => a.K-f.counter j-mark j σ) a.K h.rates.counter.le
    (by
      intro j hj σ
      have hj' := h.count j (h.graph.mem i j hj)
      rcases h.moments.marks j σ with e|e <;> rw [e] <;>
        constructor <;> linarith only [hj',Nat.cast_nonneg (α:=ℝ) (f.counter j)])
  have hu := sum_le_sum (s:=N i) (fun j hj => mul_le_mul_of_nonneg_left
    (h.moments.budget i j hj (a.K-f.counter j) (by
      linarith only [h.count j (h.graph.mem i j hj)])) (h.pos j))
  have e (j : Cell B k V) : f.x j * (a.K-f.counter j-a.β*(if j ∈ G then 1 else 0)) =
      f.x j * (a.K-f.counter j) - a.β*(if j ∈ G then f.x j else 0) := by
    split <;> ring
  simp only [e,sum_sub_distrib,← mul_sum,← sum_filter] at hu
  have eq : (N i).filter (fun j => j ∈ G) = N i ∩ G := by ext; simp
  rw [eq] at hu
  unfold Sharp.load mass remaining
  simp only [mean] at he ⊢
  linarith only [he,hu]
end LocalData

omit [Fintype A] [Fintype S] [DecidableEq B] [DecidableEq V] [DecidableEq A] in
private theorem pressure_eq (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (f : Weights B k V) (q : Cell B k V → ℝ) (M mark : Cell B k V → (A → S) → ℝ)
    (a : Rates) (b : B) (z : Fin k ⊕ V) (ω : (A → S) × (Cell B k V → Bool)) :
    (tests N D f q M mark a b z ω).Y =
      ∑ i ∈ line D b z, f.u b z i * mixedLoad N D f q M z (fun _ _ => 1) i ω := by
  dsimp only [tests,provisional,retained,scores,mixedLoad,testFlag,cellFlag]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype A] [Fintype S] [DecidableEq B] [DecidableEq V] [DecidableEq A] in
private theorem budget_eq (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (f : Weights B k V) (q : Cell B k V → ℝ) (M mark : Cell B k V → (A → S) → ℝ)
    (a : Rates) (b : B) (z : Fin k ⊕ V) (ω : (A → S) × (Cell B k V → Bool)) :
    (tests N D f q M mark a b z ω).B =
      ∑ i ∈ line D b z, f.u b z i * mixedLoad N D f q M z
        (fun j σ => a.K-f.counter j-mark j σ) i ω := by
  dsimp only [tests,provisional,retained,scores,mixedLoad,testFlag,cellFlag]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

namespace LocalData
variable (h : LocalData N D f q d G π M mark a ε U)
include h

theorem pressure_test (l : LineData D f b z) :
    mean (trialLaw π q) (fun ω => (tests N D f q M mark a b z ω).Y) +
      (tally D f b z d + a.U*(a.β*tally D f b z (fun i => if i ∈ G then 1 else 0)))/2 ≤
        tally D f b z (fun i => mass f.x (N i)) + 64*a.θ^2*a.R := by
  simp only [pressure_eq]
  rw [expect_tally (trialLaw π q) _ _ (mixedLoad N D f q M z (fun _ _ => 1))]
  have hu := sum_le_sum (s:=line D b z) (fun i hi =>
    mul_le_mul_of_nonneg_left (h.pressure_cell z i) (l.pos i hi))
  have e (i : Cell B k V) : f.u b z i * ((d i + a.β*a.U*(if i ∈ G then 1 else 0))/2) =
      (f.u b z i * d i + a.U*(a.β*(f.u b z i * (if i ∈ G then 1 else 0)))) / 2 := by ring
  simp only [mul_add,e,sum_add_distrib,← sum_div,← mul_sum,← sum_mul] at hu
  unfold tally
  linarith only [hu,mul_le_mul_of_nonneg_right l.upper
    (mul_nonneg (sq_nonneg a.θ) h.rates.load.le)]

theorem budget_test (l : LineData D f b z) :
    mean (trialLaw π q) (fun ω => (tests N D f q M mark a b z ω).B) +
      a.β*tally D f b z (fun i => Sharp.load N f.x i G) ≤
        tally D f b z (remaining N f a.K) + 64*a.θ^2*a.K*a.R := by
  simp only [budget_eq]
  rw [expect_tally (trialLaw π q) _ _
    (mixedLoad N D f q M z (fun j σ => a.K-f.counter j-mark j σ))]
  have hu := sum_le_sum (s:=line D b z) (fun i hi =>
    mul_le_mul_of_nonneg_left (h.budget_cell z i) (l.pos i hi))
  have e (i : Cell B k V) : f.u b z i * (a.β * Sharp.load N f.x i G) =
      a.β * (f.u b z i * Sharp.load N f.x i G) := mul_left_comm _ _ _
  simp only [mul_add,e,sum_add_distrib,← mul_sum,← sum_mul] at hu
  unfold tally
  linarith only [hu,mul_le_mul_of_nonneg_right l.upper
    (mul_nonneg (mul_nonneg (sq_nonneg a.θ) h.rates.counter.le) h.rates.load.le)]

end LocalData
end
end CliqueFreePacking.Sharp
