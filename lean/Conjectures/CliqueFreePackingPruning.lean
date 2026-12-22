import Conjectures.CliqueFreePackingUniform

/-!
# Pruning after resource restoration

The two deletion tests use the same pre-pruning state. The score of
a deleted cell pays for its mass once, even when both tests fail.
For a surviving cell the only remaining change is a reduction in load.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I : Type} {N N' : I → Finset I} {x : I → ℝ} {μ Λ K p : ℝ}

def prune (N : I → Finset I) (μ Λ : ℝ) (x : I → ℝ) (i : I) :=
  if x i ≤ μ ∧ load N x i ≤ Λ then x i else 0

def mass (p : ℝ) (R : Finset I) (x : I → ℝ) :=
  p * ∑ i ∈ R, x i

def score (K p : ℝ) (N : I → Finset I) (R : Finset I) (x : I → ℝ) :=
  p * ∑ i ∈ R, (entropy K (x i) + x i * load N x i)

theorem prune_le (hx : ∀ i, 0 ≤ x i) (i : I) :
    0 ≤ prune N μ Λ x i ∧ prune N μ Λ x i ≤ x i := by
  unfold prune
  split <;> simp [hx i]

theorem load_prune_le (hx : ∀ i, 0 ≤ x i) (sub : ∀ i, N' i ⊆ N i) (i : I) :
    load N' (prune N μ Λ x) i ≤ load N x i :=
  (sum_le_sum (s:=N' i) fun j _ => (prune_le hx j).2).trans
    (sum_le_sum_of_subset_of_nonneg (sub i) fun j _ _ => hx j)

theorem prune_caps (hx : ∀ i, 0 ≤ x i) (sub : ∀ i, N' i ⊆ N i) {i : I}
    (hi : 0 < prune N μ Λ x i) :
    prune N μ Λ x i ≤ μ ∧ load N' (prune N μ Λ x) i ≤ Λ := by
  have h : x i ≤ μ ∧ load N x i ≤ Λ := by
    by_contra h
    simp [prune,h] at hi
  exact ⟨(prune_le hx i).2.trans h.1,(load_prune_le hx sub i).trans h.2⟩

private theorem large_entropy (hK : 0 < K) (hμ : 0 < μ) (hΛ : 0 ≤ Λ)
    (hlog : 1 + Λ/8 ≤ log (K*μ)) {v : ℝ} (hv : μ < v) :
    Λ/8*v ≤ entropy K v := by
  have hp := hμ.trans hv
  have h := hlog.trans (log_le_log (mul_pos hK hμ) (mul_le_mul_of_nonneg_left hv.le hK.le))
  have ht : ¬v ≤ 1/K := by
    intro h'
    have h'' : K*v ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hK).mp h'
    linarith only [log_nonpos (mul_pos hK hp).le h'',h,hΛ]
  rw [entropy,ite_eq_right ht]
  linarith only [mul_le_mul_of_nonneg_left h hp.le,one_div_pos.mpr hK]

private theorem prune_cell (hx : ∀ i, 0 ≤ x i) (sub : ∀ i, N' i ⊆ N i)
    (hK : 0 < K) (hμ : 0 < μ) (hΛ : 0 ≤ Λ) (hlog : 1+Λ/8 ≤ log (K*μ)) (i : I) :
    let y := prune N μ Λ x
    entropy K (y i) + y i * load N' y i + (Λ/8)*(x i - y i) ≤
      entropy K (x i) + x i * load N x i := by
  intro y
  by_cases h : x i ≤ μ ∧ load N x i ≤ Λ
  · have he : y i = x i := ite_eq_left h
    rw [he,sub_self,mul_zero,add_zero]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (load_prune_le hx sub i) (hx i)) _
  have he : y i = 0 := ite_eq_right h
  have h₀ : entropy K 0 = 0 := ite_eq_left (one_div_pos.mpr hK).le
  rw [he,h₀,zero_mul,zero_add,zero_add,sub_zero]
  by_cases h' : x i ≤ μ
  · have hi : Λ < load N x i := lt_of_not_ge (fun a => h ⟨h',a⟩)
    have hl : Λ/8 ≤ load N x i := by linarith only [hi,hΛ]
    linarith only [mul_le_mul_of_nonneg_left hl (hx i),entropy_nonneg hK (hx i)]
  exact (large_entropy hK hμ hΛ hlog (lt_of_not_ge h')).trans
    (le_add_of_nonneg_right (mul_nonneg (hx i) (sum_nonneg fun a _ => hx a)))

/-- The old resource R can include cells assigned zero after a deletion.
The new conflict graph may drop any of the old edges. -/
theorem prune_resource (hx : ∀ i, 0 ≤ x i) (sub : ∀ i, N' i ⊆ N i)
    (hK : 0 < K) (hμ : 0 < μ) (hΛ : 0 ≤ Λ)
    (hlog : 1+Λ/8 ≤ log (K*μ)) (hp : 0 ≤ p) (R : Finset I) :
    let y := prune N μ Λ x
    mass p R y ≤ mass p R x ∧
      score K p N' R y + (Λ/8)*(mass p R x - mass p R y) ≤ score K p N R x := by
  intro y
  refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (prune_le hx i).2) hp,?_⟩
  have h := sum_le_sum (s:=R) fun i _ => prune_cell hx sub hK hμ hΛ hlog i
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib] at h
  unfold score mass y
  linarith only [mul_le_mul_of_nonneg_left h hp]

variable {B V A Ω : Type} [Fintype B] [Fintype V] [Fintype A] [Fintype Ω]
    [DecidableEq B] [DecidableEq V] {k : ℕ} {G : SimpleGraph V} {D : B → Board k V}
    {q old y : Cell B k V → ℝ} {d : Adjustment (Cell B k V) A}
    {R : Finset (Cell B k V)} {T before after : Cell B k V → Finset (Cell B k V)}
    {w : Ω → ℝ} {M : Cell B k V → Ω → ℝ} {θ τ e f H : ℝ}

/-- Apply the resource recurrence to estimates *before* pruning.
Here y is the weight after restoring all rejected proposals, with
zeros on deleted resources. -/
theorem step_after_pruning (b : ProposalBounds G D old q θ τ)
    (u : StepCaps G D d old Λ μ H) (hu : Other D q θ R T)
    (m : Moments d τ e f w M) (hf : 0 ≤ f) (hp : 0 ≤ p)
    (hτ : τ = 2*θ*p) (hΛ : 1+Λ/8 ≤ Λ) {g W F Y e₁ e₂ E : ℝ} (hK : 0 < K)
    (budget : ∀ i ∈ R, d.Budget (boardNeighbors G D) old Λ g i)
    (hW : W = p*∑ i ∈ R, old i)
    (hY : Y = p*∑ i ∈ R, old i * load (boardNeighbors G D) old i)
    (hF : F = Y + p*∑ i ∈ R, entropy K (old i))
    (hy : ∀ i, 0 ≤ y i) (sub : ∀ i, after i ⊆ before i)
    (hμ : 0 < μ) (hlog : 1+Λ/8 ≤ log (K*μ))
    (restore : mass (p*(1-θ)) R y ≤
      jointMean w (law q) (massTest (boardNeighbors G D) T q old M θ p R) + e₁)
    (realize : score K (p*(1-θ)) before R y +
        (Λ/8)*(jointMean w (law q) (massTest (boardNeighbors G D) T q old M θ p R)
        - mass (p*(1-θ)) R y) ≤ jointMean w (law q) (pairTest G D T q old M θ p R) +
      jointMean w (law q) (entropyTest (boardNeighbors G D) T q old M K θ p R) + e₂)
    (mass_error : 2*θ^2*W + e₁ ≤ E)
    (score_error : Y*pairLimit θ τ Λ μ H f +
      (W*feeLimit θ τ Λ H e + 2*θ^2*(F-Y)) + (Λ/8)*(2*θ^2*W) + e₂ ≤ E) :
    let y' := prune before μ Λ y
    let W' := mass (p*(1-θ)) R y'
    W' ≤ W + E ∧
    score K (p*(1-θ)) after R y' + (Λ/8)*(W-W') ≤
      F + 2*(g+1)*θ*p*Y + 2*θ*W + E := by
  intro y' W'
  have hp' := mul_nonneg hp (show 0 ≤ 1-θ by linarith only [b.small])
  obtain ⟨hm,hs⟩ := prune_resource hy sub hK hμ (by linarith only [hΛ]) hlog hp' R
  refine step_from_tests b u hu m hf hp hτ hΛ hK budget hW hY hF
    (hm.trans restore) ?_ mass_error score_error
  unfold W' y'
  linarith only [hs,realize]

end
end CliqueFreePacking.Drift
