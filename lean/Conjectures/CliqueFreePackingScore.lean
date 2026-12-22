import Conjectures.CliqueFreePackingFlagCaps

/-!
# The change to a resource score on restoration

A first endpoint changes through its other resource. Its conflict
term amplifies the cost of this change by at most its old load.
Changes at second endpoints use their two resource indicators.
The mass penalty only decreases during restoration.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I] {N U V W : I → Finset I}
    {R : Finset I} {x : I → ℝ} {p C Λ : ℝ}

private theorem pay_one (U V W : I → Finset I) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hx : ∀ i, 0 ≤ x i) {i : I} (light : load N x i ≤ Λ) (a : I) :
    ∑ j ∈ N i, C*p*x i*x j*incident (required U V W i j) a ≤
      C*(Λ*(p*(x i*incident (U i) a)) +
        p*(x i*∑ j ∈ N i, x j*incident (V j ∪ W j) a)) := by
  calc
    _ ≤ ∑ j ∈ N i, C*p*x i*x j*(incident (U i) a + incident (V j ∪ W j) a) := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (mul_nonneg (mul_nonneg hC hp) (hx i)) (hx j))
      rw [required,union_assoc]
      exact incident_union _ _ _
    _ = C*(load N x i*(p*(x i*incident (U i) a)) +
        p*(x i*∑ j ∈ N i, x j*incident (V j ∪ W j) a)) := by
      unfold load
      simp only [mul_add,sum_add_distrib,sum_mul,mul_sum]
      exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring)
        (sum_congr rfl fun _ _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_right light (mul_nonneg hp
        (mul_nonneg (hx i) (incident_nonneg _ _)))) _) hC

theorem payment_bound (U V W : I → Finset I) (hp : 0 ≤ p) (hC : 0 ≤ C) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, 0 ≤ x i) (light : ∀ i ∈ R, load N x i ≤ Λ) (a : I) :
    pairPayment R N U V W (fun i j => C*p*x i*x j) a ≤
      C*(Λ+1)*influence R N U (fun j => V j ∪ W j) x p a := by
  have h := sum_le_sum fun i hi => pay_one U V W hp hC hx (light i hi) a
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  let S := fun j => V j ∪ W j
  change pairPayment R N U V W (fun i j => C*p*x i*x j) a ≤
    C*(Λ*firstCost R U x p a + secondCost R N S x p a) at h
  refine h.trans ?_
  change _ ≤ C*(Λ+1)*(firstCost R U x p a + secondCost R N S x p a)
  have h₁ : 0 ≤ firstCost R U x p a := first_nonneg hx hp a
  have h₂ : 0 ≤ secondCost R N S x p a := second_nonneg hx hp a
  linarith only [mul_nonneg hC h₁,mul_nonneg (mul_nonneg hC hΛ) h₂]

variable {B K Ω : Type} [Fintype B] [Fintype K] [DecidableEq B] [DecidableEq K] {k : ℕ}
    {G : SimpleGraph K} {D : B → Board k K}
    {q x : Cell B k K → ℝ} {M : Cell B k K → Ω → ℝ}
    {R : Finset (Cell B k K)} {T : Cell B k K → Finset (Cell B k K)}
    {θ τ L μ A κ : ℝ}

/-- The actual sample in this theorem uses the surviving resource
indicators, before any cell is pruned. -/
theorem score_restore (h : ProposalBounds G D x q θ τ) (ht : Other D q θ R T)
    (hm : ∀ i z, 0 ≤ M i z ∧ M i z ≤ 2*L) (hp : 0 ≤ p)
    (hK : 0 < κ) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A)
    (hlog : log (κ*(16*L*μ)) ≤ A) (hx : ∀ i, 0 ≤ x i) (cap : ∀ i ∈ R, x i ≤ μ)
    (light : ∀ i ∈ R, load (boardNeighbors G D) x i ≤ Λ) (z : Ω) (ω : Cell B k K → Bool) :
    let N := boardNeighbors G D
    let test := held (accepted G D ω)
    let W₀ := massTest N T q x M θ p R z ω
    let Y₀ := pairTest G D T q x M θ p R z ω
    let H₀ := entropyTest N T q x M κ θ p R z ω
    let W' := firstTotal R T (massCoefficient N q x M θ p z ω) test
    let Y' := pairTotal R N T (rowSet D) (colSet D) (pairCoefficient N q x M θ p z ω) test
    let H' := firstTotal R T (feeCoefficient N q x M κ θ p z ω) test
    let cost := rejectedCost (rivals G D) (influence R N T (both D) x p) ω
    W' ≤ W₀ + 8*L*cost ∧
    Y' + H' + Λ/8*(W₀-W') ≤ Y₀ + H₀ + (128*L^2*(Λ+1)+16*L*A)*cost := by
  intro N test W₀ Y₀ H₀ W' Y' H' cost
  have h₁ : rejectedCost (rivals G D) (firstCost R T x p) ω ≤ cost := by
    apply rejected_mono
    exact fun a => le_add_of_nonneg_right (second_nonneg hx hp a)
  have h₂ : rejectedCost (rivals G D) (pairPayment R N T (rowSet D) (colSet D)
      (fun i j => 128*p*L^2*x i*x j)) ω ≤ 128*L^2*(Λ+1)*cost := by
    have test (a) := payment_bound T (rowSet D) (colSet D) hp
      (by positivity : 0 ≤ 128*L^2) hΛ hx light a
    have eq : (fun i j => 128*p*L^2*x i*x j) = (fun i j => 128*L^2*p*x i*x j) := by
      funext i j
      ring
    rw [eq]
    unfold cost
    rw [← rejected_scale]
    exact rejected_mono test _ _
  obtain ⟨lo,hi⟩ := restored_mass h ht hm hp z ω
  have mass : W'-W₀ ≤ 8*L*cost :=
    hi.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have fees : H'-H₀ ≤ 16*L*A*cost :=
    (restored_entropy h ht hm hp hK hA hlog cap z ω).2.trans
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have pairs : Y'-Y₀ ≤ 128*L^2*(Λ+1)*cost := (restored_pairs h ht hm hp z ω).2.trans h₂
  have hl : 0 ≤ W'-W₀ := lo
  constructor
  · linarith only [mass]
  linarith only [fees,pairs,mul_nonneg hΛ hl]

end
end CliqueFreePacking.Drift
