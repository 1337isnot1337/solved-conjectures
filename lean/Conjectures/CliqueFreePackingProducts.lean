import Conjectures.CliqueFreePackingIndicators
import Conjectures.CliqueFreePackingRectangleTail

/-!
# Restoring products of resource indicators

In a pair term the first cell tests one resource, and the second
cell tests two. The remaining factors depend on the original flags
and stay fixed during restoration. Charge their product only once
per rejected proposal, even if it lies on two tested resources.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I] {N U V W : I → Finset I}
    {R : Finset I} {P : I → Prop} {ω : I → Bool}

def required (U V W : I → Finset I) (i j : I) := U i ∪ V j ∪ W j

def pairPayment (R : Finset I) (N U V W : I → Finset I) (w : I → I → ℝ) (a : I) :=
  ∑ i ∈ R, ∑ j ∈ N i, w i j * incident (required U V W i j) a

def pairTotal (R : Finset I) (N U V W : I → Finset I) (x : I → I → ℝ)
    (test : Finset I → ℝ) :=
  ∑ i ∈ R, ∑ j ∈ N i, x i j * test (U i) * test (V j) * test (W j)

variable [Fintype I]

theorem product_gap {rivals : I → Finset I} {x w : I → I → ℝ}
    (proposed : ∀ i, P i → ω i = true)
    (hx : ∀ i ∈ R, ∀ j ∈ N i, 0 ≤ x i j ∧ x i j ≤ w i j)
    (refused : ∀ i ∈ R, ∀ j ∈ N i, ∀ a ∈ required U V W i j,
      ω a = true → ¬P a → rejected rivals ω a) :
    let delta := pairTotal R N U V W x (held P) - pairTotal R N U V W x (fun S => clear S ω)
    0 ≤ delta ∧ delta ≤ rejectedCost rivals (pairPayment R N U V W w) ω := by
  intro delta
  have h (i) (hi : i ∈ R) := weighted_gap proposed (N i) (required U V W i)
    (x i) (w i) (hx i hi) (refused i hi)
  unfold delta pairTotal pairPayment
  rw [← sum_sub_distrib,rejected_sum rivals R (fun i a =>
    ∑ j ∈ N i, w i j * incident (required U V W i j) a)]
  simp only [required,held_union,clear_union,mul_assoc] at h ⊢
  exact ⟨sum_nonneg fun i hi => (h i hi).1,sum_le_sum fun i hi => (h i hi).2⟩

omit [DecidableEq I] in
theorem incident_total {q : I → ℝ} (S : Finset I) :
    ∑ a, q a * incident S a = ∑ a ∈ S, q a := by
  simp only [incident,mul_ite,mul_one,mul_zero,← sum_filter,
    filter_mem_eq_of_subset (subset_univ S)]

omit [Fintype I] in
private theorem union_rate {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) (X Y : Finset I) :
    ∑ i ∈ X ∪ Y, q i ≤ (∑ i ∈ X, q i) + ∑ i ∈ Y, q i := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hq _)

/-- The total probability-weighted charge for restoring pair terms. -/
theorem payment_rate {q : I → ℝ} {θ : ℝ} {w : I → I → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hw : ∀ i ∈ R, ∀ j ∈ N i, 0 ≤ w i j)
    (hU : ∀ i ∈ R, ∑ a ∈ U i, q a = θ)
    (hV : ∀ i ∈ R, ∀ j ∈ N i, ∑ a ∈ V j, q a = θ)
    (hW : ∀ i ∈ R, ∀ j ∈ N i, ∑ a ∈ W j, q a = θ) :
    ∑ a, q a * pairPayment R N U V W w a ≤ 3*θ * ∑ i ∈ R, ∑ j ∈ N i, w i j := by
  simp only [pairPayment,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  have hr : ∑ a ∈ required U V W i j, q a ≤ 3*θ := by
    refine (union_rate hq _ _).trans ?_
    have h := union_rate hq (U i) (V j)
    rw [hU i hi,hV i hi j hj] at h
    rw [hW i hi j hj]
    linarith only [h]
  simp_rw [mul_left_comm _ (w i j)]
  rw [← mul_sum,incident_total,mul_comm (3*θ)]
  exact mul_le_mul_of_nonneg_left hr (hw i hi j hj)

section Board
variable {B K Ω : Type} [Fintype B] [Fintype K] {k : ℕ}
    {G : SimpleGraph K} {D : B → Board k K}
    {q x : Cell B k K → ℝ} {M : Cell B k K → Ω → ℝ}
    {R : Finset (Cell B k K)} {T : Cell B k K → Finset (Cell B k K)}
    {θ τ p L : ℝ}

def pairCoefficient (N : I → Finset I) (q x : I → ℝ) (M : I → Ω → ℝ)
    (θ p : ℝ) (z : Ω) (ω : I → Bool) (i j : I) :=
  p*x i*x j * (M i z*M j z) *
    (conflictFactor q (N i) ω * conflictFactor q (N j) ω) / (1-θ)^3

private theorem coefficient_bound {u v m n c d : ℝ}
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) (hθ : θ ≤ 1/2)
    (hm : 0 ≤ m ∧ m ≤ 2*L) (hn : 0 ≤ n ∧ n ≤ 2*L)
    (hc : 0 ≤ c ∧ c ≤ 2) (hd : 0 ≤ d ∧ d ≤ 2) :
    0 ≤ p*u*v*(m*n)*(c*d)/(1-θ)^3 ∧
    p*u*v*(m*n)*(c*d)/(1-θ)^3 ≤ 128*p*L^2*u*v := by
  have h₁ := mul_nonneg (mul_nonneg hp hu) hv
  have h₂ := mul_nonneg hm.1 hn.1
  have h₃ := mul_nonneg hc.1 hd.1
  have h₄ : 1/2 ≤ 1-θ := by linarith
  have h₅ := pow_le_pow_left₀ (by norm_num) h₄ 3
  have ht : 0 < (1-θ)^3 := lt_of_lt_of_le (by norm_num) h₅
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg h₁ h₂) h₃) ht.le,(div_le_iff₀ ht).mpr ?_⟩
  have hs := mul_le_mul hm.2 hn.2 hn.1 (hm.1.trans hm.2)
  have hr := mul_le_mul hc.2 hd.2 hd.1 (by norm_num)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hs h₁) hr h₃
    (mul_nonneg h₁ (h₂.trans hs))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 128*p*L^2*u*v by positivity)]

private theorem home_mem {i : Cell B k K} {t : B} (h : i ∈ support D t) :
    i ∈ support D i.1 := by
  rw [(mem_filter.mp h).2.1]
  exact h

private theorem active_resource {J : Type} {i j : Cell B k K}
    {f : Cell B k K → J} {v : J} (h : i ∈ resource (support D j.1) f v) :
    i ∈ support D i.1 := by
  exact home_mem (mem_filter.mp h).1

variable [DecidableEq B] [DecidableEq K]

omit [DecidableEq B] [DecidableEq K] in
theorem pair_test_eq (G : SimpleGraph K) (D : B → Board k K) (T : Cell B k K → Finset (Cell B k K))
    (q x : Cell B k K → ℝ) (M : Cell B k K → Ω → ℝ) (θ p : ℝ)
    (R : Finset (Cell B k K)) (z : Ω) (ω : Cell B k K → Bool) :
    let N := boardNeighbors G D
    pairTest G D T q x M θ p R z ω = pairTotal R N T (rowSet D) (colSet D)
      (pairCoefficient N q x M θ p z ω) (fun S => clear S ω) := by
  intro N
  unfold pairTest pairTotal
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold coupled resourceTest cellTest pairCoefficient conflictFactor N
  simp only [div_eq_mul_inv,← inv_pow]
  ring

/-- Restoration can only increase the pair statistic. Its increase
is bounded by a charge determined by the starting weights. -/
theorem restored_pairs (h : ProposalBounds G D x q θ τ) (ht : Other D q θ R T)
    (hm : ∀ i z, 0 ≤ M i z ∧ M i z ≤ 2*L) (hp : 0 ≤ p)
    (z : Ω) (ω : Cell B k K → Bool) :
    let N := boardNeighbors G D
    let post := pairTotal R N T (rowSet D) (colSet D) (pairCoefficient N q x M θ p z ω)
      (held (accepted G D ω))
    let pay := pairPayment R N T (rowSet D) (colSet D)
      (fun i j => 128*p*L^2*x i*x j)
    0 ≤ post - pairTest G D T q x M θ p R z ω ∧
    post - pairTest G D T q x M θ p R z ω ≤ rejectedCost (rivals G D) pay ω := by
  intro N post pay
  have factor (i) (hi : i ∈ support D i.1) :
      0 ≤ conflictFactor q (N i) ω ∧ conflictFactor q (N i) ω ≤ 2 := by
    refine factor_range h.q_nonneg h.q_lt ?_ ω
    refine le_trans ?_ (h.light i hi)
    rw [load,mul_sum]
    exact sum_le_sum fun a _ => h.dom a
  rw [pair_test_eq]
  refine product_gap (P:=accepted G D ω) (fun _ hi => hi.2.1) ?_ ?_
  · intro i hi j hj
    obtain ⟨hit,hs,_⟩ := ht i hi
    have hi' := hs hit
    have hj' := neighbor_mem hj
    exact coefficient_bound hp (h.positive i hi').le (h.positive j hj').le
      (by linarith only [h.small]) (hm i z) (hm j z) (factor i hi') (factor j hj')
  intro i hi j _ a ha hω hn
  apply rejected_of_not_accepted _ hω hn
  rcases mem_union.mp ha with h₁|h₂
  · rcases mem_union.mp h₁ with h₃|h₄
    · have hs := (ht i hi).2.1 h₃
      exact home_mem hs
    exact active_resource (j:=j) h₄
  exact active_resource (j:=j) h₂

end Board

end
end CliqueFreePacking.Drift
