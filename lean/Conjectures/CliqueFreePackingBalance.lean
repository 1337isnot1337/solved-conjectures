import Conjectures.CliqueFreePackingContinuation

/-!
# Balanced proposals from the current state

Apply the fractional matching theorem on each current board.
Outside its support the dominated entries vanish. The proposal rate
on every row and column is therefore θ, and each proposal probability
is at most twice θ times the survival factor times its normalized
weight.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Iteration
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k n : ℕ}
    {G : SimpleGraph V} {parts : B → Finset V} {D : B → Board k V}
    {x : Cell B k V → ℝ} {θ Λ μ g E : ℝ}

private theorem from_supply {a u : ℝ} (p : Parameters a Λ θ E n)
    (h : Supplied a Λ θ E n (survival θ n*u)) : u ≤ 2 := by
  obtain ⟨W,F,Y,r,e⟩ := h
  have eq := mul_left_cancel₀ (p.survival_pos n).ne' e
  rw [eq]
  linarith only [r.upper le_rfl,p.total_error]

namespace State

variable (s : State G parts D x θ Λ μ g E n)
    (p : Parameters (2*(g+1)) Λ θ E n)
include s

theorem weight_cap (hμ : 0 ≤ μ) (i : Cell B k V) : x i ≤ μ := by
  rcases (s.cells i).1.eq_or_lt with e|e
  · exact e.symm.le.trans hμ
  exact ((s.cells i).2.2 e).1

theorem exposure (i) (hi : i ∈ support D i.1) : load (boardNeighbors G D) x i ≤ Λ :=
  ((s.cells i).2.2 ((s.cells i).2.1.mp hi)).2

include p

theorem row_cap (t : B) (i) (hi : i ∈ (D t).rows) :
    survival θ n*(∑ a ∈ resource (support D t) row i, x a) ≤ 2 := by
  obtain ⟨r⟩ := s.history t
  have h := r.rows i hi
  rw [r.final_eq,raw_row _ _ hi] at h
  exact from_supply p h

theorem col_cap (t : B) (i) (hi : i ∈ (D t).cols) :
    survival θ n*(∑ a ∈ resource (support D t) col i, x a) ≤ 2 := by
  obtain ⟨r⟩ := s.history t
  have h := r.cols i hi
  rw [r.final_eq,raw_col _ _ hi] at h
  exact from_supply p h

private theorem matrix (hk : 0 < k) (t : B) :
    ∃ M : Fin k → V → ℝ,
      (∀ i ∈ (D t).rows, ∀ j ∈ (D t).cols,
        0 ≤ M i j ∧ M i j ≤ 2 * raw D (survival θ n) x t i j / survival θ n) ∧
      (∀ i ∈ (D t).rows, ∑ j ∈ (D t).cols, M i j = 1) ∧
      (∀ j ∈ (D t).cols, ∑ i ∈ (D t).rows, M i j = 1) := by
  obtain ⟨r⟩ := s.history t
  have hw (i : Fin k) (j : V) : 0 ≤ r.w n i j := by
    rw [r.final_eq,raw]
    split
    · exact mul_nonneg (sq_nonneg _) (s.cells _).1
    exact le_rfl
  have h := (board_iteration p (k:=k) (by exact_mod_cast hk) r.m r.w r.first r.last
    (D t).square.symm r.orders (fun i _ j _ => hw i j) r.rows r.cols r.start r.step).1
  rw [r.final_eq] at h
  exact h

theorem balanced (hk : 0 < k) :
    ∃ q : Cell B k V → ℝ, (∀ a, 0 ≤ q a) ∧ (∀ a, q a ≤ 2*θ*survival θ n*x a) ∧
    (∀ t, ∀ i ∈ (D t).rows, ∑ a ∈ resource (support D t) row i, q a = θ) ∧
    (∀ t, ∀ i ∈ (D t).cols, ∑ a ∈ resource (support D t) col i, q a = θ) := by
  choose M bound rows cols using s.matrix p hk
  let q (a : Cell B k V) := if a ∈ support D a.1 then θ*M a.1 (row a) (col a) else 0
  have eq (t) (i) (hi : i ∈ (D t).rows) (j) (hj : j ∈ (D t).cols) :
      raw D 1 q t i j = θ*M t i j := by
    rw [raw,one_pow,one_mul]
    split
    next hr =>
      have ha : (t,i,j) ∈ support D t := active_iff.mpr ⟨hi,hj,hr⟩
      exact ite_eq_left ha
    next hr =>
      obtain ⟨lo,up⟩ := bound t i hi j hj
      rw [raw,ite_eq_right hr,mul_zero,zero_div] at up
      rw [le_antisymm up lo,mul_zero]
  refine ⟨q,?_,?_,?_,?_⟩
  · intro a
    unfold q
    split
    next ha =>
      obtain ⟨_,hi,hj,_⟩ := supported_iff.mp ha
      exact mul_nonneg p.rate (bound a.1 _ hi _ hj).1
    exact le_rfl
  · intro a
    have hp := p.survival_pos n
    have hθ := p.rate
    have hx := (s.cells a).1
    unfold q
    split
    next ha =>
      obtain ⟨_,hi,hj,hr⟩ := supported_iff.mp ha
      have h := (bound a.1 _ hi _ hj).2
      rw [raw,ite_eq_left hr] at h
      refine le_trans (mul_le_mul_of_nonneg_left h hθ) (le_of_eq ?_)
      change θ * (2*(survival θ n^2*x a)/survival θ n) = _
      field_simp
    positivity
  · intro t i hi
    have h := raw_row 1 q hi
    rw [sum_congr rfl (eq t i hi),← mul_sum,rows t i hi,mul_one,one_mul,mass,one_mul] at h
    exact h.symm
  intro t j hj
  have h := raw_col 1 q hj
  rw [sum_congr rfl (fun i hi => eq t i hi j hj),← mul_sum,cols t j hj,mul_one,
    one_mul,mass,one_mul] at h
  exact h.symm

theorem proposals (hk : 0 < k) (matching : CoverMatching G D)
    (hμ : 0 ≤ μ) (small : θ ≤ 1/6) (cap : 2*θ*survival θ n*μ < 1)
    (light : 2*θ*survival θ n*Λ ≤ 1/2) :
    ∃ q, ProposalBounds G D x q θ (2*θ*survival θ n) ∧
      (∀ t, ∀ i ∈ (D t).rows, ∑ j ∈ resource (support D t) row i, q j = θ) := by
  obtain ⟨q,nonneg,dom,rows,cols⟩ := s.balanced p hk
  have hτ := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.rate) (p.survival_pos n).le
  refine ⟨q,⟨matching,fun i hi => (s.cells i).2.1.mp hi,nonneg,?_,dom,
    fun i hi => rows i.1 _ (supported_iff.mp hi).2.1,
    fun i hi => cols i.1 _ (supported_iff.mp hi).2.2.1,p.rate,small,hτ,?_⟩,rows⟩
  · exact fun i => lt_of_le_of_lt ((dom i).trans
      (mul_le_mul_of_nonneg_left (s.weight_cap hμ i) hτ)) cap
  exact fun i hi => (mul_le_mul_of_nonneg_left (s.exposure i hi) hτ).trans light

end State

end
end CliqueFreePacking.Drift
