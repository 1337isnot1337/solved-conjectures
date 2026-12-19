import Conjectures.PerturbedSquaresLower
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

/-! Real cutoffs, the sharp lower limit, and sparse subsequences. -/

namespace PerturbedSquares
open Finset
noncomputable section

open Filter
open scoped Topology symmDiff

def ratio (R : Set ℕ) (x : ℝ) : ℝ := (errors R ⌊x⌋₊).card / Real.sqrt x

lemma size_real {x : ℝ} (hx : 0 < x) :
    Real.sqrt x < (size ⌊x⌋₊ : ℝ) ∧ (size ⌊x⌋₊ : ℝ) ≤ Real.sqrt x + 1 := by
  unfold size
  refine ⟨(Real.sqrt_lt hx.le (by positivity)).mpr ?_,?_⟩
  · refine (Nat.lt_floor_add_one x).trans_le ?_
    exact_mod_cast Nat.succ_le_succ_sqrt' ⌊x⌋₊
  · have he := (show ((⌊x⌋₊.sqrt : ℝ))^2 ≤ (⌊x⌋₊ : ℝ) by
      exact_mod_cast Nat.sqrt_le' ⌊x⌋₊).trans (Nat.floor_le hx.le)
    have hq := Real.sqrt_nonneg x
    have hs := Real.sq_sqrt hx.le
    rw [Nat.cast_succ]
    nlinarith

theorem below_one {A B : Set ℕ} (ha : A.Nontrivial) (hb : B.Nontrivial)
    {c : ℝ} (hc : c < 1) : ∀ᶠ x in atTop, c < ratio (sums A B) x := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
  have h₁ : 1 < (1-c)*(n+1) := (div_lt_iff₀ (by positivity)).mp hn
  filter_upwards [tendsto_nat_floor_atTop.eventually (lower_count ha hb (n+1)),
    eventually_gt_atTop (0 : ℝ)] with x h hx
  have hl : ((n : ℝ)+1)*size ⌊x⌋₊ ≤ ((n : ℝ)+1)*(errors (sums A B) ⌊x⌋₊).card +
      size ⌊x⌋₊ := by exact_mod_cast h
  have hs := (size_real hx).1
  have ht := Real.sqrt_pos.mpr hx
  apply (lt_div_iff₀ ht).mpr
  apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ n+1)
  linarith only [hl,mul_lt_mul_of_pos_right h₁ ht,mul_le_mul_of_nonneg_left hs.le
    (Nat.cast_nonneg (α := ℝ) n)]

/-- The lower limit uses extended reals to include divergence to positive infinity. -/
theorem sharp_lower {A B : Set ℕ} (ha : A.Nontrivial) (hb : B.Nontrivial) :
    (1 : EReal) ≤ liminf (fun x : ℝ => (ratio (sums A B) x : EReal)) atTop := by
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real h
  have hc₁ : c < 1 := by exact_mod_cast hc'
  exact hc.not_ge (le_liminf_of_le (h := (below_one ha hb hc₁).mono
    fun _ hh => EReal.coe_le_coe_iff.mpr hh.le))

theorem sparse_subsequences {A B : Set ℕ} (ha : A.Infinite) (hb : B.Infinite)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hr : ∃ M : ℝ, ∀ᶠ n in atTop,
      ((cut (sums A B) ⌊x n⌋₊).card : ℝ) ≤ M * Real.sqrt (x n)) :
    Tendsto (fun n => ((cut (sums A B ∩ sqs) ⌊x n⌋₊).card : ℝ) / Real.sqrt (x n))
      atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := hr
  obtain ⟨K,hK⟩ := exists_nat_gt M
  refine tendsto_order.mpr ⟨fun c hc => Eventually.of_forall (fun _ =>
    hc.trans_le (by positivity)), fun c hc => ?_⟩
  obtain ⟨T,hT⟩ := exists_nat_gt (2/c)
  have ht : 2 < (T : ℝ)*c := (div_lt_iff₀ hc).mp hT
  filter_upwards [hx.eventually (tendsto_nat_floor_atTop.eventually (sparse_hits ha hb T K)),
    hx.eventually (eventually_gt_atTop (0 : ℝ)),
    hx.eventually (Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (1 : ℝ))),
    hM] with n h hn hs hR
  have hq := Real.sqrt_pos.mpr hn
  have hk : (cut (sums A B) ⌊x n⌋₊).card ≤ K*size ⌊x n⌋₊ := by
    have hu := hR.trans (mul_le_mul hK.le (size_real hn).1.le hq.le (Nat.cast_nonneg K))
    exact_mod_cast hu
  have h' : (T : ℝ)*(cut (sums A B ∩ sqs) ⌊x n⌋₊).card ≤ (size ⌊x n⌋₊ : ℝ) := by
    exact_mod_cast h hk
  apply (div_lt_iff₀ hq).mpr
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) T)
  change 1 ≤ Real.sqrt (x n) at hs
  linarith only [h', (size_real hn).2, hs,mul_lt_mul_of_pos_right ht hq]

end
end PerturbedSquares
