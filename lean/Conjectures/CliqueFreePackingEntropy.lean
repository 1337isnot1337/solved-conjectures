import Conjectures.CliqueFreePackingSampling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy drift for a provisional cell

The charge vanishes until the cell weight exceeds 1/k. We keep the
linear term in the multiplier estimate so that it has nonpositive
expectation when the mean multiplier is at most one.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

def charge (m : ℝ) := m * log m - m + 1

def entropy (k x : ℝ) :=
  if x ≤ 1/k then 0 else x * log (k*x) - x + 1/k

def slope (k x : ℝ) := if x ≤ 1/k then 0 else log (k*x)

variable {k x m c : ℝ}

theorem charge_nonneg (hm : 0 ≤ m) : 0 ≤ charge m := by
  rcases hm.eq_or_lt with h|h
  · simp [charge,← h]
  have t := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h) hm
  rw [mul_sub,mul_one,mul_inv_cancel₀ h.ne'] at t
  unfold charge
  linarith

theorem charge_upper (hm : 0 ≤ m) : charge m ≤ (m-1)^2 := by
  rcases hm.eq_or_lt with h|h
  · simp [charge,← h]
  unfold charge
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) hm]

private theorem full_nonneg (hk : 0 < k) (hx : 0 ≤ x) :
    0 ≤ x * log (k*x) - x + 1/k := by
  have h := charge_nonneg (mul_nonneg hk.le hx)
  apply le_of_mul_le_mul_left _ hk
  rw [mul_zero,mul_add,mul_div_cancel₀ _ hk.ne']
  unfold charge at h
  linarith

theorem entropy_nonneg (hk : 0 < k) (hx : 0 ≤ x) : 0 ≤ entropy k x := by
  unfold entropy
  split
  · exact le_rfl
  exact full_nonneg hk hx

theorem slope_nonneg (hk : 0 < k) (x : ℝ) : 0 ≤ slope k x := by
  unfold slope
  split
  · exact le_rfl
  next h =>
    apply log_nonneg
    rw [mul_comm]
    exact (div_le_iff₀ hk).mp (le_of_not_ge h)

theorem entropy_scale (hk : 0 < k) (hx : 0 ≤ x) (hc : 1 ≤ c) :
    entropy k (c*x) ≤ c * entropy k x + c*x*log c := by
  have hc' := zero_lt_one.trans_le hc
  by_cases hy : c*x ≤ 1/k
  · rw [entropy,ite_eq_left hy]
    exact add_nonneg (mul_nonneg hc'.le (entropy_nonneg hk hx))
      (mul_nonneg (mul_nonneg hc'.le hx) (log_nonneg hc))
  have hy' := lt_of_not_ge hy
  have hx' := pos_of_mul_pos_right ((by positivity : 0 < 1/k).trans hy') hc'.le
  rw [entropy,ite_eq_right hy,entropy,show k*(c*x) = c*(k*x) by ring,
    log_mul hc'.ne' (mul_pos hk hx').ne']
  split
  next h =>
    have hsmall : k*x ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hk).mp h
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc'.le hx)
      (log_nonpos (mul_nonneg hk.le hx) hsmall)]
  next =>
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 1/k by positivity)]

theorem entropy_multiplier (hk : 0 < k) (hx : 0 < x) (hm : 0 ≤ m) :
    entropy k (x*m) ≤ entropy k x + slope k x * x * (m-1) + x * charge m := by
  by_cases small : x ≤ 1/k
  · rw [entropy,entropy,slope,ite_eq_left small,ite_eq_left small]
    split
    · linarith [mul_nonneg hx.le (charge_nonneg hm)]
    next h =>
      have large := lt_of_not_ge h
      have hm' := pos_of_mul_pos_right ((by positivity : 0 < 1/k).trans large) hx.le
      have hsmall : k*x ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hk).mp small
      have hlog := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (mul_pos hk hx))
        (mul_nonneg hx.le hm)
      have hpen := mul_le_mul_of_nonpos_right large.le (sub_nonpos.mpr hsmall)
      rw [mul_sub (1/k),one_div,← mul_assoc,inv_mul_cancel₀ hk.ne'] at hpen
      rw [show k*(x*m) = k*x*m by ring,log_mul (mul_pos hk hx).ne' hm'.ne',charge,one_div]
      linarith
  have eq : entropy k x + slope k x * x * (m-1) + x * charge m =
      x*m * log (k*(x*m)) - x*m + 1/k := by
    rw [entropy,slope,ite_eq_right small,ite_eq_right small,charge]
    rcases hm.eq_or_lt with h|h
    · rw [← h]; ring
    rw [show k*(x*m) = k*x*m by ring,log_mul (mul_pos hk hx).ne' h.ne']
    ring
  rw [eq,entropy]
  split
  · exact full_nonneg hk (mul_nonneg hx.le hm)
  exact le_rfl

/-- A finite weighted mean on an arbitrary outcome type. -/
def mean {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) := ∑ ω, w ω * f ω

section Adjustment
variable {Ω : Type*} [Fintype Ω] {w M : Ω → ℝ} {L : ℝ}

theorem mean_entropy (hk : 0 < k) (hx : 0 < x) (hc : 1 ≤ c)
    (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω = 1)
    (hm : ∀ ω, 0 ≤ M ω) (hm' : mean w M ≤ 1)
    (hcst : mean w (fun ω => charge (M ω)) ≤ L) :
    mean w (fun ω => entropy k (c*(x*M ω))) ≤ c*(entropy k x + x*(L+log c)) := by
  let z := slope k x * x
  have hz : 0 ≤ z := mul_nonneg (slope_nonneg hk _) hx.le
  have hc' := zero_lt_one.trans_le hc
  have hlog := log_nonneg hc
  calc
    _ ≤ ∑ ω, (w ω * (c*(entropy k x-z)) + w ω*M ω*(c*z+c*x*log c) +
        w ω * charge (M ω) * (c*x)) := by
      refine sum_le_sum fun ω _ => ?_
      have h := (entropy_scale hk (mul_nonneg hx.le (hm ω)) hc).trans
        (add_le_add (mul_le_mul_of_nonneg_left (entropy_multiplier hk hx (hm ω)) hc'.le) le_rfl)
      exact (mul_le_mul_of_nonneg_left h (hw ω)).trans_eq (by unfold z; ring)
    _ = c*(entropy k x-z) + mean w M*(c*z+c*x*log c) +
        mean w (fun ω => charge (M ω)) * (c*x) := by
      rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,hw',one_mul]
      rfl
    _ ≤ c*(entropy k x-z) + 1*(c*z+c*x*log c) + L*(c*x) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm' (by positivity)))
        (mul_le_mul_of_nonneg_right hcst (by positivity))
    _ = _ := by ring

end Adjustment

section Proposals

variable {I : Type*} {q : I → ℝ} {θ s : ℝ}

def idleMass (q : I → ℝ) (A : Finset I) := ∏ i ∈ A, (1-q i)

/-- The two inclusion-exclusion estimates for a set of proposal flags. -/
theorem idle_bounds (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1) (A : Finset I) :
    let s := ∑ i ∈ A, q i
    1-s ≤ idleMass q A ∧ idleMass q A ≤ 1-s+s^2 ∧
    0 ≤ idleMass q A ∧ idleMass q A ≤ 1 := by
  induction A using Finset.induction_on with
  | empty => simp [idleMass]
  | @insert i A hi ih =>
    obtain ⟨lo,up,hp,ht⟩ := ih
    have hs := sum_nonneg (s:=A) (fun j _ => hq j)
    have h₁ := mul_le_mul_of_nonneg_left lo (hq i)
    have h₂ := mul_le_mul_of_nonneg_left ht (hq i)
    dsimp only
    rw [sum_insert hi,show idleMass q (insert i A) = (1-q i)*idleMass q A by
      unfold idleMass; rw [prod_insert hi]]
    refine ⟨by linarith,?_,mul_nonneg (sub_nonneg.mpr (hq' i)) hp,?_⟩
    · nlinarith [mul_nonneg (hq i) hs]
    · linarith [mul_nonneg (hq i) hp]

private theorem log_error (h' : s ≤ 1/2) :
    -log (1-s) ≤ s + 2*s^2 := by
  have hs : 0 < 1-s := by linarith
  have hdiv : 1/(1-s) ≤ 1+s+2*s^2 := by
    rw [div_le_iff₀ hs]
    nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1-2*s by linarith)]
  rw [one_div] at hdiv
  linarith [one_sub_inv_le_log_of_pos hs]

theorem proposal_scale (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    {U N : Finset I} (hU : ∑ i ∈ U, q i = θ) (hN : ∑ i ∈ N, q i = s)
    (ht : θ ≤ 1/2) (hs : s ≤ 1/2) :
    let c := (idleMass q N * (1-θ)^2)⁻¹
    1 ≤ c ∧ log c ≤ s + 2*θ + 2*s^2 + 4*θ^2 ∧
    (1-θ) * idleMass q U * idleMass q N * c ≤ 1+2*θ^2 := by
  have hθ : 0 ≤ θ := by rw [← hU]; exact sum_nonneg (fun i _ => hq i)
  have h₁ : 0 < 1-θ := by linarith
  have h₂ : 0 < 1-s := by linarith
  obtain ⟨_,u,_⟩ := idle_bounds hq hq' U
  obtain ⟨lo,_,_,hi⟩ := idle_bounds hq hq' N
  rw [hU] at u
  rw [hN] at lo
  have hn := h₂.trans_le lo
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply (one_le_inv₀ (by positivity)).mpr
    exact (mul_le_of_le_one_left (sq_nonneg _) hi).trans (by nlinarith)
  · rw [log_inv,log_mul hn.ne' (by positivity),log_pow,Nat.cast_ofNat]
    linarith [log_le_log h₂ lo,log_error hs,log_error ht]
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have hu : idleMass q U ≤ (1+2*θ^2)*(1-θ) := by
      nlinarith [mul_nonneg (sq_nonneg θ) (show 0 ≤ 1-2*θ by linarith)]
    linarith [mul_le_mul_of_nonneg_right hu (mul_nonneg h₁.le hn.le)]

end Proposals

section Cell

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    {w M : Ω → ℝ} {q : I → ℝ} {θ s L : ℝ}

def quiet (A : Finset I) (ω : I → Bool) := ∀ i ∈ A, ω i = false

theorem quiet_mean (q : I → ℝ) {U N : Finset I} (hd : Disjoint U N) (v : ℝ) :
    mean (law q) (fun ω => if quiet U ω ∧ quiet N ω then v else 0) =
      idleMass q U * idleMass q N * v := by
  have eq : (univ.filter fun ω : I → Bool => quiet U ω ∧ quiet N ω) =
      (univ.filter fun ω : I → Bool => ∀ i ∈ U ∪ N, ω i = false) := by
    ext ω
    constructor
    · exact fun h => mem_filter.mpr ⟨mem_univ _,Finset.forall_mem_union.mpr (mem_filter.mp h).2⟩
    exact fun h => mem_filter.mpr ⟨mem_univ _,Finset.forall_mem_union.mp (mem_filter.mp h).2⟩
  simp only [mean,mul_ite,mul_zero,← sum_filter,← sum_mul]
  rw [eq,empty_exact,prod_union hd]
  rfl

/-- The first endpoint's own resource is omitted. U contains the
proposal flags on its other resource and N the conflict flags. -/
def provisional (k θ x : ℝ) (w M : Ω → ℝ) (q : I → ℝ) (U N : Finset I) :=
  let c := (idleMass q N * (1-θ)^2)⁻¹
  mean w fun z => mean (law q) fun ω =>
    if quiet U ω ∧ quiet N ω then entropy k (c*(x*M z)) else 0

/-- The entropy contribution to (4) of the drift argument, before
multiplication by the old survival factor p. The correction terms are
explicit, including the probability of simultaneous proposals. -/
theorem provisional_entropy (hk : 0 < k) (hx : 0 < x)
    (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω = 1)
    (hm : ∀ ω, 0 ≤ M ω) (hm' : mean w M ≤ 1)
    (hcst : mean w (fun ω => charge (M ω)) ≤ L)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    {U N : Finset I} (hd : Disjoint U N) (hU : ∑ i ∈ U, q i = θ) (hN : ∑ i ∈ N, q i = s)
    (ht : θ ≤ 1/2) (hs : s ≤ 1/2) :
    (1-θ)*provisional k θ x w M q U N ≤
      (1+2*θ^2)*(entropy k x + x*(L + (s + 2*θ + 2*s^2 + 4*θ^2))) := by
  let c := (idleMass q N * (1-θ)^2)⁻¹
  obtain ⟨hc,hlog,mass⟩ := proposal_scale hq hq' hU hN ht hs
  have hA := mean_entropy hk hx hc hw hw' hm hm' hcst
  have hP : 0 ≤ (1-θ) * idleMass q U * idleMass q N :=
    mul_nonneg (mul_nonneg (by linarith) (idle_bounds hq hq' U).2.2.1)
      (idle_bounds hq hq' N).2.2.1
  have hL : 0 ≤ L := le_trans (sum_nonneg fun ω _ =>
    mul_nonneg (hw ω) (charge_nonneg (hm ω))) hcst
  have cost : 0 ≤ entropy k x + x*(L + log c) :=
    add_nonneg (entropy_nonneg hk hx.le) (mul_nonneg hx.le (add_nonneg hL (log_nonneg hc)))
  calc
    _ = (1-θ)*idleMass q U*idleMass q N *
        mean w (fun z => entropy k (c*(x*M z))) := by
      unfold provisional
      simp_rw [quiet_mean q hd]
      simp only [mean,mul_sum]
      exact sum_congr rfl fun _ _ => by unfold c; ring
    _ ≤ (1-θ)*idleMass q U*idleMass q N * (c*(entropy k x + x*(L + log c))) :=
      mul_le_mul_of_nonneg_left hA hP
    _ ≤ (1+2*θ^2)*(entropy k x + x*(L + log c)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right mass cost
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) hx.le)) (by positivity)

end Cell

end
end CliqueFreePacking.Drift
