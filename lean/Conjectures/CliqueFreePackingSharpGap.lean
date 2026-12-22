import Conjectures.CliqueFreePackingSharpProposals

/-! Changes of the five score summands. If the first endpoint is
unaffected only the neighbor load and the remaining counter sum can
change. A Lipschitz estimate then handles the squared excess. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
noncomputable section

inductive Stat
  | W | Y | J | B | Q
  deriving DecidableEq

def get : Stat → Stats → ℝ
  | .W => Stats.W
  | .Y => Stats.Y
  | .J => Stats.J
  | .B => Stats.B
  | .Q => Stats.Q

def allStats : Finset Stat := {.W,.Y,.J,.B,.Q}

theorem stat_mem (j : Stat) : j ∈ allStats := by cases j <;> decide

theorem stat_card : allStats.card = 5 := by decide

namespace Gap

variable {U u v r : ℝ}

theorem change {s : ℝ} (a : 0 ≤ u ∧ u ≤ s) (b : 0 ≤ v ∧ v ≤ s) :
    |u-v| ≤ s := abs_le.mpr ⟨by linarith,by linarith⟩

theorem power (hU : 10 ≤ U) {i j : ℕ} (h : i ≤ j) : U^i ≤ U^j :=
  pow_le_pow_right₀ (by linarith) h

theorem penalty_small (hr : 0 ≤ r) (hu : 0 ≤ u ∧ u ≤ U^3) :
    0 ≤ penalty r u ∧ penalty r u ≤ U^6 := by
  refine ⟨sq_nonneg _,?_⟩
  have he : max (u-r) 0 ≤ U^3 :=
    max_le ((sub_le_self _ hr).trans hu.2) (hu.1.trans hu.2)
  exact (pow_le_pow_left₀ (le_max_right _ _) he 2).trans_eq (by ring)

theorem penalty_gap (hr : 0 ≤ r) (hu : 0 ≤ u ∧ u ≤ U^3) (hv : 0 ≤ v ∧ v ≤ U^3) :
    |penalty r u - penalty r v| ≤ 2*U^3 * |u-v| := by
  let a := max (u-r) 0
  let b := max (v-r) 0
  have bound : |a+b| ≤ 2*U^3 := by
    have ea : a ≤ U^3 := max_le ((sub_le_self _ hr).trans hu.2) (hu.1.trans hu.2)
    have eb : b ≤ U^3 := max_le ((sub_le_self _ hr).trans hv.2) (hv.1.trans hv.2)
    rw [abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
    linarith
  have dif : |a-b| ≤ |u-v| := by
    unfold a b
    rcases le_total (u-r) 0 with x|x <;> rcases le_total (v-r) 0 with y|y <;>
      simp only [max_eq_left,max_eq_right,x,y] <;>
      apply abs_le.mpr <;> constructor <;> linarith [le_abs_self (u-v),neg_le_abs (u-v)]
  rw [penalty,penalty,sq_sub_sq,abs_mul]
  exact mul_le_mul bound dif (abs_nonneg _) ((abs_nonneg _).trans bound)

structure Values where
  coeff : ℝ
  used : ℝ
  load : ℝ
  rest : ℝ

def Values.term (x : Values) (r : ℝ) : Stat → ℝ
  | .W => 1
  | .Y => x.load
  | .J => x.used
  | .B => x.rest
  | .Q => penalty r x.load

structure Range (x : Values) (U : ℝ) : Prop where
  coeff : 0 ≤ x.coeff ∧ x.coeff ≤ U^2
  used : 0 ≤ x.used ∧ x.used ≤ U
  load : 0 ≤ x.load ∧ x.load ≤ U^3
  rest : 0 ≤ x.rest ∧ x.rest ≤ U^4

variable {x y : Values}

theorem Range.size (a : Range x U) (hU : 10 ≤ U) (hr : 0 ≤ r) (j : Stat) :
    0 ≤ x.term r j ∧ x.term r j ≤ U^6 := by
  cases j with
  | W => exact ⟨zero_le_one,one_le_pow₀ (by linarith)⟩
  | Y => exact ⟨a.load.1,a.load.2.trans (power hU (by decide))⟩
  | J => exact ⟨a.used.1,a.used.2.trans (le_self_pow₀ (by linarith) (by decide))⟩
  | B => exact ⟨a.rest.1,a.rest.2.trans (power hU (by decide))⟩
  | Q => exact penalty_small hr a.load

theorem Range.product (a : Range x U) (hU : 10 ≤ U) (hr : 0 ≤ r) (j : Stat) :
    0 ≤ x.coeff*x.term r j ∧ x.coeff*x.term r j ≤ U^10 := by
  obtain ⟨p,q⟩ := a.size hU hr j
  refine ⟨mul_nonneg a.coeff.1 p,(mul_le_mul a.coeff.2 q p (sq_nonneg _)).trans ?_⟩
  rw [← pow_add]
  exact power hU (by decide)

theorem Range.control (a : Range x U) (b : Range y U) (hU : 10 ≤ U) (hr : 0 ≤ r)
    (j : Stat) {d : ℝ} (hd : 0 ≤ d) (used : x.used = y.used)
    (load : |x.load - y.load| ≤ U^2*d) (rest : |x.rest-y.rest| ≤ U^3*d) :
    |x.term r j - y.term r j| ≤ U^8*d := by
  have hp : 0 ≤ U := by linarith
  cases j with
  | W => simpa [Values.term] using (show 0 ≤ U^8*d by positivity)
  | Y => exact load.trans (mul_le_mul_of_nonneg_right (power hU (by decide)) hd)
  | J => simpa [Values.term,used] using (show 0 ≤ U^8*d by positivity)
  | B => exact rest.trans (mul_le_mul_of_nonneg_right (power hU (by decide)) hd)
  | Q =>
    refine (penalty_gap hr a.load b.load).trans
      ((mul_le_mul_of_nonneg_left load (by positivity)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hd
    calc
      _ = 2 * U^5 := by ring
      _ ≤ U * U^5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U^6 := by ring
      _ ≤ _ := power hU (by decide)

theorem Range.gap {A : Type} (a : Range x U) (b : Range y U) (hU : 10 ≤ U)
    (hr : 0 ≤ r) (j : Stat) {d : ℝ} (hd : 0 ≤ d)
    (load : |x.load-y.load| ≤ U^2*d) (rest : |x.rest-y.rest| ≤ U^3*d)
    (T : Finset A) (z : A) (same : z ∉ T → x.coeff = y.coeff ∧ x.used = y.used) :
    |x.coeff*x.term r j - y.coeff*y.term r j| ≤ U^10*(incident T z+d) := by
  classical
  by_cases e : z ∈ T
  · have h := change (a.product hU hr j) (b.product hU hr j)
    have eq : incident T z = 1 := by simp [incident,e]
    rw [eq,mul_add,mul_one]
    exact h.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨eq,used⟩ := same e
  rw [← eq,← mul_sub,abs_mul,abs_of_nonneg a.coeff.1]
  refine (mul_le_mul a.coeff.2 (a.control b hU hr j hd used load rest)
    (abs_nonneg _) (sq_nonneg _)).trans ?_
  simp [incident,e,← mul_assoc,← pow_add]

end Gap
end
end CliqueFreePacking.Sharp
