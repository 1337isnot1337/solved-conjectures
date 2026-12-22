import Conjectures.ABSSHazard
import Conjectures.ABSSStrike

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

/-- The estimates needed locally in a round. Retained positive weights
are always at least one. H bounds the sum of hazards before thinning. -/
structure Round (S : State G) where
  B : ℝ
  d : ℝ
  Q : ℝ
  K : ℝ
  H : ℝ
  m : ℝ
  r : ℝ
  θ : ℝ
  P : V → V → ℝ
  sh : Shape G B d Q
  M : Matrix S m P
  entry : ∀ a, S.allowed a → (S.w a = 0 ∨ 1 ≤ S.w a) ∧ S.w a ≤ K
  pm : 0 < m
  ht : 0 < θ
  kh : 1 ≤ Real.log K
  k1 : 1 < K
  h1 : 1 ≤ H
  r0 : 0 ≤ r
  cap : 16*K ≤ m*r
  tiny : θ*H ≤ 1/100
  upper : d*Q*r ≤ H
  narrow : (1+d+Q)*r ≤ θ

namespace Round

variable {S : State G} (A : Round S)

def hz (a : Cell V) := risk A.P (G.edge a)

theorem ph : 0 < A.H := lt_of_lt_of_le zero_lt_one A.h1
theorem pk : 0 < A.K := lt_trans zero_lt_one A.k1
theorem th : A.θ ≤ A.θ*A.H := le_mul_of_one_le_right A.ht.le A.h1
theorem small : A.θ ≤ 1 := by linarith [A.th,A.tiny]

theorem prop_pos : ∀ z o, 0 ≤ prop A.P A.θ z o :=
  A.M.prop_nonneg A.ht.le A.small

theorem max_p : ∀ x i, A.P x i ≤ A.r :=
  A.M.cap_all A.pm A.r0 (fun a v => (A.entry a v).2) A.cap

theorem hz0 (a : Cell V) : 0 ≤ A.hz a := A.M.risk_nonneg _

theorem hz_le {a : Cell V} (va : S.allowed a) : A.hz a ≤ A.H :=
  (A.M.risk_edge A.sh A.max_p A.r0 va).trans A.upper

theorem weight {a : Cell V} (va : S.allowed a) : 0 ≤ S.w a ∧ S.w a ≤ A.K := by
  obtain ⟨h,hi⟩ := A.entry a va
  exact ⟨h.elim (fun eq => eq.ge) (fun e => zero_le_one.trans e),hi⟩

theorem tiny_index {a : Cell V} (va : S.allowed a) (b : Bool) (x : V) :
    risk A.P (fun c => G.edge a c ∧ atIndex b x c) ≤ A.θ := by
  apply (A.M.risk_edge_index A.sh A.max_p A.r0 va b x).trans
  refine le_trans (mul_le_mul_of_nonneg_right ?_ A.r0) A.narrow
  cases b <;> simp only [spanSize,Bool.false_eq_true,ite_true,ite_false] <;>
    linarith [A.sh.q0,A.sh.d0]

end Round

end
end ABSS
