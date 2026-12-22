import Conjectures.ABSSRejectLaw

namespace ABSS.Reject
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}
variable {L : Cell V → Cell V → Prop} {U : Finset (Cell V)} {θ H u γ : ℝ}

def target (P : V → V → ℝ) (L : Cell V → Cell V → Prop) (U : Finset (Cell V))
    (y : V → Option V) (a : Cell V) := a ∈ U ∧ probed P (L a) y

def score (P : V → V → ℝ) (L : Cell V → Cell V → Prop) (U : Finset (Cell V))
    (z : V) (o : Option V) : ℝ :=
  ∑ a ∈ U, if hit P (L a) z o then P a.1 a.2 else 0

omit [DecidableEq V] in
theorem target_bound (hp : ∀ z i, 0 ≤ P z i)
    (L : Cell V → Cell V → Prop) (U : Finset (Cell V)) (y : V → Option V) :
    risk P (target P L U y) ≤ ∑ z, score P L U z (y z) := by
  unfold target score
  rw [restricted,sum_comm]
  refine sum_le_sum fun a _ => ?_
  have nn : ∀ z ∈ univ, 0 ≤ (if hit P (L a) z (y z) then P a.1 a.2 else 0) := by
    intro z _
    split
    · exact hp _ _
    · exact le_rfl
  split
  · next h =>
      obtain ⟨z,hz⟩ := h
      simpa only [hz,ite_true] using single_le_sum nn (mem_univ z)
  · exact sum_nonneg nn

omit [Fintype V] [DecidableEq V] in
theorem score_nonneg (hp : ∀ z i, 0 ≤ P z i)
    (L : Cell V → Cell V → Prop) (U : Finset (Cell V)) (z : V) (o : Option V) :
    0 ≤ score P L U z o := by
  refine sum_nonneg fun a _ => ?_
  split
  · exact hp _ _
  · exact le_rfl

omit [DecidableEq V] in
theorem score_bound (hp : ∀ z i, 0 ≤ P z i) (symm : ∀ ⦃a c⦄, L a c → L c a)
    (hL : ∀ a : Cell V, P a.1 a.2 ≠ 0 → risk P (L a) ≤ H)
    (hH : 0 ≤ H) (U : Finset (Cell V)) (z : V) (o : Option V) :
    score P L U z o ≤ H := by
  by_cases any : ∃ j, picked P (z,j) o
  · obtain ⟨j,hj⟩ := any
    refine le_trans ?_ (hL (z,j) hj.2)
    refine risk_bound hp U (E:=fun a => hit P (L a) z o) ?_
    rintro a ⟨k,hk,e⟩
    have he : j = k := Option.some.inj (hj.1.symm.trans hk.1)
    subst k
    exact symm e
  have empty (a : Cell V) : ¬ hit P (L a) z o :=
    fun ⟨j,h,_⟩ => any ⟨j,h⟩
  simp only [score,empty,ite_false,sum_const_zero]
  exact hH

end
end ABSS.Reject
