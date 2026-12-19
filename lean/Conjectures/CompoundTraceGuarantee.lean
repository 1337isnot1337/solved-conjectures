import Conjectures.CompoundTraceDecision
import Conjectures.CompoundTraceUnion

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {k m : Degree I} {b : ℕ}

variable {t : ℕ}

variable {Q : I → I → ℚ}
open Function.Embedding

variable {e : Equiv.Perm I} {ε δ : ℝ} {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

theorem accurate_answer (h : Binary (lift Q) b) (hm : Optimal Q e) (k : Degree I)
    (ht : 0 < t) (he : 0 < ε) (h1 : ε ≤ 1) (hs : 16 * (Fintype.card I:ℝ) ≤ t * ε)
    (z : Tests I b t → ℚ) (hz : ∀ i, Succeeds (query Q b t i) (z i)) :
    Close ε (rho (lift Q) k) (answer Q b t k e z) := by
  by_cases hk : k.val = 0
  · have h0 : k = 0 := Fin.ext hk
    rw [answer,ite_eq_left hk,h0,(zeroth _).2,Rat.cast_one]
    exact ⟨by linarith,by linarith⟩
  by_cases hq : rho (lift Q) k = 0
  · rw [deterministic hm h.nn hq,hq]
    simp [Close]
  rw [answer,ite_eq_right hk,ite_eq_right (mt (hm.test h.nn k).mpr hq)]
  exact numerical h (lt_of_le_of_ne (rho_nn _ _) (Ne.symm hq)) (Nat.pos_of_ne_zero hk)
    ht he h1 hs z (estimates ht z hz)

/-- Finite randomized reduction, conditional on the per-call accuracy
guarantees for the ordinary nonnegative rational permanent. The joint law
may correlate errors across calls. -/
theorem guarantee (h : Binary (lift Q) b) (hm : Optimal Q e) (k : Degree I)
    (ht : 0 < t) (he : 0 < ε) (h1 : ε ≤ 1) (hs : 16 * (Fintype.card I:ℝ) ≤ t * ε)
    (hp : Law p) (z : Ω → Tests I b t → ℚ)
    (hz : ∀ i : Tests I b t, 1 - δ / Fintype.card (Tests I b t) ≤
      chance p (fun ω => Succeeds (query Q b t i) (z ω i))) :
    1-δ ≤ chance p (fun ω =>
      Close ε (rho (lift Q) k) (answer Q b t k e (z ω))) := by
  exact combine hp (fun i ω => Succeeds (query Q b t i) (z ω i)) _
    (fun ω => accurate_answer h hm k ht he h1 hs (z ω)) hz

end
end CompoundTrace
