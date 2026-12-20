import Conjectures.CompoundTraceJSVAdaptive

/-! Padding a fixed number of fair bits does not change the probability
of any event determined by the original tape. -/

namespace CompoundTrace.RandomTape.JSV.Adaptive
open Chain
open scoped Classical

variable {m n : ℕ}

def takeBits (h : m ≤ n) (u : Bits n) : Bits m := fun i => u (Fin.castLE h i)

theorem pad (h : m ≤ n) (A : Bits m → Prop) :
    chance fair (fun u => A (takeBits h u)) = chance fair A := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  let E : Bits (m+k) ≃ Bits m × Bits k :=
    (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  refine (chance_equiv E (fun v => A v.1)).trans ?_
  rw [chance_prod (fun i _ => A i)]
  have e (i : Bits m) : chance fair (fun _ : Bits k => A i) = if A i then 1 else 0 := by
    rw [← mean_indicator,mean_const]
  simp_rw [e]
  exact mean_indicator A

theorem padded_success {X : Type} (step : ℕ → X → Bits m → X) (init : X)
    (valid : ℕ → X → Prop) (T L : ℕ) (hl : 0 < L) (ht : 4*T ≤ L) (budget : T*m ≤ n)
    (start : valid 0 init)
    (next : ∀ t < T, ∀ x, valid t x →
      1-1/(L:ℝ) ≤ chance fair (fun u => valid (t+1) (step t x u))) :
    3/4 ≤ chance fair (fun u => valid T (run step init T (splitBits T m (takeBits budget u)))) :=
  (flat_success step init valid T L hl ht start next).trans_eq (pad budget _).symm

end CompoundTrace.RandomTape.JSV.Adaptive
