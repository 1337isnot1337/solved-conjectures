import Conjectures.CompoundTraceJSVTrials

/-! A conditional error bound for adaptive walks. Each transition
may use the entire state computed by the preceding transitions. -/

namespace CompoundTrace.RandomTape.JSV.Adaptive
open Chain Finset
open scoped Classical

variable {X I J : Type}

def run (step : ℕ → X → I → X) (init : X) : ∀ T, (Fin T → I) → X
  | 0, _ => init
  | t+1, u => step t (run step init t (Fin.init u)) (u (Fin.last t))

noncomputable section

theorem chance_prod [Fintype I] [Fintype J] (A : I → J → Prop) :
    chance fair (fun v : I × J => A v.1 v.2) =
      mean (fun i => chance fair (A i)) := by
  rw [← mean_indicator,mean_prod]
  exact congrArg mean (funext fun i => mean_indicator (A i))

theorem condition [Fintype I] [Fintype J] [Nonempty I] (A : I → Prop)
    (B : I → J → Prop) {δ : ℝ} (hd : 0 ≤ δ)
    (bound : ∀ i, A i → 1-δ ≤ chance fair (B i)) :
    chance fair A - δ ≤ chance fair (fun v : I × J => B v.1 v.2) := by
  rw [chance_prod,← mean_indicator,← mean_const (I:=I) δ,← mean_sub]
  apply mean_mono
  intro i
  split
  · next h => exact bound i h
  refine (sub_nonpos.mpr hd).trans ?_
  exact sum_nonneg fun j _ => by split <;> simp [fair]

variable [Fintype I] [Nonempty I]

theorem guarantee (step : ℕ → X → I → X) (init : X) (valid : ℕ → X → Prop)
    (T : ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (start : valid 0 init)
    (next : ∀ t < T, ∀ x, valid t x →
      1-δ ≤ chance fair (fun u => valid (t+1) (step t x u))) :
    1-T*δ ≤ chance fair (fun u => valid T (run step init T u)) := by
  induction T with
  | zero => simp only [chance,run,start,ite_true,fair_law.total,Nat.cast_zero,zero_mul,sub_zero,le_refl]
  | succ t ih =>
    let E : (Fin t → I) × I ≃ (Fin (t+1) → I) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (t+1) => I))
    have prev := ih (fun j hj => next j (by omega))
    have joint := condition (fun w => valid t (run step init t w))
      (fun w u => valid (t+1) (step t (run step init t w) u))
      hd (fun w => next t (by omega) _)
    rw [← chance_equiv E (fun u => valid (t+1) (run step init (t+1) u))]
    have left (i : (Fin t → I) × I) : Fin.init (E i) = i.1 :=
      congrArg Prod.fst (E.symm_apply_apply i)
    have right (i : (Fin t → I) × I) : E i (Fin.last t) = i.2 :=
      congrArg Prod.snd (E.symm_apply_apply i)
    simp only [run,left,right,Nat.cast_succ]
    refine le_trans ?_ joint
    linarith only [prev]

theorem success (step : ℕ → X → I → X) (init : X) (valid : ℕ → X → Prop)
    (T L : ℕ) (hl : 0 < L) (ht : 4*T ≤ L)
    (start : valid 0 init)
    (next : ∀ t < T, ∀ x, valid t x →
      1-1/(L:ℝ) ≤ chance fair (fun u => valid (t+1) (step t x u))) :
    3/4 ≤ chance fair (fun u => valid T (run step init T u)) := by
  refine le_trans ?_ (guarantee step init valid T (by positivity) start next)
  have upper : 4*(T:ℝ) ≤ L := by exact_mod_cast ht
  have pos : 0 < (L:ℝ) := by exact_mod_cast hl
  field_simp
  linarith

theorem flat_success {m : ℕ} (step : ℕ → X → Bits m → X) (init : X) (valid : ℕ → X → Prop)
    (T L : ℕ) (hl : 0 < L) (ht : 4*T ≤ L)
    (start : valid 0 init)
    (next : ∀ t < T, ∀ x, valid t x →
      1-1/(L:ℝ) ≤ chance fair (fun u => valid (t+1) (step t x u))) :
    3/4 ≤ chance fair (fun u => valid T (run step init T (splitBits T m u))) :=
  (success step init valid T L hl ht start next).trans_eq (chance_equiv (splitBits T m) _).symm

end
end CompoundTrace.RandomTape.JSV.Adaptive
