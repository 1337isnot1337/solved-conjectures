import Conjectures.CompoundTraceJSVIntegerWeights
import Conjectures.CompoundTraceJSVObservable
import Conjectures.CompoundTraceJSVPadding

/-!
# Executable temperature updates on independent blocks of fair bits

Each stage starts fresh walks at the identity, measures all observables
on the same sample, then updates the estimate and the hole parameters.
-/

namespace CompoundTrace.RandomTape.JSV
open Finset

def precision (n T : ℕ) := (2*accuracy n T).size
def confidence (T : ℕ) := 4*T + 1
def draws (n T : ℕ) := 4*accuracy n T^2*confidence T*(n*n+2)

def walkBits (n h : ℕ) :=
  Chain.bits (labelBits n) (relaxation n) (startBits n h) (precision n (rounds n h))

def batchBits (n h : ℕ) := draws n (rounds n h) * walkBits n h
def tapeBits (n h : ℕ) := rounds n h * batchBits n h

variable {n : ℕ}

def oneWalk (M : Input n) (x : Estimate n) (h : ℕ) (u : Bits (walkBits n h)) :=
  Chain.sample flip (weight M x) (Equiv.refl (Label n)) (relaxation n) (startBits n h)
    (precision n (rounds n h)) (origin n) u

def batch (M : Input n) (x : Estimate n) (h : ℕ) (u : Bits (batchBits n h))
    (j : Fin (draws n (rounds n h))) :=
  oneWalk M x h (Chain.splitBits _ _ u j)

def stage (M : Input n) (h t : ℕ) (x : Estimate n) (u : Bits (batchBits n h)) :=
  x.advance (atTime M h t) (atTime M h (t+1)) (batch (atTime M h t) x h u)

def simulate (M : Input n) (h : ℕ) (u : Bits (tapeBits n h)) :=
  Adaptive.run (stage M h) (first n) (rounds n h)
    (Chain.splitBits (rounds n h) (batchBits n h) u)

def walkSteps (n h : ℕ) :=
  2*relaxation n*(2*(n*n+1))*(startBits n h+2*(2*accuracy n (rounds n h)+1))

def bitLimit (n h : ℕ) :=
  walkSteps n h * (n*n+(2*accuracy n (rounds n h)+1+walkSteps n h))

theorem precision_le (n T : ℕ) : precision n T ≤ 2*accuracy n T :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem steps_le (n h : ℕ) :
    Chain.steps (2^labelBits n) (relaxation n) (startBits n h) (precision n (rounds n h)) ≤
      walkSteps n h := by
  unfold Chain.steps Chain.block walkSteps
  gcongr
  · exact label_bound n
  exact precision_le _ _

theorem walkBits_le (n h : ℕ) : walkBits n h ≤ bitLimit n h := by
  refine (Chain.bits_bound (labelBits n) (relaxation n) (startBits n h)
    (precision n (rounds n h))).trans ?_
  change Chain.steps _ _ _ _ * (_ + (_ + _ + Chain.steps _ _ _ _)) ≤ _
  unfold bitLimit
  gcongr
  · exact steps_le n h
  · exact Nat.size_le.mpr Nat.lt_two_pow_self
  · exact precision_le _ _
  exact steps_le n h

theorem batch_accurate {M : Input n} {t h : ℕ} (ht : t < rounds n h) {x : Estimate n}
    (b : Balanced (atTime M h t) x.holes) :
    1 - 1/(confidence (rounds n h):ℝ) ≤ chance fair (fun u =>
      ∀ i, |(empirical (atTime M h t) (atTime M h (t+1))
        (batch (atTime M h t) x h u) i:ℝ) -
          truth (atTime M h t) (atTime M h (t+1)) x.holes i| ≤
            1/(accuracy n (rounds n h):ℝ)) := by
  let T := rounds n h
  have hn : 0 < draws n T := by unfold draws confidence accuracy; positivity
  have hc : Fintype.card (Test n) = n*n+2 := by simp [Test]
  have h' := b.poincare.flat_trials (Nat.succ_pos _) (weight _ x)
    b.weight_pos b.weight_law (Equiv.refl (Label n))
    (b.origin_lower (atTime_le M h t)) (precision n T)
    (fun i s => (observe (atTime M h t) (atTime M h (t+1)) i s : ℝ))
    (observed_bounds M ht) (accuracy n T) (confidence T) (draws n T)
    (by unfold accuracy; positivity) (Nat.succ_pos _) hn
    (by rw [hc]; exact le_rfl) (Nat.lt_size_self _).le
  have eq (i : Test n) : b.chain.average
      (fun s => (observe (atTime M h t) (atTime M h (t+1)) i s : ℝ)) =
      truth (atTime M h t) (atTime M h (t+1)) x.holes i := observed_mean b _ _
  simp only [eq,Chain.mean,Fintype.card_fin] at h'
  simp only [empirical,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast]
  exact h'

end CompoundTrace.RandomTape.JSV
