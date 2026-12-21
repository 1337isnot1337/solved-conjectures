import Conjectures.CompoundTraceBinaryResult
import Conjectures.CompoundTraceBinarySamples

/-! Explicit size and work polynomials for binary postprocessing.
The working width uses only the dimensions of the scheduled computation.
The larger polynomial L is used in the proof of its bound. -/

namespace CompoundTrace.RandomTape.Binary
open Finset Batch

def working (b t s k h m : ℕ) :=
  t+1+scalarSize t s + 2*b + 2*scoreSize b t s k + (h+1+m) + 1+t*(h+1+m)

def maxWidth (L : ℕ) := working (2*L) L L L L L

def pointCost (w r L : ℕ) :=
  medianCost w r + (2*r+1)*(8*L+L*(3*step L+2) + (4*(w+1)+multCost w) + 2)

def bound (L : ℕ) :=
  postCost (maxWidth L) L L L L L (pointCost (maxWidth L) L L)

structure Limits (b t s k h m r L : ℕ) : Prop where
  reply : b ≤ 2*L
  time : t ≤ L
  grid : s ≤ L
  degree : k ≤ L
  height : h ≤ L
  depth : m ≤ L
  trials : r ≤ L

variable {b t s k h m r L : ℕ}

theorem Limits.width (a : Limits b t s k h m r L) :
    working b t s k h m ≤ maxWidth L := by
  obtain ⟨hb,ht,hs,hk,hh,hm,_⟩ := a
  unfold maxWidth working scoreSize scalarSize
  gcongr

theorem Limits.cost (a : Limits b t s k h m r L) :
    let w := working b t s k h m
    postCost w t s k h m (pointCost w r L) ≤ bound L := by
  have hw := a.width
  obtain ⟨_,ht,hs,hk,hh,hm,hr⟩ := a
  dsimp only
  unfold bound postCost finishCost gridCost scoreCost scalarCost pointCost medianCost
    testCost roundCost crossCost multCost unitCost
  gcongr

variable {I : Type} [Fintype I] [LinearOrder I] {A d : ℕ}
  (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I)

theorem limits (a : Tables A d Q ε δ L)
    (hd : 2*(height (Fintype.card I) (digits Q)+1)+duration (Fintype.card I) ε ≤ L) :
    let t := duration (Fintype.card I) ε
    let h := height (Fintype.card I) (digits Q)+1
    let r := 3 * rounds (Fintype.card (Schedule Q ε)) δ
    Limits (trialBits Q ε A d) t (steps (Fintype.card I) (digits Q) t)
      k.val h (2*h+t) r L := by
  have hp := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans a.traffic
  have hc := a.calls
  simp only [Calls,Fintype.card_prod] at hc
  have hs := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hc
  have hr := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans hc
  change Fintype.card (Fin (2*(3*rounds (Fintype.card (Schedule Q ε)) δ)+1)) ≤ L at hr
  rw [Fintype.card_fin] at hr
  simp only [Schedule,Tests,Grid,Fintype.card_fin] at hs
  have hn : order Q ε ≤ order Q ε * order Q ε := by
    rcases Nat.eq_zero_or_pos (order Q ε) with e|e
    · rw [e,zero_mul]
    exact Nat.le_mul_of_pos_left _ e
  have hw := Nat.mul_le_mul_right (width Q ε) hn
  have hk : k.val ≤ order Q ε :=
    (Nat.le_of_lt_succ k.isLt).trans (Nat.le_mul_of_pos_left _ (duration_pos _ _))
  unfold packet at hp
  dsimp only [trialBits]
  constructor <;> omega

variable (S : Sampler A d) (e : I ≃ Fin (Fintype.card I)) (ω : Tape A d Q ε δ)

theorem job_charge (j : Calls Q ε δ) :
    (job S e Q ε δ ω j).2 ≤ (run S e Q ε δ k ω).charged := by
  dsimp only [run]
  rw [Batch.cost _ (plan_nodup Q ε δ),plan_full]
  exact single_le_sum (f:=fun x => (job S e Q ε δ ω x).2)
    (fun _ _ => Nat.zero_le _) (mem_univ j)

theorem point_bound {w : ℕ} (hQ : ∀ i j, 0 ≤ Q i j)
    (hw : trialBits Q ε A d + trialBits Q ε A d ≤ w)
    (hr : (run S e Q ε δ k ω).charged ≤ 8*L+L*(3*step L+2)) (i : Schedule Q ε) :
    (atPoint S e Q ε δ ω w i).work ≤
      pointCost w (3*rounds (Fintype.card (Schedule Q ε)) δ) L := by
  apply (point_spec S e Q ε δ ω hQ hw i).2.trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : Trials Q ε δ, (8*L+L*(3*step L+2) + (4*(w+1)+multCost w) + 2) :=
      sum_le_sum fun j _ => Nat.add_le_add_right
        (Nat.add_le_add_right ((job_charge Q ε δ k S e ω (j,i)).trans hr) _) _
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end CompoundTrace.RandomTape.Binary
