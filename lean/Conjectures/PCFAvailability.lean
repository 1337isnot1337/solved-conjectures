import Conjectures.PCFSpare

/-! Once the first trial and schedule satisfy the three local tests,
the availability bounds hold for every later tape. -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {R Q : ℕ} {f : V → Option C} {σ : V → Fin R} {N : V → Finset V}
  {A : V → Finset C} {x : V} {a α ε : ℝ}

structure Initial (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (Q : ℕ) (a α ε : ℝ) (x : V) : Prop where
  count : ((proposers f (N x)).card:ℝ) ≤ 2*α*Q
  reserve : Reserve N A f Q a α x
  schedule : Scheduled f σ (N x) Q (ε^2)

variable [Fintype V] [Fintype C] [NeZero R]

theorem Initial.credit (h : Initial N A f σ Q a α ε x)
    (size : (A x).card = Q) (he : 0 < ε) (hea : ε ≤ α)
    (ω : Tape V C) (i : ℕ) (hi : i ≤ R) (ht : ε ≤ 1 - (i:ℝ)/R) :
    let t := 1 - (i:ℝ)/R
    (1-3*α)*t*Q + ((1-t)*(Q - ((N x).card:ℝ)) + slack (A x) f (N x)) ≤
      (spare N A (stage N A f σ ω i) x).card := by
  have hα : 0 < α := he.trans_le hea
  have ht' : 0 < 1 - (i:ℝ)/R := he.trans_le ht
  have h' := spare_schedule (N:=N) size h.schedule ω i hi
  dsimp only at h' ⊢
  have hl : ε^2 ≤ α*(1 - (i:ℝ)/R) := by rw [sq]; gcongr
  linarith only [h',mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) Q),
    mul_le_mul_of_nonneg_left h.count ht'.le]

theorem Initial.lower (h : Initial N A f σ Q a α ε x)
    (size : (A x).card = Q) (deg : (N x).card ≤ Q) (he : 0 < ε) (hea : ε ≤ α)
    (ω : Tape V C) (i : ℕ) (hi : i ≤ R) (ht : ε ≤ 1 - (i:ℝ)/R) :
    (1-3*α)*(1 - (i:ℝ)/R)*Q ≤ (spare N A (stage N A f σ ω i) x).card := by
  have hd : (0:ℝ) ≤ Q - ((N x).card:ℝ) := sub_nonneg.mpr (by exact_mod_cast deg)
  have hp : 0 ≤ (1:ℝ) - (1 - (i:ℝ)/R) := by rw [sub_sub_cancel]; positivity
  exact (le_add_of_nonneg_right (add_nonneg (mul_nonneg hp hd)
    (slack_nonneg _ _ _))).trans (h.credit size he hea ω i hi ht)

theorem Initial.flexible (h : Initial N A f σ Q a α ε x)
    (size : (A x).card = Q) (deg : (N x).card ≤ Q) (he : 0 < ε) (hea : ε ≤ α)
    (ha : α ≤ 1/8) (hb : α ≤ a^2/32) (flex : Flexible N A Q a x)
    (ω : Tape V C) (i : ℕ) (hi : i ≤ R) (ht : ε ≤ 1 - (i:ℝ)/R)
    (hl : 1 - (i:ℝ)/R ≤ 1/2) :
    α^3*Q ≤ (spare N A (stage N A f σ ω i) x).card := by
  have hα := he.trans_le hea
  have hd : (0:ℝ) ≤ Q - ((N x).card:ℝ) := sub_nonneg.mpr (by exact_mod_cast deg)
  have ht' := he.trans_le ht
  have hp : 0 ≤ (1:ℝ) - (1 - (i:ℝ)/R) := by linarith
  have hpos : 0 ≤ (1-3*α)*(1 - (i:ℝ)/R)*Q := by
    have : 0 ≤ 1 - 3*α := by linarith
    positivity
  refine le_trans ?_ (h.credit size he hea ω i hi ht)
  refine le_trans ?_ (le_add_of_nonneg_left hpos)
  rcases h.reserve flex with d|s
  · have hsmall : α^3 ≤ a^2/2 := by
      calc
        _ ≤ α^1 := pow_le_pow_of_le_one hα.le (by linarith) (by decide)
        _ ≤ _ := by rw [pow_one]; linarith
    have d' : α^3*Q ≤ 1/2*((Q:ℝ) - (N x).card) := by
      linarith only [d,mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) Q)]
    exact (d'.trans (mul_le_mul_of_nonneg_right (by linarith) hd)).trans
      (le_add_of_nonneg_right (slack_nonneg _ _ _))
  · exact s.trans (le_add_of_nonneg_left (mul_nonneg hp hd))

end
end PCF
