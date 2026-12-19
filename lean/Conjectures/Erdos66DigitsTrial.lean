module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsTrial.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsEstimate

/-! Explicit numerical tests for all targets of a pair of stages.
The parameter E majorizes c log(n+q+2), including the shifted targets
needed when the two carries are compared. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

structure Trial where
  G : ℝ
  M : ℝ
  H : ℝ
  R : ℝ
  D : ℝ
  η : ℝ
  a : ℝ
  u : ℝ
  x : ℝ
  y : ℝ
  t : ℕ

namespace Trial

variable (T : Trial)

def allowance := ColumnTest.allowance T.G T.D T.x T.y (T.t+1) T.t

def omission (P : ℝ) :=
  P + 2 * ((2*(T.t+1)^2 : ℕ) : ℝ) * T.G + exp (-T.R)

def loss (ε P E : ℝ) (z κ : ℕ) :=
  (relError ((1-ε)^z) ((1+ε)^z) T.η + 2*(1+ε)^z/κ) * E +
    4 * T.allowance + T.omission P

def risk (L W : ℝ) :=
  2 * (exp (128*W) * ColumnTest.failure T.G T.M T.R T.D (exp (64*W))
    T.a T.u T.x T.y (T.t+1) T.t) +
    exp (64*L) * (3 * exp (-((T.t+1 : ℕ) : ℝ) * T.R))

structure Valid (ε P E : ℝ) (z κ : ℕ) : Prop where
  tol : ε ≤ 1
  columns : 2 ≤ κ
  variation : 0 ≤ T.η
  round : 2 ≤ T.η*κ
  weight : (((2^16)^z : ℕ) : ℝ) ≤ T.G
  total : (1+ε)^z * ((1+T.η)^2 * (2*E)) ≤ T.M
  heavy : (z * ε * (1+ε)^z) * ((1+T.η)^2 * (2*E)) ≤ T.H
  small : (1+ε)^z * (E/κ) ≤ exp (-T.R)
  degree : 2 * (P * √(E/κ)) ≤ exp (-T.R)
  second : 3 * T.M * exp (-T.R) ≤ exp (-T.D)
  light_param : T.a ∈ Set.Icc (0:ℝ) 1
  heavy_param : 0 ≤ T.u
  light_cost : 0 ≤ T.x
  heavy_cost : 0 ≤ T.y
  tilt : exp T.u * T.H ≤ T.y

variable {T} {ε P E : ℝ} {z κ : ℕ}

theorem Valid.weight_pos (h : T.Valid ε P E z κ) : 0 < T.G :=
  lt_of_lt_of_le (by positivity) h.weight

theorem Valid.allowance_nonneg (h : T.Valid ε P E z κ) : 0 ≤ T.allowance := by
  have hG := h.weight_pos
  have hx := h.light_cost
  have hy := h.heavy_cost
  unfold allowance ColumnTest.allowance
  positivity

theorem Valid.omission_nonneg (h : T.Valid ε P E z κ) (hP : 0 ≤ P) : 0 ≤ T.omission P := by
  have hG := h.weight_pos
  unfold omission
  positivity

theorem Valid.rel_nonneg (h : T.Valid ε P E z κ) (hε : 0 ≤ ε) :
    0 ≤ relError ((1-ε)^z) ((1+ε)^z) T.η + 2*(1+ε)^z/κ := by
  have hu := one_le_pow₀ (show 1 ≤ 1+ε by linarith) (n := z)
  have hv := one_le_pow₀ (show 1 ≤ 1+T.η by linarith [h.variation]) (n := 2)
  have hl := pow_le_one₀ (sub_nonneg.mpr h.tol) (show 1-ε ≤ 1 by linarith) (n := z)
  exact add_nonneg (sub_nonneg.mpr (hl.trans (one_le_mul_of_one_le_of_one_le hu hv)))
    (by positivity)

end Trial

namespace NearData

variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c : ℝ}

theorem Sized.width (h : N.Sized D L P ε W z r κ) :
    (N.width : ℝ) ≤ exp (64*L) := by
  have H := h.length
  apply le_trans _ ((log_le_iff_le_exp (by positivity)).mp H)
  unfold NearData.width
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) N.b,
    Nat.cast_nonneg (α := ℝ) N.j]

theorem Sized.log_bound (h : N.Sized D L P ε W z r κ) {n : ℕ} (hn : n ≤ N.width+q) :
    log ((n:ℝ)+2) ≤ 64*L := by
  refine le_trans (log_le_log (by positivity) ?_) h.length
  have hn' : (n:ℝ) ≤ N.width+q := by exact_mod_cast hn
  unfold NearData.width at hn'
  push_cast at hn'
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem Sized.log_cost (h : N.Sized D L P ε W z r κ) (hc : 0 < c)
    {n : ℕ} (hn : n ≤ N.width+q) : c * log ((n:ℝ)+2) ≤ c * (64*L) :=
  mul_le_mul_of_nonneg_left (h.log_bound hn) hc.le

theorem Sized.column_count (h : N.Sized D L P ε W z r κ) (n : ℕ) (e : Bool) :
    ((#(N.tests e n).indices : ℕ) : ℝ) ≤ exp (64*W) := by
  refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).mp h.columns)
  refine le_trans (Nat.cast_le.mpr (N.map.test_card _ _ _ _ _)) ?_
  rw [Nat.card_Ico]
  have hl : ((N.b-N.a : ℕ):ℝ) ≤ N.b := Nat.cast_le.mpr (Nat.sub_le _ _)
  linarith [Nat.cast_nonneg (α := ℝ) N.j]

theorem Sized.record_count (h : N.Sized D L P ε W z r κ) (e : Bool) :
    ((#(N.targets.image (N.tests e)) : ℕ) : ℝ) ≤ exp (128*W) := by
  have htop : ∀ n ∈ N.targets, n / (N.A.table N.B).q < N.b+N.j := by
    intro n hn
    apply (Nat.div_lt_iff_lt_mul N.A.pos).mpr
    rw [Nat.mul_comm, Nat.mul_add]
    exact mem_range.mp hn
  have hc := N.map.test_image (N.A.table N.B) (Ico N.a N.b) (Ico N.i N.j) e N.targets htop
  have hr : (r:ℝ) ≤ exp (64*W) := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr, (exp_pos _).le]
    · exact (log_le_iff_le_exp (Nat.cast_pos.mpr hr)).mp h.records
  have hk := (log_le_iff_le_exp (by positivity)).mp h.columns
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_mul, Nat.cast_add, show 128*W = 64*W+64*W by ring, exp_add]
  exact mul_le_mul (by linarith) ((Nat.cast_le.mpr h.data.profile.records).trans hr)
    (Nat.cast_nonneg _) (exp_pos _).le

end NearData
end Erdos66.Digit
