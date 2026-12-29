import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pairs of a real basis and its residues

A *pair* consists of a real `2 × 2` matrix and, for every prime `p`, a `2 × 2` matrix over
`ℚ_[p]`. The second component records the limits of integral changes of basis in every
`p`-adic completion, which is the same as recording them modulo every positive integer.
This file has the notation of Section 1 of the proof (`a t`, `U x`, the group `Γ`), the rule (6)
for changing the multiplier as a map `op` on pairs, and a few `p`-adic facts.
-/

namespace ContinuedFractionPatternsMultiples

open Matrix

instance factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- Real `2 × 2` matrices. -/
abbrev RM := Matrix (Fin 2) (Fin 2) ℝ
/-- Integral `2 × 2` matrices. -/
abbrev ZM := Matrix (Fin 2) (Fin 2) ℤ
/-- `p`-adic `2 × 2` matrices. -/
abbrev QM (p : Nat.Primes) := Matrix (Fin 2) (Fin 2) ℚ_[p]
/-- A matrix at every prime. -/
abbrev PM := ∀ p : Nat.Primes, QM p
/-- A real matrix with a matrix at every prime. -/
abbrev Pair := RM × PM

/-- The diagonal flow `diag(e^t, e^{-t})`. -/
noncomputable def a (t : ℝ) : RM := !![Real.exp t, 0; 0, Real.exp (-t)]
/-- The upper unipotent matrix. -/
def U (x : ℝ) : RM := !![1, x; 0, 1]
/-- The integral upper unipotent matrix. -/
def UZ (k : ℤ) : ZM := !![1, k; 0, 1]
/-- The coordinate interchange. -/
def W : ZM := !![0, 1; 1, 0]
/-- The real coordinate interchange. -/
def WR : RM := !![0, 1; 1, 0]
/-- The `p`-adic coordinate interchange. -/
noncomputable def WP (p : Nat.Primes) : QM p := !![0, 1; 1, 0]

/-- `GL₂(ℤ)`. -/
def Γ : Set ZM := {L | L.det = 1 ∨ L.det = -1}

/-- An integral matrix as a real matrix. -/
def toR (L : ZM) : RM := L.map (Int.cast)
/-- An integral matrix at every prime. -/
noncomputable def toP (L : ZM) : PM := fun _ => L.map (Int.cast)

/-- The residue component lies in `GL₂(ℤ_p)` at every prime. -/
def Integral (C : PM) : Prop := ∀ p, (∀ i j, ‖C p i j‖ ≤ 1) ∧ ‖(C p).det‖ = 1

/-- The congruence conditions (5): the first row of `C R` is divisible by `B` and the second by
`A`, at every prime. -/
def Cond (C : PM) (A B : ℕ) (R : ZM) : Prop :=
  ∀ p i j, ‖(C p * toP R p) i j‖ ≤ ‖((![B, A] i : ℕ) : ℚ_[p])‖

/-- The real part of (6), with the allowed real normalization `diag(e^s/B, e^{-s}/A)`. -/
noncomputable def opR (A B : ℕ) (s : ℝ) (R : ZM) (g : RM) : RM :=
  !![Real.exp s / B, 0; 0, Real.exp (-s) / A] * g * toR R
/-- The residue part of (6). -/
noncomputable def opP (A B : ℕ) (R : ZM) (C : PM) : PM :=
  fun p => !![(B : ℚ_[p])⁻¹, 0; 0, (A : ℚ_[p])⁻¹] * C p * toP R p
/-- The rule (6) for changing the multiplier from `n` to `n A / B`. -/
noncomputable def op (A B : ℕ) (s : ℝ) (R : ZM) (z : Pair) : Pair :=
  (opR A B s R z.1, opP A B R z.2)

/-- The interchange of axes `(g, C) ↦ (W g W, C W)` of Section 6. -/
noncomputable def swap (z : Pair) : Pair := (WR * z.1 * WR, fun p => z.2 p * WP p)

/-! ### Elementary matrix identities -/

theorem det_a (t : ℝ) : (a t).det = 1 := by
  simp [a, det_fin_two_of, ← Real.exp_add]

theorem a_add (s t : ℝ) : a s * a t = a (s + t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, Real.exp_add]; ring

theorem a_zero : a 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [a]

theorem U_add (x y : ℝ) : U x * U y = U (x + y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [U]; ring

theorem U_zero : U 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [U]

theorem toR_mul (L M : ZM) : toR (L * M) = toR L * toR M :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem toP_mul (L M : ZM) (p : Nat.Primes) : toP (L * M) p = toP L p * toP M p :=
  Matrix.map_mul (f := Int.castRingHom ℚ_[p])

theorem toR_UZ (k : ℤ) : toR (UZ k) = U k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toR, UZ, U]

theorem toR_W : toR W = WR := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toR, W, WR]

theorem toP_W (p : Nat.Primes) : toP W p = WP p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toP, W, WP]

theorem toR_one : toR 1 = 1 := by simp [toR]

theorem toP_one (p : Nat.Primes) : toP 1 p = 1 := by simp [toP]

theorem WR_mul_WR : WR * WR = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [WR]

theorem WP_mul_WP (p : Nat.Primes) : WP p * WP p = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [WP]

theorem W_mul_W : W * W = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W]

theorem det_W : W.det = -1 := by simp [W, det_fin_two_of]

theorem UZ_mem (k : ℤ) : UZ k ∈ Γ := Or.inl (by simp [UZ, det_fin_two_of])

theorem W_mem : W ∈ Γ := Or.inr det_W

theorem mul_mem_Γ {L M : ZM} (hL : L ∈ Γ) (hM : M ∈ Γ) : L * M ∈ Γ := by
  rcases hL with h | h <;> rcases hM with h' | h' <;> simp [Γ, det_mul, h, h']

/-- Conjugating the unipotent by a diagonal matrix. -/
theorem diag_mul_U (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (β : ℝ) :
    !![(B : ℝ)⁻¹, 0; 0, (A : ℝ)⁻¹] * U (-β) =
      U (-(A * β / B)) * !![(B : ℝ)⁻¹, 0; 0, (A : ℝ)⁻¹] := by
  have hA' : (A : ℝ) ≠ 0 := by positivity
  have hB' : (B : ℝ) ≠ 0 := by positivity
  ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  field_simp

theorem diag_mul_a (A B : ℕ) (t : ℝ) :
    !![(B : ℝ)⁻¹, 0; 0, (A : ℝ)⁻¹] * a t = a t * !![(B : ℝ)⁻¹, 0; 0, (A : ℝ)⁻¹] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [a] <;> ring

theorem diag_eq (A B : ℕ) (s : ℝ) :
    !![Real.exp s / B, 0; 0, Real.exp (-s) / A] = a s * !![(B : ℝ)⁻¹, 0; 0, (A : ℝ)⁻¹] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, div_eq_mul_inv]

/-! ### `p`-adic facts -/

theorem norm_natCast_eq (p : Nat.Primes) (n : ℕ) (hn : n ≠ 0) :
    ‖(n : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn), Padic.valuation_natCast]

theorem norm_natCast_le_one (p : Nat.Primes) (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 :=
  Padic.norm_int_le_one n

theorem norm_intCast_le_one (p : Nat.Primes) (n : ℤ) : ‖(n : ℚ_[p])‖ ≤ 1 :=
  Padic.norm_int_le_one n

/-- An integer is divisible by `d` if it is at every prime. -/
theorem dvd_of_norm_le {m : ℤ} {d : ℕ} (hd : d ≠ 0)
    (h : ∀ p : Nat.Primes, ‖(m : ℚ_[p])‖ ≤ ‖(d : ℚ_[p])‖) : (d : ℤ) ∣ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact dvd_zero _
  rw [Int.natCast_dvd]
  have hm' : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  refine (Nat.factorization_prime_le_iff_dvd hd hm').1 fun q hq => ?_
  have := Fact.mk hq
  have key := h ⟨q, hq⟩
  rw [norm_natCast_eq ⟨q, hq⟩ d hd] at key
  have h2 : (((q : ℕ) ^ padicValNat q d : ℕ) : ℤ) ∣ m := by
    have := (Padic.norm_int_le_pow_iff_dvd (p := q) m (padicValNat q d)).1 key
    exact_mod_cast this
  rw [Int.natCast_dvd] at h2
  rw [Nat.factorization_def d hq]
  exact (hq.pow_dvd_iff_le_factorization hm').1 h2

theorem norm_mul_le_of_le {p : Nat.Primes} {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (r : ℝ) (hy : ‖y‖ ≤ r) :
    ‖x * y‖ ≤ r := by
  rw [norm_mul]
  have := norm_nonneg y
  nlinarith [norm_nonneg x]

theorem norm_add_le_of_le {p : Nat.Primes} {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x + y‖ ≤ r :=
  (Padic.nonarchimedean x y).trans (max_le hx hy)

theorem norm_sub_le_of_le {p : Nat.Primes} {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le hx (by rwa [norm_neg])

/-- Two numbers at distance less than the norm of one have equal norms. -/
theorem norm_eq_of_lt {p : Nat.Primes} {x y : ℚ_[p]} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have e : x = (x - y) + y := by ring
  rw [e, Padic.add_eq_max_of_ne h.ne, max_eq_right h.le]

theorem norm_mul_toP_le {p : Nat.Primes} {C : QM p} (hC : ∀ i j, ‖C i j‖ ≤ 1) (R : ZM)
    (i j : Fin 2) : ‖(C * toP R p) i j‖ ≤ 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, toP, Matrix.map_apply]
  exact norm_add_le_of_le (norm_mul_le_of_le (hC _ _) _ (norm_intCast_le_one _ _))
    (norm_mul_le_of_le (hC _ _) _ (norm_intCast_le_one _ _))

theorem norm_dv_eq_one {p : Nat.Primes} {A B : ℕ} (h : ¬ (p : ℕ) ∣ A * B) (i : Fin 2) :
    ‖((![B, A] i : ℕ) : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff]
  have hp : (p : ℕ).Prime := p.2
  fin_cases i
  · exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => h (dvd_mul_of_dvd_right hd _)
  · exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => h (dvd_mul_of_dvd_left hd _)

theorem dv_ne_zero {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (i : Fin 2) : (![B, A] i : ℕ) ≠ 0 := by
  fin_cases i <;> simp <;> omega

/-! ### Continuity and closedness -/

theorem continuous_op (A B : ℕ) (s : ℝ) (R : ZM) : Continuous (op A B s R) := by
  refine Continuous.prodMk ?_ ?_
  · exact ((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const)
  · refine continuous_pi fun p => ?_
    exact (continuous_const.matrix_mul ((continuous_apply p).comp continuous_snd)).matrix_mul
      continuous_const

theorem continuous_swap : Continuous swap := by
  refine Continuous.prodMk ?_ ?_
  · exact ((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const)
  · exact continuous_pi fun p =>
      ((continuous_apply p).comp continuous_snd).matrix_mul continuous_const

theorem isClosed_integral : IsClosed {C : PM | Integral C} := by
  simp only [Integral, Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun p => IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    have hc : Continuous fun C : PM => C p i j :=
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply p))
    exact isClosed_le (continuous_norm.comp hc) continuous_const
  · have hc : Continuous fun C : PM => C p := continuous_apply p
    exact isClosed_eq (continuous_norm.comp hc.matrix_det) continuous_const

/-- The integral residue matrices form a compact set. -/
theorem isCompact_ball : IsCompact {C : PM | ∀ p i j, ‖C p i j‖ ≤ 1} := by
  have : {C : PM | ∀ p i j, ‖C p i j‖ ≤ 1} =
      Set.pi Set.univ fun (p : Nat.Primes) => Set.pi Set.univ fun i => Set.pi Set.univ fun j =>
        Metric.closedBall (0 : ℚ_[p]) 1 := by
    ext C
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h p _ i _ j _; simpa using h p i j
    · intro h p i j; simpa using h p trivial i trivial j trivial
  rw [this]
  exact isCompact_univ_pi fun p => isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
    isCompact_closedBall _ _

theorem toP_integral {L : ZM} (hL : L ∈ Γ) : Integral (toP L) := by
  intro p
  refine ⟨fun i j => by simpa [toP] using norm_intCast_le_one p (L i j), ?_⟩
  have : (toP L p).det = ((L.det : ℤ) : ℚ_[p]) := by
    simp [toP, Matrix.det_fin_two]
  rcases hL with h | h <;> simp [this, h]

end ContinuedFractionPatternsMultiples
