import Conjectures.FredericksonYepremyanOddAffine.Even
import Conjectures.FredericksonYepremyanOddAffine.LongCase
import Conjectures.FredericksonYepremyanOddAffine.ShortCase
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Frederickson–Yepremyan Question 8.2: odd-length affine-type equations over finite fields

Formalization of `results/frederickson-yepremyan-odd-affine`. For a finite field `F` with `q ≥ 3`
elements, the question asks for savings `δ(k) → 1` such that every `A ⊆ F ^ n` without a generic
solution of any affine-type equation in `2 k + 1` variables with nonzero coefficients has size
`O(N ^ (1 - δ(k)))`, `N = q ^ n`.

* `question_8_2`: the answer for `F` is yes exactly when `q` is odd.
* `question_8_2_primePower`: the same for the field with `p ^ a ≥ 3` elements, for every prime `p` and
  `a ≥ 1`.
* `main_theorem_even`: for `q = 2 ^ a`, `a ≥ 2`, every valid saving is at most
  `1 - 1 / a = 1 - 1 / log₂ q`; the witness sets are those of `theorem_2_1`.
* `main_theorem_odd`: for odd `q` and `k ≥ 3`, the bound `|A| < C N ^ (1 / max 2 ⌊k / 2⌋)`, with
  `C` depending only on `q` and `k`.
* `saving_le_greedy`, `deltaQ_bounds`, `deltaQ_ratio_tendsto`: comparison with the greedy lower bound.

The numbered statements of the written proof are `proposition_1_1`, `lemma_1_2`, `proposition_1_3`,
`theorem_2_1`, `lemma_3_1`, `corollary_3_2`, `lemma_4_1_count`, `lemma_4_1_independent`, `lemma_4_2_a`,
`lemma_4_2_b`, `lemma_4_2_b_finrank`, `lemma_4_2_c`, `remark_4_3`, `proposition_5_1`, `lemma_6_1`,
`lemma_6_2` and `lemma_6_3` in the submodules. No published theorem is assumed.
-/

namespace FredericksonYepremyanOddAffine

open Finset Filter Topology

/-! ## Assembly of the constants -/

section assembly

/-- The exponent denominator `s = max 2 ⌊k / 2⌋`. -/
def sPar (k : ℕ) : ℕ := max 2 (k / 2)

/-- `δ = q ^ (-(s + D + 1))` with `D = 2 k ^ 2`. -/
noncomputable def dlt (q k : ℕ) : ℝ := ((q : ℝ) ^ (sPar k + 2 * k ^ 2 + 1))⁻¹

/-- `β₀ = γ₁ / 2`. -/
noncomputable def beta0 (q k : ℕ) : ℝ := gam q (sPar k) (dlt q k) 1 / 2

/-- A threshold, in units of `N ^ (1 / s)`, that exceeds every size needed in the case analysis. -/
noncomputable def thr (q k : ℕ) : ℝ :=
  eps q (sPar k) (dlt q k) (sPar k) ^ (-(1 / (sPar k : ℝ))) +
    (2 / gam q (sPar k) (dlt q k) 2 +
      ∑ l ∈ Icc 3 (sPar k), (q : ℝ) ^ (l * k) / cConst l k (beta0 q k) +
      ((q : ℝ) ^ (2 * k) + 1) + 2 / beta0 q k +
      4 * ((q : ℝ) ^ (2 * k) + 1) ^ 2 / beta0 q k ^ 2 + 1)

/-- The constant `C_{q,k}` of the main theorem. -/
noncomputable def mainConst (q k : ℕ) : ℝ := q * (8 / beta0 q k ^ 2 * thr q k) + 1

variable {q k : ℕ}

theorem two_le_sPar : 2 ≤ sPar k := le_max_left _ _

theorem dlt_pos (hq : 1 ≤ q) : 0 < dlt q k := by
  have : (0 : ℝ) < q := by exact_mod_cast hq
  unfold dlt; positivity

theorem dlt_le_one (hq : 1 ≤ q) : dlt q k ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hq))

theorem beta0_pos (hq : 1 ≤ q) : 0 < beta0 q k := half_pos (gam_pos hq (dlt_pos hq) 1)

theorem beta0_le_one (hq : 1 ≤ q) : beta0 q k ≤ 1 := by
  have := gam_le_one (s := sPar k) hq (dlt_pos (k := k) hq) (dlt_le_one hq) 1
  unfold beta0
  linarith

/-- The size conditions that follow from `thr q k * T ≤ b`, `T ≥ 1`. -/
theorem thr_spec (hq : 1 ≤ q) {T b : ℝ} (hT : 1 ≤ T) (hb : thr q k * T ≤ b) :
    eps q (sPar k) (dlt q k) (sPar k) ^ (-(1 / (sPar k : ℝ))) * T ≤ b ∧
    2 / gam q (sPar k) (dlt q k) 2 ≤ b ∧
    (∀ l, 3 ≤ l → l ≤ sPar k → (q : ℝ) ^ (l * k) / cConst l k (beta0 q k) < b) ∧
    (q : ℝ) ^ (2 * k) < b ∧
    max (2 / beta0 q k) (4 * (((q ^ (2 * k) + 1 : ℕ) : ℝ)) ^ 2 / beta0 q k ^ 2) ≤ b := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hβ := beta0_pos (k := k) hq
  have h1 := gam_pos (s := sPar k) hq (dlt_pos (k := k) hq) 2
  have h2 : 0 < eps q (sPar k) (dlt q k) (sPar k) ^ (-(1 / (sPar k : ℝ))) :=
    Real.rpow_pos_of_pos (eps_pos hq (dlt_pos hq) _) _
  have hterm : ∀ l, 0 < (q : ℝ) ^ (l * k) / cConst l k (beta0 q k) := fun l =>
    div_pos (by positivity) (cConst_pos l k hβ)
  have h3 : 0 ≤ ∑ l ∈ Icc 3 (sPar k), (q : ℝ) ^ (l * k) / cConst l k (beta0 q k) :=
    sum_nonneg fun l _ => (hterm l).le
  have h4 : 0 < 2 / gam q (sPar k) (dlt q k) 2 := by positivity
  have h5 : 0 < (q : ℝ) ^ (2 * k) := by positivity
  have h6 : 0 < 2 / beta0 q k := by positivity
  have h7 : 0 < 4 * ((q : ℝ) ^ (2 * k) + 1) ^ 2 / beta0 q k ^ 2 := by positivity
  have hthr : 0 < thr q k := by unfold thr; linarith
  have h8 : thr q k ≤ thr q k * T := le_mul_of_one_le_right hthr.le hT
  have h9 : thr q k ≤ b := h8.trans hb
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hb, ?_, ?_, ?_, max_le ?_ ?_⟩
  · unfold thr; linarith
  · refine le_trans ?_ h9; unfold thr; linarith
  · intro l hl hls
    have h10 : (q : ℝ) ^ (l * k) / cConst l k (beta0 q k) ≤
        ∑ l ∈ Icc 3 (sPar k), (q : ℝ) ^ (l * k) / cConst l k (beta0 q k) :=
      single_le_sum (f := fun l => (q : ℝ) ^ (l * k) / cConst l k (beta0 q k))
        (fun l _ => (hterm l).le) (mem_Icc.2 ⟨hl, hls⟩)
    refine lt_of_lt_of_le ?_ h9; unfold thr; linarith
  · refine lt_of_lt_of_le ?_ h9; unfold thr; linarith
  · refine le_trans ?_ h9; unfold thr; linarith
  · push_cast
    refine le_trans ?_ h9; unfold thr; linarith

variable {F : Type*} [Field F] [Fintype F] {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

/-- The case of minimal length at least three. -/
theorem circuit_of_long (hodd : Odd (Fintype.card F)) {B : Finset V} (hBne : B.Nonempty)
    (hB : thr (Fintype.card F) k * (Fintype.card V : ℝ) ^ (1 / (sPar k : ℝ)) ≤ B.card) {l : ℕ}
    (hl : IsLeast {l | 1 ≤ l ∧ l ≤ sPar k ∧
      PropP F (Fintype.card F) (sPar k) (dlt (Fintype.card F) k) B l} l) (hl3 : 3 ≤ l) :
    HasCircuit F B (2 * k + 1) := by
  classical
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hT : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 / (sPar k : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)) (by positivity)
  obtain ⟨h1, -, h3, -, -⟩ := thr_spec hq hT hB
  obtain ⟨-, hls, hkey⟩ := (lemma_3_1 two_le_sPar (dlt_pos hq) (dlt_le_one hq) hBne h1).2 l hl
  obtain ⟨lam, hlam, Z, hZ, hw⟩ := hl.1.2.2
  have hs : sPar k = k / 2 := by unfold sPar at hls ⊢; omega
  refine proposition_5_1 (δ := dlt (Fintype.card F) k) (β := beta0 (Fintype.card F) k) hodd
    (by omega) hl3 (hs ▸ hls) hlam (by unfold dlt; rw [hs]) (fun z hz => (mem_filter.1 hz).2)
    (beta0_pos hq) (beta0_le_one hq) (le_trans ?_ (hkey lam hlam Z hZ hw)) (h3 l hl3 hls)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have := gam_mono (s := sPar k) hq (dlt_pos (k := k) hq) (dlt_le_one hq) (show 1 ≤ l by omega)
  unfold beta0
  linarith

/-- For odd `q` and `k ≥ 3`, a large subset of an affine hyperplane slice contains a
`(2 k + 1)`-circuit. -/
theorem circuit_in_slice (hodd : Odd (Fintype.card F)) (hk : 3 ≤ k) {φ : Module.Dual F V}
    {A' : Finset V} (hφ : ∀ v ∈ A', φ v = 1)
    (hA : 8 / beta0 (Fintype.card F) k ^ 2 * thr (Fintype.card F) k *
      (Fintype.card V : ℝ) ^ (1 / (sPar k : ℝ)) ≤ A'.card) :
    HasCircuit F A' (2 * k + 1) := by
  classical
  set q := Fintype.card F with hqdef
  have hq : 1 ≤ q := Fintype.card_pos
  set T := (Fintype.card V : ℝ) ^ (1 / (sPar k : ℝ)) with hTdef
  have hT : (1 : ℝ) ≤ T :=
    Real.one_le_rpow (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)) (by positivity)
  have hβ := beta0_pos (k := k) hq
  have hβ1 := beta0_le_one (k := k) hq
  have hsc : beta0 q k ^ 2 / 8 ≤ 1 := by nlinarith
  have hAX : thr q k * T ≤ beta0 q k ^ 2 / 8 * A'.card := by
    have := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ beta0 q k ^ 2 / 8)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hAA : thr q k * T ≤ A'.card :=
    hAX.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hsc)
  obtain ⟨h1, -, -, h4, h5⟩ := thr_spec hq hT hAA
  have hAne : A'.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < A'.card := lt_of_le_of_lt (by positivity) h4
    exact_mod_cast this
  obtain ⟨⟨l, hl⟩, h31⟩ := lemma_3_1 two_le_sPar (dlt_pos (k := k) hq) (dlt_le_one hq) hAne h1
  obtain ⟨hl2, hls, hkey⟩ := h31 l hl
  rcases Nat.lt_or_ge 2 l with hl3 | hl3
  · exact circuit_of_long hodd hAne hAA hl hl3
  obtain rfl : l = 2 := by omega
  obtain ⟨lam, hlam, Z, hZ, hw⟩ := hl.1.2.2
  have hw' := hkey lam hlam Z hZ hw
  set R := Z.filter (Robust (dlt q k) lam A') with hR
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have S : Setup k φ lam (dlt q k) A' R := by
    refine ⟨hφ, hlam, ?_, fun z hz => (mem_filter.1 hz).2⟩
    unfold dlt
    refine inv_anti₀ (by positivity) (pow_le_pow_right₀ hq1 ?_)
    have := two_le_sPar (k := k)
    omega
  have hwβ : beta0 q k * (A'.card : ℝ) ^ 2 ≤ weight lam A' R := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hw'
    have := gam_mono (s := sPar k) hq (dlt_pos (k := k) hq) (dlt_le_one hq) (show 1 ≤ 2 by omega)
    unfold beta0
    linarith
  obtain ⟨X, hXA, hXc, hX⟩ := lemma_6_1 hβ hwβ h5
  have hXT : thr q k * T ≤ X.card := hAX.trans hXc
  obtain ⟨x1, x2, -, x4, -⟩ := thr_spec hq hT hXT
  have hXq : Fintype.card F ^ (2 * k) < X.card := by exact_mod_cast x4
  by_cases c3 : HasCircuit F X 3
  · obtain ⟨C, hCX, hCc, hC⟩ := c3
    obtain ⟨u, hu⟩ : C.Nonempty := card_pos.1 (by omega)
    exact lemma_6_2 S hXA hX hXq (k - 1) C hC (hCX.trans hXA) ⟨u, hu, hCX hu⟩ (by omega)
  by_cases c4 : HasCircuit F X 4
  · obtain ⟨C, hCA, hC, hCc, hu⟩ := lemma_6_3 (two_ne_zero_of_odd hodd) S hk hXA hX c4
    exact lemma_6_2 S hXA hX hXq (k - 3) C hC hCA hu (by omega)
  have hXne : X.Nonempty := card_pos.1 (by omega)
  obtain ⟨-, hcor⟩ := corollary_3_2 two_le_sPar (dlt_pos (k := k) hq) (dlt_le_one hq)
    (fun v hv => hφ v (hXA hv)) c3 c4 x2
  obtain ⟨l', hl'⟩ :=
    (lemma_3_1 two_le_sPar (dlt_pos (k := k) hq) (dlt_le_one hq) hXne x1).1
  obtain ⟨C, hCX, hC⟩ := circuit_of_long hodd hXne hXT hl' ((hcor x1).2 l' hl').1
  exact ⟨C, hCX.trans hXA, hC⟩

theorem mainConst_pos (hq : 1 ≤ q) : 0 < mainConst q k := by
  have h := (thr_spec (q := q) (k := k) (T := 1) (b := thr q k) hq le_rfl (by rw [mul_one])).2.2.2.1
  have h1 : 0 < thr q k := lt_of_le_of_lt (by positivity) h
  have h2 := beta0_pos (k := k) hq
  unfold mainConst
  positivity

end assembly

/-! ## The main theorem -/

section main

variable {F : Type*} [Field F]

/-- `A` contains no generic solution of any affine-type equation in `2 k + 1` variables: nonzero
coefficients with sum zero. -/
def Avoids (k : ℕ) {n : ℕ} (A : Finset (Fin n → F)) : Prop :=
  ∀ lam : Fin (2 * k + 1) → F, (∀ i, lam i ≠ 0) → ∑ i, lam i = 0 →
    ∀ x : Fin (2 * k + 1) → Fin n → F, (∀ i, x i ∈ A) → ¬ IsGenericSolution lam x

variable (F) in
/-- `d` is a valid exponent saving at `k`: sets avoiding all affine-type equations in `2 k + 1`
variables have size `O(N ^ (1 - d))` as `n → ∞`, where `N = q ^ n`. -/
def ValidSaving [Fintype F] (k : ℕ) (d : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Fin n → F), Avoids k A →
    (A.card : ℝ) ≤ C * ((Fintype.card F : ℝ) ^ n) ^ (1 - d)

variable (F) in
/-- The property asked for in Question 8.2, for the finite field `F`. -/
def Question82 [Fintype F] : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 1) ∧ ∀ k, 1 ≤ k → ValidSaving F k (δ k)

/-- **Main Theorem, part 2 (contrapositive form).** For odd `q` and `k ≥ 3`, a set of size at least
`C N ^ (1 / max 2 ⌊k / 2⌋)` contains a generic solution of some affine-type equation in `2 k + 1`
variables with nonzero coefficients. -/
theorem exists_generic_of_large [Fintype F] (hodd : Odd (Fintype.card F)) {k : ℕ} (hk : 3 ≤ k)
    {n : ℕ} (A : Finset (Fin n → F))
    (hA : mainConst (Fintype.card F) k *
      ((Fintype.card F : ℝ) ^ n) ^ (1 / ((max 2 (k / 2) : ℕ) : ℝ)) ≤ A.card) :
    ∃ lam : Fin (2 * k + 1) → F, (∀ i, lam i ≠ 0) ∧ ∑ i, lam i = 0 ∧
      ∃ x : Fin (2 * k + 1) → Fin n → F, (∀ i, x i ∈ A) ∧ IsGenericSolution lam x := by
  classical
  obtain ⟨φ, hφc, -, -, hφ⟩ := lemma_1_2 (F := F) A
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hqR : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hN : (Fintype.card (Fin n → F) : ℝ) = (Fintype.card F : ℝ) ^ n := by simp
  have hT : (1 : ℝ) ≤ ((Fintype.card F : ℝ) ^ n) ^ (1 / (sPar k : ℝ)) :=
    Real.one_le_rpow (one_le_pow₀ hqR) (by positivity)
  have hcirc : HasCircuit F (slice φ A) (2 * k + 1) := by
    refine circuit_in_slice hodd hk (φ := φ) (fun v hv => (mem_filter.1 hv).2) ?_
    refine le_trans ?_ hφc
    rw [hN, le_div_iff₀ (by linarith)]
    change mainConst (Fintype.card F) k * ((Fintype.card F : ℝ) ^ n) ^ (1 / (sPar k : ℝ)) ≤ _ at hA
    unfold mainConst at hA
    linarith
  obtain ⟨lam, h1, h2, x, h3, h4⟩ := hφ _ (by omega) hcirc
  exact ⟨lam, h1, h2, x, fun i => (mem_filter.1 (h3 i)).1, h4⟩

/-- **Main Theorem, part 2.** For every odd `q ≥ 3` and `k ≥ 3` there is `C > 0`, depending only on `q`
and `k`, such that for every field with `q` elements and every `n`, a subset of `F ^ n` without generic
solutions of affine-type equations in `2 k + 1` variables with nonzero coefficients has fewer than
`C N ^ (1 / max 2 ⌊k / 2⌋)` elements. -/
theorem main_theorem_odd {q k : ℕ} (hodd : Odd q) (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F], Fintype.card F = q →
      ∀ (n : ℕ) (A : Finset (Fin n → F)), Avoids k A →
        (A.card : ℝ) < C * ((q : ℝ) ^ n) ^ (1 / ((max 2 (k / 2) : ℕ) : ℝ)) := by
  refine ⟨mainConst q k, mainConst_pos hodd.pos, ?_⟩
  rintro F _ _ rfl n A hA
  by_contra hcon
  obtain ⟨lam, h1, h2, x, h3, h4⟩ := exists_generic_of_large hodd hk A (not_lt.1 hcon)
  exact hA lam h1 h2 x h3 h4

/-- The saving of the main theorem: `0` for `k ≤ 2`, and `1 - 1 / max 2 ⌊k / 2⌋` for `k ≥ 3`. -/
noncomputable def deltaQ (k : ℕ) : ℝ := if k ≤ 2 then 0 else 1 - 1 / ((max 2 (k / 2) : ℕ) : ℝ)

/-- For odd `q` the savings `deltaQ` are valid. -/
theorem validSaving_deltaQ [Fintype F] (hodd : Odd (Fintype.card F)) (k : ℕ) :
    ValidSaving F k (deltaQ k) := by
  unfold deltaQ
  split_ifs with hk
  · refine ⟨1, Eventually.of_forall fun n A _ => ?_⟩
    rw [sub_zero, Real.rpow_one, one_mul]
    have := card_le_univ A
    rw [Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  · obtain ⟨C, -, hC⟩ := main_theorem_odd hodd (show 3 ≤ k by omega)
    refine ⟨C, Eventually.of_forall fun n A hA => ?_⟩
    rw [sub_sub_cancel]
    exact (hC F rfl n A hA).le

/-- For `k ≥ 4`, `1 - δ(k)` lies between `2 / k` and `4 / k`. -/
theorem deltaQ_bounds {k : ℕ} (hk : 4 ≤ k) : 2 / (k : ℝ) ≤ 1 - deltaQ k ∧ 1 - deltaQ k ≤ 4 / k := by
  have hm : max 2 (k / 2) = k / 2 := by omega
  have h1 : (2 : ℝ) * (k / 2 : ℕ) ≤ k := by exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
  have h2 : (k : ℝ) ≤ 4 * (k / 2 : ℕ) := by exact_mod_cast (by omega : k ≤ 4 * (k / 2))
  have h3 : (0 : ℝ) < (k / 2 : ℕ) := by exact_mod_cast (by omega : 0 < k / 2)
  have h4 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [deltaQ, ite_eq_right (by omega), hm, sub_sub_cancel]
  constructor
  · rw [div_le_div_iff₀ h4 h3]; linarith
  · rw [div_le_div_iff₀ h3 h4]; linarith

theorem deltaQ_tendsto : Tendsto deltaQ atTop (𝓝 1) := by
  have h : Tendsto (fun k => 1 - deltaQ k) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun k : ℕ => 4 / (k : ℝ)) ?_ ?_ (tendsto_const_div_atTop_nhds_zero_nat 4)
    · filter_upwards [eventually_ge_atTop 4] with k hk
      exact le_trans (by positivity) (deltaQ_bounds hk).1
    · filter_upwards [eventually_ge_atTop 4] with k hk
      exact (deltaQ_bounds hk).2
  have h2 := h.const_sub 1
  simpa using h2

/-- Comparing powers of `N = q ^ n` as `n → ∞`. -/
theorem exponent_le {q : ℕ} (hq : 2 ≤ q) {α β c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c * ((q : ℝ) ^ n) ^ α ≤ C * ((q : ℝ) ^ n) ^ β) : α ≤ β := by
  by_contra hlt
  push Not at hlt
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 : Tendsto (fun n : ℕ => ((q : ℝ) ^ (α - β)) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hq1 (sub_pos.2 hlt))
  obtain ⟨n, hn1, hn2⟩ := (h.and (h1.eventually_gt_atTop (C / c))).exists
  have hN : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have h2 : ((q : ℝ) ^ (α - β)) ^ n = ((q : ℝ) ^ n) ^ α / ((q : ℝ) ^ n) ^ β := by
    rw [← Real.rpow_sub hN, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, mul_comm, Real.rpow_mul hq0.le,
      Real.rpow_natCast]
  rw [h2, div_lt_div_iff₀ hc (Real.rpow_pos_of_pos hN _)] at hn2
  linarith

/-- **Main Theorem, part 1.** For `q = 2 ^ a` with `a ≥ 2`, every valid saving, at every `k`, is at most
`1 - 1 / a = 1 - 1 / log₂ q`. -/
theorem main_theorem_even [Fintype F] {a : ℕ} (ha : 2 ≤ a) (hq : Fintype.card F = 2 ^ a) {k : ℕ}
    {d : ℝ} (hd : ValidSaving F k d) :
    d ≤ 1 - 1 / (a : ℝ) ∧ d ≤ 1 - 1 / Real.logb 2 (Fintype.card F) := by
  obtain ⟨C, hC⟩ := hd
  have hlog : Real.logb 2 (Fintype.card F) = a := by
    rw [hq]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have h : 1 / (a : ℝ) ≤ 1 - d := by
    refine exponent_le (q := Fintype.card F) Fintype.one_lt_card (c := 1 / 2) (C := C) (by norm_num) ?_
    filter_upwards [hC, eventually_ge_atTop 1] with n hn h1
    obtain ⟨-, h2, -, h3⟩ := theorem_2_1 ha hq h1
    rw [← h2]
    exact hn _ fun lam hlam _ x hx => h3 k lam hlam x hx
  rw [hlog]
  constructor <;> linarith

/-- **Greedy limitation.** For every finite field and `k ≥ 1`, every valid saving satisfies
`1 - d ≥ 1 / (2 k)`. -/
theorem saving_le_greedy [Fintype F] {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd : ValidSaving F k d) :
    1 / (2 * k : ℝ) ≤ 1 - d := by
  obtain ⟨C, hC⟩ := hd
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  refine exponent_le (q := Fintype.card F) Fintype.one_lt_card (c := (Fintype.card F : ℝ)⁻¹) (C := C)
    (by positivity) ?_
  filter_upwards [hC, eventually_ge_atTop 1] with n hn h1
  obtain ⟨A, hA, -, h2⟩ := proposition_1_3 (F := F) h1 hk
  exact hA.trans (hn A fun lam hlam _ x hx => h2 lam hlam x hx)

/-- The exponent `1 - δ(k)` of the main theorem is asymptotically `4` times the greedy exponent
`1 / (2 k)`. -/
theorem deltaQ_ratio_tendsto :
    Tendsto (fun k : ℕ => (1 - deltaQ k) / (1 / (2 * k : ℝ))) atTop (𝓝 4) := by
  have hup : Tendsto (fun k : ℕ => 4 + 8 / (k : ℝ)) atTop (𝓝 4) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ)).const_add 4
  have key : ∀ k : ℕ, 4 ≤ k → 4 ≤ (1 - deltaQ k) / (1 / (2 * k : ℝ)) ∧
      (1 - deltaQ k) / (1 / (2 * k : ℝ)) ≤ 4 + 8 / (k : ℝ) := by
    intro k hk
    have hm : max 2 (k / 2) = k / 2 := by omega
    have h1 : (2 : ℝ) * (k / 2 : ℕ) ≤ k := by exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
    have h2 : (k : ℝ) ≤ 4 * (k / 2 : ℕ) := by exact_mod_cast (by omega : k ≤ 4 * (k / 2))
    have h5 : (k : ℝ) ≤ 2 * (k / 2 : ℕ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * (k / 2) + 1)
    have h3 : (0 : ℝ) < (k / 2 : ℕ) := by exact_mod_cast (by omega : 0 < k / 2)
    have h4 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [deltaQ, ite_eq_right (by omega), hm, sub_sub_cancel]
    generalize ((k / 2 : ℕ) : ℝ) = m at *
    have h6 : 1 / m / (1 / (2 * (k : ℝ))) = 2 * k / m := by field_simp
    rw [h6]
    constructor
    · rw [le_div_iff₀ h3]; linarith
    · rw [div_le_iff₀ h3]
      have h7 : 2 ≤ 8 / (k : ℝ) * m := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h4]; linarith
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with k hk using (key k hk).1
  · filter_upwards [eventually_ge_atTop 4] with k hk using (key k hk).2

/-- **Answer to Question 8.2.** For a finite field `F` with `q ≥ 3` elements, savings `δ(k) → 1` exist
if and only if `q` is odd. -/
theorem question_8_2 [Fintype F] (hq : 3 ≤ Fintype.card F) :
    Question82 F ↔ Odd (Fintype.card F) := by
  constructor
  · rintro ⟨δ, hδ, hv⟩
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨p, hp⟩ := CharP.exists F
    obtain ⟨a, hpp, ha⟩ := FiniteField.card F p
    have h2 : 2 ∣ p ^ (a : ℕ) := ha ▸ hodd.two_dvd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).1 (Nat.prime_two.dvd_of_dvd_pow h2)
    have ha2 : 2 ≤ (a : ℕ) := by
      by_contra h
      have h1 : (a : ℕ) = 1 := by have := a.pos; omega
      rw [ha, h1] at hq
      omega
    have hle : (1 : ℝ) ≤ 1 - 1 / ((a : ℕ) : ℝ) := by
      refine le_of_tendsto hδ ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact (main_theorem_even ha2 ha (hv k hk)).1
    have hpos : (0 : ℝ) < 1 / ((a : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((a : ℕ) : ℝ) := by exact_mod_cast a.pos
      positivity
    linarith
  · intro hodd
    exact ⟨deltaQ, deltaQ_tendsto, fun k _ => validSaving_deltaQ hodd k⟩

/-- Question 8.2 for every prime power `q = p ^ a ≥ 3`: the answer is yes exactly when `p ≠ 2`. -/
theorem question_8_2_primePower (p a : ℕ) [Fact p.Prime] (ha : a ≠ 0) (hq : 3 ≤ p ^ a)
    [Fintype (GaloisField p a)] : Question82 (GaloisField p a) ↔ p ≠ 2 := by
  have hc : Fintype.card (GaloisField p a) = p ^ a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p a ha]
  rw [question_8_2 (hc ▸ hq), hc, Nat.odd_pow_iff ha]
  exact ⟨fun h h2 => by rw [h2] at h; exact absurd h (by decide),
    fun h => (Fact.out : p.Prime).odd_of_ne_two h⟩

end main

open Finset Filter Topology

/-- The question as literally posed, for all finite fields with at least three elements at once, has
answer no: the field with four elements already fails. -/
theorem question_8_2_literal :
    ¬ ∀ (F : Type) [Field F] [Fintype F], 3 ≤ Fintype.card F → Question82 F := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
  exact (question_8_2_primePower 2 2 two_ne_zero (by norm_num)).1
    (h (GaloisField 2 2) (by rw [hc]; norm_num)) rfl

/-- Validity of a saving is inherited by every smaller number. -/
theorem ValidSaving.mono {F : Type*} [Field F] [Fintype F] {k : ℕ} {d d' : ℝ}
    (h : ValidSaving F k d) (hd : d' ≤ d) : ValidSaving F k d' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, hC.mono fun n hn A hA => (hn A hA).trans ?_⟩
  have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ n :=
    one_le_pow₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F))
  exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (by positivity) (le_max_right _ _)

/-- Three points of an affine line over `ZMod 3` form a generic solution of `x + y + z = 0`, an
affine-type equation, so the notion is not vacuous. -/
theorem isGenericSolution_example :
    IsGenericSolution (fun _ : Fin 3 => (1 : ZMod 3)) ![![1, 0], ![1, 1], ![(1 : ZMod 3), 2]] := by
  unfold IsGenericSolution
  decide

end FredericksonYepremyanOddAffine
