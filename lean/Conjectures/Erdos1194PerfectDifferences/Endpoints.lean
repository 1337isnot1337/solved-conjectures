import Conjectures.Erdos1194PerfectDifferences.Schedule
import Conjectures.Erdos1194PerfectDifferences.Digits
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Erdős #1194: the primary endpoints

The deterministic part of the level-local primary construction.  Fix a prime `q` (huge) and
put `p = 9q`.  A label `n` of level `k` (in base `p`) is written in balanced base `q` with
digits `t(n)` and digit polynomial `P_n ∈ 𝔽_q[X]`.

* Three tests per level (letters `0, 1, 2`, the active tests `act k L` of `Schedule`).  Test
  `i` has a field `F_i = GF(q^{m_i})`, `m_i = tM i`, a fixed basis, and the projection
  `P ↦ P mod (X - c_i)^{r_i}` with `c_i = 0, 1, -1` according to the letter.  The input of a
  label is the vector of the `r_i` coefficients of the projection plus a level shift
  `y ∈ 𝔽_q^{r_i}`, followed by the tag: a `1` and the base-`q` digits of `k - B_i`.  The stored value is the square
  of the input in `F_i`, written in the basis.
* Each test region also stores the parity vector of `t(n)` (packed in base 5, then written
  in base `q`) and the Sidon code of the identifier `(k - B_i) q^{E_i} + (n mod q^{E_i})`.
* All other window slots hold free digits.  Reserved positions hold the stage digits.
* The endpoint of sign `σ` is the low part `L^σ(n)` (base `q`) plus the digits in base `p`.

The randomness of one level is a point `ω` of the finite box `Om q k`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Erdos1194PerfectDifferences

/-! ## Labels -/

/-- The identifier exponent at level `k` (the smallest among the active tests). -/
noncomputable def eL (k : ℕ) : ℕ := tE (blkOf k - 2)

/-- Labels of level `k` used by the primary rows. -/
noncomputable def Lab (q k : ℕ) : Finset ℕ :=
  (levelSet (9 * q) k).filter (fun n => n % q ^ eL k ≠ 0)

/-- The maximal number of shift coordinates at a level. -/
noncomputable def rmax (k : ℕ) : ℕ := tR (act k 0) + tR (act k 1) + tR (act k 2)

/-- Index set of the randomness of one level: shifts of the three tests and free digits
of each label at each slot. -/
abbrev Idx (q k : ℕ) := (Fin 3 × Fin (rmax k)) ⊕ (Fin ((9 * q) ^ k) × Fin (hi k))

/-- The randomness of one level. -/
abbrev Om (q k : ℕ) := Idx q k → Fin q

section Defs

variable (q : ℕ)

/-- Root of the projection polynomial of test `i`. -/
def cL (i : ℕ) : ZMod q := if i % 3 = 0 then 0 else if i % 3 = 1 then 1 else -1

/-- The projection polynomial `(X - c_i)^{r_i}`. -/
noncomputable def Gp (i : ℕ) : (ZMod q)[X] := (X - C (cL q i)) ^ tR i

/-- The ordinary projection of test `i`. -/
noncomputable def proj (i : ℕ) (P : (ZMod q)[X]) : (ZMod q)[X] := P %ₘ Gp q i

/-- Digit polynomial of a label. -/
noncomputable def lp (n : ℕ) : (ZMod q)[X] := poly q (n : ℤ)

/-- The label part of the input vector (linear in `P`). -/
noncomputable def vinP (i : ℕ) (P : (ZMod q)[X]) : Fin (tM i) → ZMod q :=
  fun j => if (j : ℕ) < tR i then (proj q i P).coeff j else 0

/-- The shift and tag part of the input vector at level `k`: the shift `y` on the ordinary
coordinates, then the tag: a `1` followed by the base-`q` digits of `k - B_i`. -/
def vinS (i k : ℕ) (y : ℕ → ZMod q) : Fin (tM i) → ZMod q :=
  fun j => if (j : ℕ) < tR i then y j else if (j : ℕ) = tR i then 1
    else (((k - Bk i) / q ^ ((j : ℕ) - tR i - 1) % q : ℕ) : ZMod q)

/-- Packed parity vector: `Σ_j e_j 5^j` over the lifetime length. -/
noncomputable def PV (i n : ℕ) : ℕ :=
  ∑ j ∈ range (kap (Bk (i + 3))), (par (tdig q n j)).toNat * 5 ^ j

/-- Identifier of a label at level `k` for test `i`. -/
def idn (i k n : ℕ) : ℕ := (k - Bk i) * q ^ tE i + n % q ^ tE i

/-- Range of the identifiers of test `i`. -/
def Jq (i : ℕ) : ℕ := Bk (i + 3) * q ^ tE i

/-- Stored identifier code. -/
def cd (i k n : ℕ) : ℕ := sidonCode (Jq q i) (idn q i k n)

/-- Shift of letter `L` from the randomness. -/
noncomputable def shift {k : ℕ} (ω : Om q k) (L : ℕ) : ℕ → ZMod q := fun j =>
  if h : L < 3 ∧ j < rmax k then ((ω (Sum.inl (⟨L, h.1⟩, ⟨j, h.2⟩))).val : ZMod q) else 0

/-- Free digit of label `n` at slot `c`. -/
noncomputable def free {k : ℕ} (ω : Om q k) (n c : ℕ) : ℕ :=
  if h : n < (9 * q) ^ k ∧ c < hi k then (ω (Sum.inr (⟨n, h.1⟩, ⟨c, h.2⟩))).val else 0

end Defs

/-- The letter of the test whose region contains slot `c` at level `k` (`3` if none). -/
noncomputable def testOf (k c : ℕ) : ℕ :=
  if tA (act k 0) ≤ c ∧ c < tA (act k 0) + tS (act k 0) then 0
  else if tA (act k 1) ≤ c ∧ c < tA (act k 1) + tS (act k 1) then 1
  else if tA (act k 2) ≤ c ∧ c < tA (act k 2) + tS (act k 2) then 2 else 3

section FieldDefs

variable (q : ℕ) [Fact q.Prime]

/-- The field of test `i`. -/
abbrev Fld (i : ℕ) := GaloisField q (tM i)

theorem tM_ne_zero (i : ℕ) : tM i ≠ 0 := by unfold tM tH; omega

/-- A basis of the field of test `i`. -/
noncomputable def bas (i : ℕ) : Module.Basis (Fin (tM i)) (ZMod q) (Fld q i) :=
  Module.finBasisOfFinrankEq _ _ (GaloisField.finrank q (tM_ne_zero i))

/-- The input of a label (as a field element). -/
noncomputable def sv (i k : ℕ) (y : ℕ → ZMod q) (P : (ZMod q)[X]) : Fld q i :=
  (bas q i).equivFun.symm (vinP q i P + vinS q i k y)

/-- Coordinates of the stored square. -/
noncomputable def crd (i k : ℕ) (y : ℕ → ZMod q) (P : (ZMod q)[X]) : Fin (tM i) → ZMod q :=
  (bas q i).equivFun (sv q i k y P ^ 2)

/-- The digit stored at offset `o` of the region of test `i`. -/
noncomputable def testDig (i k : ℕ) (y : ℕ → ZMod q) (n o : ℕ) : ℕ :=
  if h : o < tM i then (crd q i k y (lp q n) ⟨o, h⟩).val
  else if o < tM i + tPi i then PV q i n / q ^ (o - tM i) % q
  else cd q i k n / q ^ (o - tM i - tPi i) % q

/-- The digit of a window slot. -/
noncomputable def slotDig {k : ℕ} (ω : Om q k) (n c : ℕ) : ℕ :=
  if testOf k c < 3 then
    testDig q (act k (testOf k c)) k (shift q ω (testOf k c)) n (c - tA (act k (testOf k c)))
  else free q ω n c

/-- The digit at position `i` of the endpoints of label `n` at level `k`. -/
noncomputable def dig {k : ℕ} (ω : Om q k) (n i : ℕ) : ℕ :=
  if IsResv i then (if k ≤ i ∧ i < Hc k then resDigit 20000 ((i + 1) / 59998) (2 * k) else 0)
  else if bnd k ≤ i ∧ i < Hc k then slotDig q ω n (slotOf i) else 0

/-- The endpoint of sign `σ` of label `n` at level `k`. -/
noncomputable def pt {k : ℕ} (ω : Om q k) (n : ℕ) (σ : ℤ) : ℤ :=
  endpoint (9 * q) (Hc k) (lowPart (q : ℤ) (kap k) σ (tdig q n)) (dig q ω n)

/-- The primary row of label `n`: endpoints `pt (-1)` and `pt 1 = pt (-1) + n`. -/
noncomputable def row {k : ℕ} (ω : Om q k) (n : ℕ) : ℕ × ℤ := (n, pt q ω n (-1))

/-- The rows of a set of labels. -/
noncomputable def rowsOf {k : ℕ} (ω : Om q k) (R : Finset ℕ) : Finset (ℕ × ℤ) :=
  R.image (row q ω)

end FieldDefs

/-! ## Size of `q` -/

/-- `10^9`, kept opaque for `omega`. -/
irreducible_def Gq : ℕ := 10 ^ 9

section Basic

variable {q : ℕ} (hq : 2 ^ Gq ≤ q)
include hq

theorem two_pow_mul_le (a : ℕ) : 2 ^ (Gq * a) ≤ q ^ a := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hq a

theorem q_ge (c : ℕ) (hc : c ≤ Gq) : 2 ^ c ≤ q :=
  le_trans (Nat.pow_le_pow_right (by norm_num) hc) hq

theorem three_le_q : 3 ≤ q := le_trans (by norm_num) (q_ge hq 2 (by rw [Gq_def]; norm_num))

/-- Any power `2^x` is at most `q^{⌊x/Gq⌋+1}`. -/
theorem two_pow_le_q_pow (x : ℕ) : 2 ^ x ≤ q ^ (x / Gq + 1) :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (by rw [Gq_def]; omega)) (two_pow_mul_le hq _)

theorem nine_pow_le (k : ℕ) : (9 * q) ^ k ≤ q ^ (k + k / 1000000 + 1) := by
  have h1 : 9 ^ k ≤ q ^ (k / 1000000 + 1) := by
    calc 9 ^ k ≤ 16 ^ k := Nat.pow_le_pow_left (by norm_num) k
      _ = 2 ^ (4 * k) := by rw [pow_mul]; norm_num
      _ ≤ q ^ (4 * k / Gq + 1) := two_pow_le_q_pow hq _
      _ ≤ q ^ (k / 1000000 + 1) := Nat.pow_le_pow_right (by have := three_le_q hq; omega)
          (by rw [Gq_def]; omega)
  rw [mul_pow, show k + k / 1000000 + 1 = k / 1000000 + 1 + k by ring, pow_add]
  exact Nat.mul_le_mul_right _ h1

end Basic

section Prime

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

theorem q_odd : q % 2 = 1 := by
  by_contra h
  have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hqp.out.eq_one_or_self_of_dvd 2 h2 with h | h
  · omega
  · have := three_le_q hq; omega

theorem q_pos : 0 < q := by have := three_le_q hq; omega

theorem code_small : 8 * sidonCode 40000 40000 < 9 * q := by
  have h1 : 8 * sidonCode 40000 40000 < 2 ^ 51 := by unfold sidonCode; norm_num
  have h2 := q_ge hq 51 (by rw [Gq_def]; norm_num)
  omega

/-! ### Labels -/

theorem mem_Lab {k n : ℕ} (h : n ∈ Lab q k) :
    (9 * q) ^ (k - 1) < 2 * n ∧ 2 * n < (9 * q) ^ k ∧ n % q ^ eL k ≠ 0 := by
  unfold Lab levelSet at h
  simp only [mem_filter, mem_range] at h
  exact ⟨h.1.2.1, h.1.2.2, h.2⟩

theorem lab_pos {k n : ℕ} (h : n ∈ Lab q k) : 0 < n := by
  have := (mem_Lab hq h).1; omega

theorem lab_lt {k n : ℕ} (h : n ∈ Lab q k) : n < (9 * q) ^ k := by
  have := (mem_Lab hq h).2.1; omega

theorem lab_bound {k n : ℕ} (h : n ∈ Lab q k) : 2 * |(n : ℤ)| ≤ (q : ℤ) ^ kap k - 1 := by
  have h2 := (mem_Lab hq h).2.1
  have h3 := nine_pow_le hq k
  have h4 : q ^ (k + k / 1000000 + 1) < q ^ kap k :=
    Nat.pow_lt_pow_right (by have := three_le_q hq; omega) (by unfold kap; omega)
  have h5 : 2 * n + 1 ≤ q ^ kap k := by omega
  rw [abs_of_nonneg (by positivity)]
  have : ((2 * n + 1 : ℕ) : ℤ) ≤ ((q ^ kap k : ℕ) : ℤ) := by exact_mod_cast h5
  push_cast at this
  linarith

theorem tdig_zero_of_ge {k n : ℕ} (h : n ∈ Lab q k) {j : ℕ} (hj : kap k ≤ j) :
    tdig q n j = 0 :=
  tdig_eq_zero (three_le_q hq) (q_odd hq) (lab_bound hq h) hj

theorem digitValue_lab {k n : ℕ} (h : n ∈ Lab q k) :
    digitValue q (kap k) (tdig q n) = n :=
  digitValue_tdig (three_le_q hq) (q_odd hq) (lab_bound hq h)

theorem degree_lp_lt {k n : ℕ} (h : n ∈ Lab q k) : (lp q n).degree < kap k :=
  degree_poly_lt (three_le_q hq) (q_odd hq) (lab_bound hq h)

/-- The parity integer of a positive number is at most `3n`. -/
theorem parityValue_le (n K : ℕ) (hn : 0 < n) :
    0 ≤ parityValue q K (tdig q n) ∧ parityValue q K (tdig q n) ≤ 3 * n := by
  have hq3 := three_le_q hq
  have hodd := q_odd hq
  set J := Nat.log q (2 * n) + 1
  have hJ : 2 * n < q ^ J := Nat.lt_pow_succ_log_self (by omega) _
  have hJ' : q ^ (J - 1) ≤ 2 * n := by
    show q ^ (Nat.log q (2 * n) + 1 - 1) ≤ 2 * n
    rw [Nat.add_sub_cancel]; exact Nat.pow_log_le_self q (by omega)
  have hb : 2 * |(n : ℤ)| ≤ (q : ℤ) ^ J - 1 := by
    rw [abs_of_nonneg (by positivity)]
    have : ((2 * n + 1 : ℕ) : ℤ) ≤ ((q ^ J : ℕ) : ℤ) := by exact_mod_cast hJ
    push_cast at this; linarith
  have hz : ∀ j, J ≤ j → tdig q n j = 0 := fun j hj => tdig_eq_zero hq3 hodd hb hj
  have hpar : ∀ j, 0 ≤ par (tdig q n j) ∧ par (tdig q n j) ≤ 1 := by
    intro j; unfold par; constructor <;> omega
  have hq0 : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  have hnn : 0 ≤ parityValue q K (tdig q n) := by
    unfold parityValue
    exact sum_nonneg fun j _ => mul_nonneg (hpar j).1 (pow_nonneg hq0.le _)
  refine ⟨hnn, ?_⟩
  have hle : parityValue q K (tdig q n) ≤ ∑ j ∈ range J, (q : ℤ) ^ j := by
    unfold parityValue
    calc ∑ j ∈ range K, par (tdig q n j) * (q : ℤ) ^ j
        = ∑ j ∈ range (min K J), par (tdig q n j) * (q : ℤ) ^ j := by
          refine (sum_subset (range_subset_range.mpr (min_le_left _ _)) fun j hj hj' => ?_).symm
          simp only [mem_range, lt_min_iff, not_and, not_lt] at hj hj'
          rw [hz j (hj' hj)]; simp [par]
      _ ≤ ∑ j ∈ range (min K J), (q : ℤ) ^ j := sum_le_sum fun j _ => by
          have := (hpar j).2
          have h0 : (0 : ℤ) ≤ (q : ℤ) ^ j := pow_nonneg hq0.le _
          nlinarith
      _ ≤ ∑ j ∈ range J, (q : ℤ) ^ j :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (min_le_right _ _))
            fun j _ _ => pow_nonneg hq0.le _
  have hgeom : (∑ j ∈ range J, (q : ℤ) ^ j) * ((q : ℤ) - 1) = (q : ℤ) ^ J - 1 := geom_sum_mul _ _
  have hqJ : (q : ℤ) ^ J ≤ (q : ℤ) * (2 * n) := by
    have : q ^ J = q * q ^ (J - 1) := by
      rw [← pow_succ']; congr 1
    have h' : q ^ J ≤ q * (2 * n) := by rw [this]; exact Nat.mul_le_mul_left _ hJ'
    exact_mod_cast h'
  have hS0 : (0 : ℤ) ≤ ∑ j ∈ range J, (q : ℤ) ^ j := sum_nonneg fun j _ => pow_nonneg hq0.le _
  have hq3' : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  nlinarith

theorem lowPart_bound {k n : ℕ} (h : n ∈ Lab q k) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    |lowPart (q : ℤ) (kap k) σ (tdig q n)| ≤ 2 * (n : ℤ) := by
  have h2 := two_mul_lowPart (q : ℤ) (kap k) hσ (tdig q n)
  rw [digitValue_lab hq h] at h2
  obtain ⟨e0, e3⟩ := parityValue_le hq n (kap k) (lab_pos hq h)
  have hn : (0 : ℤ) ≤ n := by positivity
  rw [abs_le]
  rcases hσ with rfl | rfl <;> constructor <;> linarith

theorem lowPart_lt {k n : ℕ} (h : n ∈ Lab q k) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    |lowPart (q : ℤ) (kap k) σ (tdig q n)| < 2 * ((9 * q : ℕ) : ℤ) ^ k := by
  have h1 := lowPart_bound hq h hσ
  have h2 := (mem_Lab hq h).2.1
  have h3 : (2 * n : ℤ) < ((9 * q : ℕ) : ℤ) ^ k := by exact_mod_cast h2
  have h4 : (0 : ℤ) ≤ ((9 * q : ℕ) : ℤ) ^ k := by positivity
  linarith

/-! ### Digits -/

theorem testDig_lt (i k : ℕ) (y : ℕ → ZMod q) (n o : ℕ) : testDig q i k y n o < q := by
  have : NeZero q := ⟨by have := q_pos hq; omega⟩
  unfold testDig
  split_ifs
  · exact ZMod.val_lt _
  · exact Nat.mod_lt _ (q_pos hq)
  · exact Nat.mod_lt _ (q_pos hq)

theorem free_lt {k : ℕ} (ω : Om q k) (n c : ℕ) : free q ω n c < q := by
  unfold free; split_ifs
  · exact (ω _).isLt
  · exact q_pos hq

theorem slotDig_lt {k : ℕ} (ω : Om q k) (n c : ℕ) : slotDig q ω n c < q := by
  unfold slotDig; split_ifs
  · exact testDig_lt hq _ _ _ _ _
  · exact free_lt hq _ _ _

theorem dig_lt {k : ℕ} (ω : Om q k) (n i : ℕ) : 8 * dig q ω n i < 9 * q := by
  have hc := code_small hq
  unfold dig
  split_ifs
  · have h1 : resDigit 20000 ((i + 1) / 59998) (2 * k) ≤ sidonCode 40000 40000 := by
      unfold resDigit; split_ifs
      · exact le_trans (code_le (M := 20000) (by norm_num) _) (le_of_eq (by norm_num))
      · exact Nat.zero_le _
    omega
  · have := q_pos hq; omega
  · have := slotDig_lt hq ω n (slotOf i); omega
  · have := q_pos hq; omega

omit hq in
theorem dig_eq_zero_of_ge {k : ℕ} (ω : Om q k) (n : ℕ) {i : ℕ} (hi : Hc k ≤ i) :
    dig q ω n i = 0 := by
  unfold dig; split_ifs <;> first | rfl | omega

omit hq in
theorem dig_eq_zero_of_lt {k : ℕ} (hk : 100000 ≤ k) (ω : Om q k) (n : ℕ) {i : ℕ}
    (hi : i < bnd k) : dig q ω n i = 0 := by
  unfold dig
  split_ifs with h1 h2 h3
  · unfold resDigit blk
    rw [ite_eq_right_iff]
    unfold IsResv at h1; unfold bnd at hi
    intro he
    omega
  · rfl
  · unfold bnd at hi h3; omega
  · rfl

omit hq in
theorem dig_res {k : ℕ} (ω : Om q k) (n j : ℕ) (h1 : k ≤ resPos 20000 j)
    (h2 : resPos 20000 j < Hc k) : dig q ω n (resPos 20000 j) = resDigit 20000 j (2 * k) := by
  have hj : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    subst this; unfold resPos Hc at h1 h2; omega
  have hr := isResv_resPos j hj
  unfold dig
  simp only [hr, h1, h2, and_self, ite_true]
  rw [resPos_eq j hj]
  congr 1
  omega

theorem pt_isEnd {k : ℕ} (ω : Om q k) {n : ℕ} (hn : n ∈ Lab q k) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) : IsEnd (9 * q) 20000 (2 * k) (pt q ω n σ) := by
  have hk : 2 * k / 2 = k := by omega
  refine ⟨lowPart (q : ℤ) (kap k) σ (tdig q n), dig q ω n, ?_, ?_, dig_lt hq ω n, ?_, ?_⟩
  · rw [hk]; rfl
  · rw [hk]; exact lowPart_lt hq hn hσ
  · intro i hi; rw [hk] at hi; exact dig_eq_zero_of_ge ω n hi
  · intro j h1 h2; rw [hk] at h1 h2; exact dig_res ω n j h1 h2

theorem pt_one_sub {k : ℕ} (ω : Om q k) {n : ℕ} (hn : n ∈ Lab q k) :
    pt q ω n 1 = pt q ω n (-1) + n := by
  unfold pt endpoint
  have := lowPart_one_sub_lowPart_neg_one (q : ℤ) (kap k) (tdig q n)
  rw [digitValue_lab hq hn] at this
  linarith

theorem pt_pos {k : ℕ} (hk : 40001 ≤ k) (ω : Om q k) {n : ℕ} (hn : n ∈ Lab q k) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) : 0 < pt q ω n σ := by
  set j0 := blk 20000 (2 * k)
  have hk2 : 2 * k / 2 = k := by omega
  have hvis := Stages.vis_own (M := 20000) (by norm_num) (S := 2 * k) (by omega)
  rw [hk2] at hvis
  have hvis' : k + 2 ≤ resPos 20000 j0 := hvis
  have hj0 : j0 = k / 20000 := by
    show blk 20000 (2 * k) = k / 20000
    rw [blk_eq_div, hk2]
  have hlt : resPos 20000 j0 < Hc k := by
    have h1 : j0 * 20000 ≤ k := by rw [hj0]; exact Nat.div_mul_le_self k 20000
    have h2 := Hc_mono h1
    have h3 : 1 ≤ Hc (j0 * 20000) := by
      have : 1 ≤ j0 := by rw [hj0]; omega
      unfold Hc; omega
    unfold resPos; omega
  have hd : dig q ω n (resPos 20000 j0) = resDigit 20000 j0 (2 * k) :=
    dig_res ω n j0 (by omega) hlt
  have hcode : resDigit 20000 j0 (2 * k) = code 20000 (2 * k) := by
    simp [resDigit, j0]
  have h1 := one_le_code (M := 20000) (2 * k)
  have hL := lowPart_lt hq hn hσ
  set P := resPos 20000 j0
  set p : ℕ := 9 * q
  have hp : (1 : ℤ) < (p : ℤ) := by
    have := q_pos hq; exact_mod_cast (show 1 < 9 * q by omega)
  have hsum : (p : ℤ) ^ P ≤ ∑ i ∈ range (Hc k), (dig q ω n i : ℤ) * (p : ℤ) ^ i := by
    have hterm : (p : ℤ) ^ P ≤ (dig q ω n P : ℤ) * (p : ℤ) ^ P := by
      rw [hd, hcode]
      have : (1 : ℤ) ≤ (code 20000 (2 * k) : ℤ) := by exact_mod_cast h1
      have h0 : (0 : ℤ) ≤ (p : ℤ) ^ P := by positivity
      nlinarith
    refine le_trans hterm ?_
    exact single_le_sum (f := fun i => (dig q ω n i : ℤ) * (p : ℤ) ^ i)
      (fun i _ => by positivity) (mem_range.mpr hlt)
  have hpow : 2 * (p : ℤ) ^ k ≤ (p : ℤ) ^ P := by
    have h2 : (p : ℤ) ^ (k + 2) ≤ (p : ℤ) ^ P := pow_le_pow_right₀ hp.le (by omega)
    have h3 : (p : ℤ) ^ (k + 2) = (p : ℤ) ^ k * ((p : ℤ) * p) := by ring
    have h4 : (2 : ℤ) ≤ (p : ℤ) * p := by nlinarith
    have h5 : (0 : ℤ) ≤ (p : ℤ) ^ k := by positivity
    nlinarith
  unfold pt endpoint
  have := neg_abs_le (lowPart (q : ℤ) (kap k) σ (tdig q n))
  linarith

end Prime

/-! ## Slots of the test regions -/

theorem testOf_eq {k L : ℕ} (hk : k0s ≤ k) (hL : L < 3) {c : ℕ} (h1 : tA (act k L) ≤ c)
    (h2 : c < tA (act k L) + tS (act k L)) : testOf k c = L := by
  have hd := act_disjoint hk
  unfold testOf
  interval_cases L <;> split_ifs <;> omega

theorem testOf_le (k c : ℕ) : testOf k c ≤ 3 := by
  unfold testOf; split_ifs <;> omega

theorem testOf_lt_iff {k c : ℕ} : testOf k c < 3 ↔
    ∃ L < 3, tA (act k L) ≤ c ∧ c < tA (act k L) + tS (act k L) := by
  constructor
  · intro h
    unfold testOf at h
    split_ifs at h with a b c'
    · exact ⟨0, by norm_num, a⟩
    · exact ⟨1, by norm_num, b⟩
    · exact ⟨2, by norm_num, c'⟩
    · omega
  · rintro ⟨L, hL, h1, h2⟩
    unfold testOf
    split_ifs <;> first | omega | (interval_cases L <;> omega)

section SlotDigits

variable {q : ℕ} [Fact q.Prime]

theorem slotPos_mem_window {k c : ℕ} (h1 : lo k ≤ c) (h2 : c < hi k) :
    ¬ IsResv (slotPos c) ∧ bnd k ≤ slotPos c ∧ slotPos c < Hc k :=
  ⟨not_isResv_slotPos c, (mem_window.mp ⟨h1, h2⟩).1, (mem_window.mp ⟨h1, h2⟩).2⟩

theorem dig_slot {k : ℕ} (ω : Om q k) (n : ℕ) {c : ℕ} (h1 : lo k ≤ c) (h2 : c < hi k) :
    dig q ω n (slotPos c) = slotDig q ω n c := by
  obtain ⟨a, b, d⟩ := slotPos_mem_window h1 h2
  unfold dig
  simp only [a, b, d, and_self, ite_true, ite_false, slotOf_slotPos]

/-- The digit at offset `o` of the region of the active test of letter `L`. -/
theorem dig_test {k L : ℕ} (hk : k0s ≤ k) (hL : L < 3) (ω : Om q k) (n o : ℕ)
    (ho : o < tS (act k L)) :
    dig q ω n (slotPos (tA (act k L) + o)) = testDig q (act k L) k (shift q ω L) n o := by
  have hw := act_window hk hL
  rw [dig_slot ω n (by omega) (by omega)]
  unfold slotDig
  rw [testOf_eq hk hL (by omega) (by omega)]
  simp only [hL, ite_true, Nat.add_sub_cancel_left]

/-- The digit of a free slot. -/
theorem dig_free {k : ℕ} (ω : Om q k) (n : ℕ) {c : ℕ} (h1 : lo k ≤ c) (h2 : c < hi k)
    (hT : testOf k c = 3) : dig q ω n (slotPos c) = free q ω n c := by
  rw [dig_slot ω n h1 h2]
  unfold slotDig
  rw [hT]
  simp

end SlotDigits

end Erdos1194PerfectDifferences
