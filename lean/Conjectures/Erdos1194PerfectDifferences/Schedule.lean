import Conjectures.Erdos1194PerfectDifferences.Reduction

/-!
# Erdős #1194: the schedule of the primary construction

Integer versions of the parameters of codes.md §§2–3, for the block length `M = 20000`.

* Reserved positions are `59998 j - 1` (`resPos 20000 j`); the other positions are indexed
  by *slots* `c ↦ slotPos c`.
* Blocks of levels `[B_i, B_{i+1})` with `B_{i+1} = B_i + ⌊B_i/100⌋` (codes.md §2 uses
  `⌊1.01^i⌋`).  The test renewed at `B_i` has letter `i mod 3` (`A, B, C`) and lifetime
  `[B_i, B_{i+3})`.
* A test `i` has `tR i` ordinary rows (`⌊0.56 B_i⌋`, or `⌊0.53 B_i⌋` for `C`), a tag of
  length `tH i`, field dimension `tM i = tR i + tH i`, parity slots `tPi i`, identifier slots
  `tIo i`, and occupies the slots `[tA i, tA i + tS i)`, starting near `1.09 B_i`,
  `1.71 B_i`, `2.35 B_i`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace Erdos1194PerfectDifferences

/-! ## Reserved positions and slots -/

/-- Reserved positions (for `M = 20000`) above `0`. -/
def IsResv (i : ℕ) : Prop := (i + 1) % 59998 = 0

instance : DecidablePred IsResv := fun i => by unfold IsResv; infer_instance

theorem resPos_eq (j : ℕ) (hj : 1 ≤ j) : resPos 20000 j = 59998 * j - 1 := by
  unfold resPos Hc; omega

theorem isResv_resPos (j : ℕ) (hj : 1 ≤ j) : IsResv (resPos 20000 j) := by
  rw [resPos_eq j hj]; unfold IsResv
  rw [show 59998 * j - 1 + 1 = 59998 * j by omega]; simp

theorem exists_resPos_of_isResv {i : ℕ} (h : IsResv i) : ∃ j, 1 ≤ j ∧ resPos 20000 j = i := by
  unfold IsResv at h
  refine ⟨(i + 1) / 59998, by omega, ?_⟩
  rw [resPos_eq _ (by omega)]; omega

/-- The position of slot `c`. -/
def slotPos (c : ℕ) : ℕ := (c + 1) + (c + 1) / 59997

/-- The number of slots below position `i ≥ 1`. -/
def slotCnt (i : ℕ) : ℕ := i - 1 - i / 59998

/-- The slot of a non-reserved position `i ≥ 1`. -/
def slotOf (i : ℕ) : ℕ := i - (i + 1) / 59998 - 1

theorem slotPos_lt_iff {i c : ℕ} (hi : 1 ≤ i) : slotPos c < i ↔ c < slotCnt i := by
  unfold slotPos slotCnt; omega

theorem not_isResv_slotPos (c : ℕ) : ¬ IsResv (slotPos c) := by
  unfold slotPos IsResv; omega

theorem slotOf_slotPos (c : ℕ) : slotOf (slotPos c) = c := by
  unfold slotOf slotPos; omega

theorem slotPos_slotOf {i : ℕ} (hi : 1 ≤ i) (h : ¬ IsResv i) : slotPos (slotOf i) = i := by
  unfold slotOf slotPos; unfold IsResv at h; omega

theorem slotPos_strictMono : StrictMono slotPos := by
  intro a b h; unfold slotPos; omega

theorem slotPos_le_slotPos {a b : ℕ} (h : a ≤ b) : slotPos a ≤ slotPos b :=
  slotPos_strictMono.monotone h

theorem le_slotPos (c : ℕ) : c + 1 ≤ slotPos c := by unfold slotPos; omega

theorem slotPos_le (c : ℕ) : slotPos c ≤ c + 1 + (c + 1) / 59997 := le_refl _

/-! ## Levels, windows and digit lengths -/

/-- Start `b(k) ≈ 1.01k` of the high part of a primary endpoint. -/
def bnd (k : ℕ) : ℕ := k + k / 100 + 1

/-- Common digit length `κ(k)` of the base-`q` digit vectors at level `k`. -/
def kap (k : ℕ) : ℕ := k + k / 1000000 + 2

/-- The window of slots of a primary endpoint of level `k`: positions in `[b(k), H(k))`. -/
def lo (k : ℕ) : ℕ := slotCnt (bnd k)
def hi (k : ℕ) : ℕ := slotCnt (Hc k)

theorem mem_window {k c : ℕ} : (lo k ≤ c ∧ c < hi k) ↔ (bnd k ≤ slotPos c ∧ slotPos c < Hc k) := by
  have h1 : 1 ≤ bnd k := by unfold bnd; omega
  constructor
  · rintro ⟨a, b⟩
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc; exact absurd ((slotPos_lt_iff h1).mp hc) (by unfold lo at a; omega)
    · by_cases hk : 1 ≤ Hc k
      · exact (slotPos_lt_iff hk).mpr b
      · unfold hi slotCnt at b; omega
  · rintro ⟨a, b⟩
    have hk : 1 ≤ Hc k := by have := le_slotPos c; omega
    refine ⟨?_, (slotPos_lt_iff hk).mp b⟩
    by_contra hc; push Not at hc
    have := (slotPos_lt_iff h1).mpr hc; omega

/-! ## Blocks -/

def B0 : ℕ := 10 ^ 12

/-- Block boundaries `B_{i+1} = B_i + ⌊B_i/100⌋`. -/
def Bk : ℕ → ℕ
  | 0 => B0
  | i + 1 => Bk i + Bk i / 100

theorem Bk_succ (i : ℕ) : Bk (i + 1) = Bk i + Bk i / 100 := rfl

theorem B0_le_Bk (i : ℕ) : B0 ≤ Bk i := by
  induction i with
  | zero => exact le_refl _
  | succ i ih => rw [Bk_succ]; omega

theorem Bk_lt_succ (i : ℕ) : Bk i < Bk (i + 1) := by
  have := B0_le_Bk i; rw [Bk_succ]; unfold B0 at this; omega

theorem Bk_strictMono : StrictMono Bk := strictMono_nat_of_lt_succ Bk_lt_succ

theorem Bk_mono {i j : ℕ} (h : i ≤ j) : Bk i ≤ Bk j := Bk_strictMono.monotone h

theorem le_Bk (i : ℕ) : i ≤ Bk i := by
  induction i with
  | zero => unfold Bk B0; omega
  | succ i ih => have := Bk_lt_succ i; omega

theorem exists_block (k : ℕ) : ∃ j, k < Bk (j + 1) := ⟨k, by have := le_Bk (k + 1); omega⟩

/-- The block of a level: the least `j` with `k < B_{j+1}`. -/
noncomputable def blkOf (k : ℕ) : ℕ := Nat.find (exists_block k)

theorem lt_Bk_blkOf_succ (k : ℕ) : k < Bk (blkOf k + 1) := Nat.find_spec (exists_block k)

theorem Bk_blkOf_le {k : ℕ} (hk : B0 ≤ k) : Bk (blkOf k) ≤ k := by
  rcases Nat.eq_zero_or_pos (blkOf k) with h | h
  · rw [h]; exact hk
  · have := Nat.find_min (exists_block k) (show blkOf k - 1 < blkOf k by omega)
    rw [show blkOf k - 1 + 1 = blkOf k by omega] at this
    omega

theorem blkOf_eq {k j : ℕ} (h1 : Bk j ≤ k) (h2 : k < Bk (j + 1)) : blkOf k = j := by
  have a := lt_Bk_blkOf_succ k
  have b : blkOf k ≤ j := Nat.find_min' _ h2
  by_contra hne
  have : blkOf k + 1 ≤ j := by omega
  have := Bk_mono this
  omega

theorem blkOf_mono {k l : ℕ} (h : l ≤ k) : blkOf l ≤ blkOf k :=
  Nat.find_min' _ (lt_of_le_of_lt h (lt_Bk_blkOf_succ k))

/-! ## Tests -/

/-- Rows of the ordinary projection of test `i`. -/
def tR (i : ℕ) : ℕ := if i % 3 = 2 then 53 * Bk i / 100 else 56 * Bk i / 100

/-- Tag length. -/
def tH (i : ℕ) : ℕ := Nat.log 2 (Bk (i + 3)) + 2

/-- Field dimension. -/
def tM (i : ℕ) : ℕ := tR i + tH i

/-- Exponent of the identifier modulus `q^{tE i}`. -/
def tE (i : ℕ) : ℕ := Bk (i + 3) / 2100

/-- Parity slots. -/
def tPi (i : ℕ) : ℕ := kap (Bk (i + 3)) / 100000000 + 1

/-- Identifier slots. -/
def tIo (i : ℕ) : ℕ := 3 * tE i + Bk (i + 3) / 100000000 + 3

/-- Total slots of test `i`. -/
def tS (i : ℕ) : ℕ := tM i + tPi i + tIo i

/-- First slot of test `i`. -/
def tA (i : ℕ) : ℕ := (if i % 3 = 0 then 109 else if i % 3 = 1 then 171 else 235) * Bk i / 100

/-- The active test of letter `L < 3` at level `k`. -/
noncomputable def act (k L : ℕ) : ℕ := blkOf k - (blkOf k - L) % 3

/-- The first level at which all three tests are defined. -/
def k0s : ℕ := Bk 2

/-- `n · 10^7 ≤ 2^n` for `n ≥ 40`. -/
theorem mul_le_two_pow {n : ℕ} (hn : 40 ≤ n) : n * 10 ^ 7 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) * 10 ^ 7 ≤ 2 * (n * 10 ^ 7) := by
      have : 1 ≤ n := by omega
      nlinarith
    calc (n + 1) * 10 ^ 7 ≤ 2 * (n * 10 ^ 7) := h1
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

theorem log_two_le {x : ℕ} (hx : B0 ≤ x) : Nat.log 2 x + 2 ≤ x / 1000000 := by
  have hx0 : x ≠ 0 := by unfold B0 at hx; omega
  have hp := Nat.pow_log_le_self 2 hx0
  rcases le_or_gt 40 (Nat.log 2 x) with h | h
  · have := mul_le_two_pow h
    unfold B0 at hx; omega
  · unfold B0 at hx; omega

theorem tH_le (i : ℕ) : tH i ≤ Bk (i + 3) / 1000000 := log_two_le (B0_le_Bk _)

/-- Linear bounds for three consecutive steps. -/
theorem Bk_succ_bounds (i : ℕ) : 100 * Bk (i + 1) ≤ 101 * Bk i ∧ 101 * Bk i ≤ 100 * Bk (i + 1) + 100 := by
  rw [Bk_succ]; omega

theorem Bk_ratio (i d : ℕ) : 100 ^ d * Bk (i + d) ≤ 101 ^ d * Bk i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := (Bk_succ_bounds (i + d)).1
    rw [show i + (d + 1) = i + d + 1 by ring, pow_succ, pow_succ]
    calc 100 ^ d * 100 * Bk (i + d + 1) = 100 ^ d * (100 * Bk (i + d + 1)) := by ring
      _ ≤ 100 ^ d * (101 * Bk (i + d)) := Nat.mul_le_mul_left _ h
      _ = 101 * (100 ^ d * Bk (i + d)) := by ring
      _ ≤ 101 * (101 ^ d * Bk i) := Nat.mul_le_mul_left _ ih
      _ = 101 ^ d * 101 * Bk i := by ring

theorem Bk_three (i : ℕ) : 1000000 * Bk (i + 3) ≤ 1030301 * Bk i := by
  have := Bk_ratio i 3; norm_num at this; exact this

theorem Bk_two (i : ℕ) : 10000 * Bk (i + 2) ≤ 10201 * Bk i := by
  have := Bk_ratio i 2; norm_num at this; exact this

theorem tS_le (i : ℕ) : 10000 * tS i ≤ 10000 * tR i + 16 * Bk i := by
  have h1 := Bk_three i
  have h2 := tH_le i
  have h3 := B0_le_Bk i
  unfold tS tM tPi tIo tE kap; unfold B0 at h3
  omega

theorem tR_bounds (i : ℕ) : (i % 3 = 2 → 100 * tR i ≤ 53 * Bk i ∧ 53 * Bk i < 100 * tR i + 100) ∧
    (i % 3 ≠ 2 → 100 * tR i ≤ 56 * Bk i ∧ 56 * Bk i < 100 * tR i + 100) := by
  unfold tR; constructor <;> intro h <;> simp [h] <;> omega

theorem tA_bounds (i : ℕ) :
    (i % 3 = 0 → 100 * tA i ≤ 109 * Bk i ∧ 109 * Bk i < 100 * tA i + 100) ∧
    (i % 3 = 1 → 100 * tA i ≤ 171 * Bk i ∧ 171 * Bk i < 100 * tA i + 100) ∧
    (i % 3 = 2 → 100 * tA i ≤ 235 * Bk i ∧ 235 * Bk i < 100 * tA i + 100) := by
  unfold tA
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [h]; omega
  · simp [h]; omega
  · simp [show i % 3 ≠ 0 by omega, show i % 3 ≠ 1 by omega]; omega

theorem lo_le (k : ℕ) : lo k ≤ k + k / 100 := by unfold lo slotCnt bnd; omega

theorem hi_ge (k : ℕ) (hk : 1000 ≤ k) : 29999 * k ≤ 10000 * hi k + 10000 + 10000 * (k / 19999) + 30000 := by
  unfold hi slotCnt Hc; omega

section ActiveFacts

variable {k : ℕ} (hk : k0s ≤ k)
include hk

theorem two_le_blkOf : 2 ≤ blkOf k := by
  by_contra h; push Not at h
  have := lt_Bk_blkOf_succ k
  have := Bk_mono (show blkOf k + 1 ≤ 2 by omega)
  unfold k0s at hk; omega

theorem B0_le_of_k0s : B0 ≤ k := le_trans (B0_le_Bk 2) hk

theorem act_mod {L : ℕ} (hL : L < 3) : act k L % 3 = L := by
  have := two_le_blkOf hk; unfold act; omega

theorem act_range {L : ℕ} : blkOf k - 2 ≤ act k L ∧ act k L ≤ blkOf k := by
  have := two_le_blkOf hk; unfold act; omega

theorem act_inj {L L' : ℕ} (hL : L < 3) (hL' : L' < 3) (h : act k L = act k L') : L = L' := by
  have a := act_mod hk hL; have b := act_mod hk hL'; rw [h] at a; omega

theorem Bk_act_le {L : ℕ} : Bk (act k L) ≤ k :=
  le_trans (Bk_mono (act_range hk).2) (Bk_blkOf_le (B0_le_of_k0s hk))

theorem lt_Bk_act_add_three {L : ℕ} : k < Bk (act k L + 3) :=
  lt_of_lt_of_le (lt_Bk_blkOf_succ k) (Bk_mono (by have := (act_range hk (L := L)).1; omega))

/-- The facts about one block and its neighbours used by `omega`. -/
theorem block_facts : ∃ x, x = Bk (blkOf k - 2) ∧ B0 ≤ x ∧
    Bk (blkOf k - 1) = x + x / 100 ∧
    Bk (blkOf k) = Bk (blkOf k - 1) + Bk (blkOf k - 1) / 100 ∧
    Bk (blkOf k + 1) = Bk (blkOf k) + Bk (blkOf k) / 100 ∧
    Bk (blkOf k + 2) = Bk (blkOf k + 1) + Bk (blkOf k + 1) / 100 ∧
    Bk (blkOf k + 3) = Bk (blkOf k + 2) + Bk (blkOf k + 2) / 100 ∧
    Bk (blkOf k) ≤ k ∧ k < Bk (blkOf k + 1) := by
  have h2 := two_le_blkOf hk
  refine ⟨_, rfl, B0_le_Bk _, ?_, ?_, rfl, rfl, rfl, Bk_blkOf_le (B0_le_of_k0s hk),
    lt_Bk_blkOf_succ k⟩
  · rw [show blkOf k - 1 = blkOf k - 2 + 1 by omega]; rfl
  · rw [show blkOf k = blkOf k - 1 + 1 by omega]; rfl

theorem act_Bk_bounds {L : ℕ} : Bk (act k L) ≤ k ∧ 1000000 * k < 1030301 * Bk (act k L) := by
  refine ⟨Bk_act_le hk, ?_⟩
  have := lt_Bk_act_add_three hk (L := L)
  have := Bk_three (act k L)
  omega

theorem act_Bk_cmp {L L' : ℕ} : 10000 * Bk (act k L) ≤ 10201 * Bk (act k L') := by
  have a := act_range hk (L := L)
  have b := act_range hk (L := L')
  have h1 : Bk (act k L) ≤ Bk (blkOf k) := Bk_mono a.2
  have h2 : Bk (blkOf k - 2) ≤ Bk (act k L') := Bk_mono b.1
  have h3 := Bk_two (blkOf k - 2)
  rw [show blkOf k - 2 + 2 = blkOf k by have := two_le_blkOf hk; omega] at h3
  omega

/-- Every slot of an active test lies in the window. -/
theorem act_window {L : ℕ} (hL : L < 3) : lo k ≤ tA (act k L) ∧ tA (act k L) + tS (act k L) ≤ hi k := by
  have hb := act_Bk_bounds hk (L := L)
  have hS := tS_le (act k L)
  have hR := tR_bounds (act k L)
  have hA := tA_bounds (act k L)
  have hm := act_mod hk hL
  have h0 := B0_le_Bk (act k L)
  have hlo := lo_le k
  have hhi := hi_ge k (by unfold B0 at h0; omega)
  unfold B0 at h0
  constructor
  · interval_cases L
    · have := (hA.1 hm).2; omega
    · have := (hA.2.1 hm).2; omega
    · have := (hA.2.2 hm).2; omega
  · interval_cases L
    · have := (hA.1 hm).1; have := (hR.2 (by omega)).1; omega
    · have := (hA.2.1 hm).1; have := (hR.2 (by omega)).1; omega
    · have := (hA.2.2 hm).1; have := (hR.1 hm).1; omega

/-- The three active tests occupy disjoint slot ranges, in the order `A, B, C`. -/
theorem act_disjoint : tA (act k 0) + tS (act k 0) ≤ tA (act k 1) ∧
    tA (act k 1) + tS (act k 1) ≤ tA (act k 2) := by
  have c01 := act_Bk_cmp hk (L := 0) (L' := 1)
  have c12 := act_Bk_cmp hk (L := 1) (L' := 2)
  have m0 := act_mod hk (show 0 < 3 by norm_num)
  have m1 := act_mod hk (show 1 < 3 by norm_num)
  have m2 := act_mod hk (show 2 < 3 by norm_num)
  have s0 := tS_le (act k 0); have s1 := tS_le (act k 1)
  have r0 := (tR_bounds (act k 0)).2 (by omega)
  have r1 := (tR_bounds (act k 1)).2 (by omega)
  have a0 := (tA_bounds (act k 0)).1 m0
  have a1 := (tA_bounds (act k 1)).2.1 m1
  have a2 := (tA_bounds (act k 2)).2.2 m2
  have h1 := B0_le_Bk (act k 1); have h2 := B0_le_Bk (act k 2)
  unfold B0 at h1 h2
  constructor <;> omega

/-- The prefix property of the ordinary rows: `r_C ≤ r_A, r_B`. -/
theorem act_tR_C_le : tR (act k 2) ≤ tR (act k 0) ∧ tR (act k 2) ≤ tR (act k 1) := by
  have c0 := act_Bk_cmp hk (L := 2) (L' := 0)
  have c1 := act_Bk_cmp hk (L := 2) (L' := 1)
  have m0 := act_mod hk (show 0 < 3 by norm_num)
  have m1 := act_mod hk (show 1 < 3 by norm_num)
  have m2 := act_mod hk (show 2 < 3 by norm_num)
  have r0 := (tR_bounds (act k 0)).2 (by omega)
  have r1 := (tR_bounds (act k 1)).2 (by omega)
  have r2 := (tR_bounds (act k 2)).1 m2
  have h0 := B0_le_Bk (act k 0); have h1 := B0_le_Bk (act k 1)
  unfold B0 at h0 h1
  constructor <;> omega

/-- Joint injectivity budget: `κ(k) ≤ 2 r_C`. -/
theorem kap_le_two_tR_C : kap k ≤ 2 * tR (act k 2) := by
  have hb := act_Bk_bounds hk (L := 2)
  have m2 := act_mod hk (show 2 < 3 by norm_num)
  have r2 := (tR_bounds (act k 2)).1 m2
  have h0 := B0_le_Bk (act k 2)
  unfold kap; unfold B0 at h0
  omega

theorem tR_act_le {L : ℕ} : tR (act k L) ≤ k := by
  have hb := act_Bk_bounds hk (L := L)
  have r := tR_bounds (act k L)
  by_cases h : act k L % 3 = 2
  · have := (r.1 h).1; omega
  · have := (r.2 h).1; omega

end ActiveFacts

end Erdos1194PerfectDifferences
