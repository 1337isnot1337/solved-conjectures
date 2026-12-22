import Conjectures.Erdos1194PerfectDifferences.CloseLevels
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Erdős #1194: from the primary construction lemma to the perfect difference set

This file formalizes proof.md §2 (stage digits and separation), §4 (replacements) and §5
(selection and the endpoint bound).
-/

open Finset

namespace Erdos1194PerfectDifferences

/-! ## Parameters -/

/-- `H(k) = ⌊2.9999 k⌋`. -/
def Hc (k : ℕ) : ℕ := 29999 * k / 10000

theorem two_mul_le_Hc (k : ℕ) : 2 * k ≤ Hc k := by unfold Hc; omega
theorem Hc_le (k : ℕ) : Hc k ≤ 3 * k := by unfold Hc; omega
theorem Hc_add_le (a b : ℕ) : Hc (a + b) ≤ Hc a + 3 * b := by unfold Hc; omega
theorem Hc_succ (a : ℕ) : Hc a + 2 ≤ Hc (a + 1) := by unfold Hc; omega
theorem three_mul_le_Hc (k : ℕ) : 3 * k ≤ Hc k + k / 10000 + 1 := by unfold Hc; omega

theorem Hc_lt_of_lt {a b : ℕ} (h : a < b) : Hc a < Hc b := by unfold Hc; omega
theorem Hc_mono {a b : ℕ} (h : a ≤ b) : Hc a ≤ Hc b := by unfold Hc; omega

section Stage
variable (M : ℕ)

/-- Reserved digit position of block `j` of levels `[jM, (j+1)M)`: `H(jM) - 1`. -/
def resPos (j : ℕ) : ℕ := Hc (j * M) - 1

/-- Stage `s` has level `s / 2`, and is primary for `s` even and a replacement for `s` odd.
Its block is `s / (2M)` and its index within the block is `s % (2M) + 1 ∈ [1, 2M]`. -/
def blk (s : ℕ) : ℕ := s / (2 * M)

def idx (s : ℕ) : ℕ := s % (2 * M) + 1

/-- The Sidon code of the stage, written at the reserved position of its block. -/
def code (s : ℕ) : ℕ := sidonCode (2 * M) (idx M s)

/-- The digit that stage `s` writes at the reserved position of block `j`. -/
def resDigit (j s : ℕ) : ℕ := if j = blk M s then code M s else 0

/-- The identifier index seen at the reserved position of block `j` (zero for another block). -/
def rIdx (j s : ℕ) : ℕ := if j = blk M s then idx M s else 0

theorem resDigit_eq (j s : ℕ) : resDigit M j s = sidonCode (2 * M) (rIdx M j s) := by
  unfold resDigit rIdx code; split_ifs <;> simp [sidonCode]

theorem rIdx_le (hM : 0 < M) (j s : ℕ) : rIdx M j s ≤ 2 * M := by
  unfold rIdx idx; split_ifs
  · have := Nat.mod_lt s (show 0 < 2 * M by omega); omega
  · omega

theorem blk_eq_div (s : ℕ) : blk M s = s / 2 / M := by
  unfold blk; rw [Nat.div_div_eq_div_mul]

theorem idx_pos (s : ℕ) : 0 < idx M s := by unfold idx; omega

theorem eq_of_blk_idx {s t : ℕ} (h1 : blk M s = blk M t) (h2 : idx M s = idx M t) : s = t := by
  unfold blk at h1; unfold idx at h2
  rw [← Nat.div_add_mod s (2 * M), ← Nat.div_add_mod t (2 * M), h1]; omega

theorem resPos_strictMono (hM : 0 < M) {i j : ℕ} (h : i < j) : resPos M i < resPos M j := by
  unfold resPos
  have h1 : i * M < j * M := Nat.mul_lt_mul_of_pos_right h hM
  have h2 := Hc_lt_of_lt h1
  have h3 : 2 * (j * M) ≤ Hc (j * M) := two_mul_le_Hc _
  have h4 : 1 ≤ j * M := by
    have : 1 ≤ j := by omega
    calc 1 ≤ 1 * M := by omega
      _ ≤ j * M := Nat.mul_le_mul_right _ this
  omega

theorem resPos_injective (hM : 0 < M) : Function.Injective (resPos M) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (resPos_strictMono M hM hij).ne
  · exact hij
  · exact absurd h (resPos_strictMono M hM hij).ne'

end Stage

/-! ## Endpoints of a stage -/

/-- The two endpoints of a row `(n, x)` are `x` and `x + n`. -/
def ends (r : ℕ × ℤ) : Finset ℤ := {r.2, r.2 + (r.1 : ℤ)}

theorem mem_ends {r : ℕ × ℤ} {x : ℤ} : x ∈ ends r ↔ x = r.2 ∨ x = r.2 + (r.1 : ℤ) := by
  simp [ends]

/-- proof.md §2: an endpoint of stage `s` (level `k = s/2`) is a low part of absolute value
below `2p^k` plus digits in `[0, p/8)` at positions below `H(k)`, with the stage digits at
the reserved positions `k ≤ r_j < H(k)`. -/
def IsEnd (p M s : ℕ) (x : ℤ) : Prop :=
  ∃ (L : ℤ) (d : ℕ → ℕ), x = endpoint p (Hc (s / 2)) L d ∧ |L| < 2 * (p : ℤ) ^ (s / 2) ∧
    (∀ i, 8 * d i < p) ∧ (∀ i, Hc (s / 2) ≤ i → d i = 0) ∧
    ∀ j, s / 2 ≤ resPos M j → resPos M j < Hc (s / 2) → d (resPos M j) = resDigit M j s

section Digits
variable {p M : ℕ}

/-- The digit of an endpoint of stage `s` at a reserved position above its level. -/
theorem IsEnd.digit_at {s : ℕ} {d : ℕ → ℕ} (h0 : ∀ i, Hc (s / 2) ≤ i → d i = 0)
    (hres : ∀ j, s / 2 ≤ resPos M j → resPos M j < Hc (s / 2) → d (resPos M j) = resDigit M j s)
    (h1 : 1 ≤ s / 2) {j : ℕ} (hj : s / 2 ≤ resPos M j) : d (resPos M j) = resDigit M j s := by
  by_cases hlt : resPos M j < Hc (s / 2)
  · exact hres j hj hlt
  · rw [h0 _ (by omega)]
    unfold resDigit
    split_ifs with hb
    swap; · rfl
    exfalso
    rw [blk_eq_div] at hb
    have hjM : j * M ≤ s / 2 := by rw [hb]; exact Nat.div_mul_le_self _ _
    have := Hc_mono hjM
    unfold resPos at hj hlt
    omega

/-- proof.md §2: in an equality `x₁ + x₄ = x₂ + x₃` of endpoints of levels at most `K`, the
stage digits at a reserved position `≥ K + 2` balance. -/
theorem res_digit_balance (hp : 8 < p) {K j : ℕ} (hvis : K + 2 ≤ resPos M j)
    {s₁ s₂ s₃ s₄ : ℕ} (k₁ : s₁ / 2 ≤ K) (k₂ : s₂ / 2 ≤ K) (k₃ : s₃ / 2 ≤ K) (k₄ : s₄ / 2 ≤ K)
    (o₁ : 1 ≤ s₁ / 2) (o₂ : 1 ≤ s₂ / 2) (o₃ : 1 ≤ s₃ / 2) (o₄ : 1 ≤ s₄ / 2)
    {x₁ x₂ x₃ x₄ : ℤ} (e₁ : IsEnd p M s₁ x₁) (e₂ : IsEnd p M s₂ x₂) (e₃ : IsEnd p M s₃ x₃)
    (e₄ : IsEnd p M s₄ x₄) (h : x₁ + x₄ = x₂ + x₃) :
    resDigit M j s₁ + resDigit M j s₄ = resDigit M j s₂ + resDigit M j s₃ := by
  obtain ⟨L₁, d₁, rfl, hL₁, hd₁, z₁, r₁⟩ := e₁
  obtain ⟨L₂, d₂, rfl, hL₂, hd₂, z₂, r₂⟩ := e₂
  obtain ⟨L₃, d₃, rfl, hL₃, hd₃, z₃, r₃⟩ := e₃
  obtain ⟨L₄, d₄, rfl, hL₄, hd₄, z₄, r₄⟩ := e₄
  set HH := Hc K + resPos M j + 1
  have hH : ∀ s, s / 2 ≤ K → Hc (s / 2) ≤ HH := fun s hs => by
    have := Hc_mono hs; omega
  rw [← endpoint_extend p (hH _ k₁) L₁ d₁ z₁, ← endpoint_extend p (hH _ k₂) L₂ d₂ z₂,
    ← endpoint_extend p (hH _ k₃) L₃ d₃ z₃, ← endpoint_extend p (hH _ k₄) L₄ d₄ z₄] at h
  have hpK : ∀ s, s / 2 ≤ K → 2 * (p : ℤ) ^ (s / 2) ≤ 2 * (p : ℤ) ^ K := fun s hs => by
    have : (p : ℤ) ^ (s / 2) ≤ (p : ℤ) ^ K :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) hs
    linarith
  have key := four_endpoint_digits_eq p K HH hp L₁ L₂ L₃ L₄ d₁ d₂ d₃ d₄
    (lt_of_lt_of_le hL₁ (hpK _ k₁)) (lt_of_lt_of_le hL₂ (hpK _ k₂))
    (lt_of_lt_of_le hL₃ (hpK _ k₃)) (lt_of_lt_of_le hL₄ (hpK _ k₄)) hd₁ hd₂ hd₃ hd₄ h
    (resPos M j) hvis (by omega)
  rw [IsEnd.digit_at z₁ r₁ o₁ (by omega), IsEnd.digit_at z₂ r₂ o₂ (by omega),
    IsEnd.digit_at z₃ r₃ o₃ (by omega), IsEnd.digit_at z₄ r₄ o₄ (by omega)] at key
  exact key

theorem sidonCode_inj {J a b : ℕ} (ha : a ≤ J) (hb : b ≤ J)
    (h : sidonCode J a = sidonCode J b) : a = b := by
  have := sidonCode_add_eq_add (J := J) ha (Nat.zero_le J) hb (Nat.zero_le J)
    (by rw [h])
  omega

/-- The identifier indices at a visible reserved position match as unordered pairs. -/
theorem res_idx_match (hp : 8 < p) (hM : 0 < M) {K j : ℕ} (hvis : K + 2 ≤ resPos M j)
    {s₁ s₂ s₃ s₄ : ℕ} (k₁ : s₁ / 2 ≤ K) (k₂ : s₂ / 2 ≤ K) (k₃ : s₃ / 2 ≤ K) (k₄ : s₄ / 2 ≤ K)
    (o₁ : 1 ≤ s₁ / 2) (o₂ : 1 ≤ s₂ / 2) (o₃ : 1 ≤ s₃ / 2) (o₄ : 1 ≤ s₄ / 2)
    {x₁ x₂ x₃ x₄ : ℤ} (e₁ : IsEnd p M s₁ x₁) (e₂ : IsEnd p M s₂ x₂) (e₃ : IsEnd p M s₃ x₃)
    (e₄ : IsEnd p M s₄ x₄) (h : x₁ + x₄ = x₂ + x₃) :
    (rIdx M j s₁ = rIdx M j s₂ ∧ rIdx M j s₄ = rIdx M j s₃) ∨
      (rIdx M j s₁ = rIdx M j s₃ ∧ rIdx M j s₄ = rIdx M j s₂) := by
  have := res_digit_balance hp hvis k₁ k₂ k₃ k₄ o₁ o₂ o₃ o₄ e₁ e₂ e₃ e₄ h
  simp only [resDigit_eq] at this
  exact sidonCode_add_eq_add (rIdx_le M hM j _) (rIdx_le M hM j _) (rIdx_le M hM j _)
    (rIdx_le M hM j _) this

/-- Upper bound for an endpoint: `x < p^{H(k)}`. -/
theorem IsEnd.lt_pow (hp : 8 < p) {s : ℕ} {x : ℤ} (e : IsEnd p M s x) (h1 : 1 ≤ s / 2) :
    x < (p : ℤ) ^ Hc (s / 2) := by
  obtain ⟨L, d, rfl, hL, hd, -, -⟩ := e
  have hpZ : (8 : ℤ) < p := by exact_mod_cast hp
  have hS := four_mul_abs_sum_le (p : ℤ) (by linarith) (fun i => (d i : ℤ)) (fun i => by
    have := hd i
    have h0 : (0 : ℤ) ≤ d i := by positivity
    rw [abs_of_nonneg h0]; omega) (Hc (s / 2))
  have hk : s / 2 + 1 ≤ Hc (s / 2) := by have := two_mul_le_Hc (s / 2); omega
  have hpow : (p : ℤ) ^ (s / 2) * p ≤ (p : ℤ) ^ Hc (s / 2) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) hk
  have hpk : (0 : ℤ) < (p : ℤ) ^ (s / 2) := pow_pos (by linarith) _
  unfold endpoint
  have := le_abs_self (∑ i ∈ range (Hc (s / 2)), (d i : ℤ) * (p : ℤ) ^ i)
  have := le_abs_self L
  nlinarith

end Digits

/-! ## Selection (proof.md §5) -/

/-- All differences of two members of a finite set. -/
def diffSet (E : Finset ℤ) : Finset ℤ := (E ×ˢ E).image (fun q => q.1 - q.2)

theorem mem_diffSet {E : Finset ℤ} {v : ℤ} : v ∈ diffSet E ↔ ∃ a ∈ E, ∃ b ∈ E, a - b = v := by
  unfold diffSet
  simp only [mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, ⟨ha, hb⟩, h⟩

/-- Two endpoints of one row with a positive difference: the difference is the label. -/
theorem ends_sub_pos {r : ℕ × ℤ} {x x' : ℤ} (hx : x ∈ ends r) (hx' : x' ∈ ends r)
    (h : 0 < x - x') : x - x' = r.1 := by
  rw [mem_ends] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> omega

/-- A family of stages with rows `(n, x)` (endpoints `x` and `x + n`), indexed by `s ∈ ℕ`
(level `s/2`), with the properties of proof.md §§2–4 used by the final selection. -/
structure Stages (p M : ℕ) where
  rows : ℕ → Finset (ℕ × ℤ)
  K0 : ℕ
  hK0 : 2 * M + 1 ≤ K0
  low : ∀ s, ∀ r ∈ rows s, K0 ≤ s / 2
  isEnd : ∀ s, ∀ r ∈ rows s, ∀ x ∈ ends r, IsEnd p M s x
  pos : ∀ s, ∀ r ∈ rows s, ∀ x ∈ ends r, 0 < x
  lab_lt : ∀ s, ∀ r ∈ rows s, (r.1 : ℤ) < (p : ℤ) ^ (s / 2)
  lab_inj : ∀ s, ∀ r ∈ rows s, ∀ r' ∈ rows s, r.1 = r'.1 → r = r'
  cross_big : ∀ s, ∀ r ∈ rows s, ∀ r' ∈ rows s, r ≠ r' → ∀ x ∈ ends r, ∀ x' ∈ ends r',
    (p : ℤ) ^ (s / 2 + 10 * M) < |x - x'|
  cross_inj : ∀ s s', ∀ r₁ ∈ rows s, ∀ r₂ ∈ rows s, r₁ ≠ r₂ → ∀ r₃ ∈ rows s', ∀ r₄ ∈ rows s',
    r₃ ≠ r₄ → ∀ x₁ ∈ ends r₁, ∀ x₂ ∈ ends r₂, ∀ x₃ ∈ ends r₃, ∀ x₄ ∈ ends r₄,
    0 < x₁ - x₂ → x₁ - x₂ = x₃ - x₄ → s = s' ∧ x₁ = x₃ ∧ x₂ = x₄

namespace Stages

variable {p M : ℕ} (X : Stages p M)

/-- Endpoints selected in the stages before `s`: a row is kept exactly when its label is not
already a difference of earlier selected endpoints. -/
def before : ℕ → Finset ℤ
  | 0 => ∅
  | s + 1 => before s ∪
      ((X.rows s).filter (fun r => (r.1 : ℤ) ∉ diffSet (before s))).biUnion ends

/-- Endpoints selected in stage `s`. -/
def newEnds (s : ℕ) : Finset ℤ :=
  ((X.rows s).filter (fun r => (r.1 : ℤ) ∉ diffSet (X.before s))).biUnion ends

theorem before_succ (s : ℕ) : X.before (s + 1) = X.before s ∪ X.newEnds s := rfl

theorem mem_newEnds {s : ℕ} {x : ℤ} : x ∈ X.newEnds s ↔
    ∃ r ∈ X.rows s, (r.1 : ℤ) ∉ diffSet (X.before s) ∧ x ∈ ends r := by
  unfold newEnds; simp only [mem_biUnion, mem_filter]
  constructor
  · rintro ⟨r, ⟨h1, h2⟩, h3⟩; exact ⟨r, h1, h2, h3⟩
  · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, ⟨h1, h2⟩, h3⟩

theorem before_mono {s t : ℕ} (h : s ≤ t) : X.before s ⊆ X.before t := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (by rw [before_succ]; exact subset_union_left)

theorem mem_before {s : ℕ} {x : ℤ} (hx : x ∈ X.before s) :
    ∃ u < s, ∃ r ∈ X.rows u, x ∈ ends r := by
  induction s with
  | zero => simp [before] at hx
  | succ s ih =>
    rw [before_succ, mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨u, hu, r, hr, hxr⟩ := ih hx; exact ⟨u, by omega, r, hr, hxr⟩
    · obtain ⟨r, hr, -, hxr⟩ := X.mem_newEnds.mp hx; exact ⟨s, by omega, r, hr, hxr⟩

theorem level_pos {s : ℕ} {r : ℕ × ℤ} (hr : r ∈ X.rows s) : 1 ≤ s / 2 := by
  have := X.low s r hr; have := X.hK0; omega

/-- Visibility of the reserved digit of the block of a stage `u` whose endpoints exceed
`p^{K+10M}`. -/
theorem vis_of_big (hM : 0 < M) {u K : ℕ} (hK : K + 10 * M < Hc (u / 2)) :
    K + 2 ≤ resPos M (blk M u) := by
  rw [blk_eq_div]
  unfold resPos
  have h1 := Nat.div_add_mod (u / 2) M
  have h2 := Nat.mod_lt (u / 2) hM
  generalize u / 2 / M = q at h1 ⊢
  generalize u / 2 % M = rr at h1 h2
  have h3 := Hc_add_le (M * q) rr
  rw [h1] at h3
  rw [Nat.mul_comm q M]
  omega

/-- Visibility of the reserved digit of the stage's own block. -/
theorem vis_own (hM : 0 < M) {S : ℕ} (hS : 2 * M + 1 ≤ S / 2) :
    S / 2 + 2 ≤ resPos M (blk M S) := by
  rw [blk_eq_div]
  unfold resPos
  have h1 := Nat.div_add_mod (S / 2) M
  have h2 := Nat.mod_lt (S / 2) hM
  generalize S / 2 / M = q at h1 ⊢
  generalize S / 2 % M = rr at h1 h2
  have h3 := two_mul_le_Hc (M * q)
  rw [Nat.mul_comm q M]
  omega

/-- proof.md §5, the main case: a positive difference of two endpoints selected in stage `S`
is never a difference of two endpoints selected earlier. -/
theorem no_new_diff_pos (hp : 8 < p) (hM : 0 < M) {S : ℕ} {x x' e e' : ℤ}
    (hx : x ∈ X.newEnds S) (hx' : x' ∈ X.newEnds S) (he : e ∈ X.before S)
    (he' : e' ∈ X.before S) (hpos : 0 < x - x') (h : x - x' = e - e') : False := by
  obtain ⟨r, hr, hrn, hxr⟩ := X.mem_newEnds.mp hx
  obtain ⟨r', hr', -, hx'r⟩ := X.mem_newEnds.mp hx'
  by_cases hrr : r = r'
  · subst hrr
    apply hrn
    rw [mem_diffSet]
    exact ⟨e, he, e', he', by rw [← h, ends_sub_pos hxr hx'r hpos]⟩
  have hbig := X.cross_big S r hr r' hr' hrr x hxr x' hx'r
  rw [abs_of_pos hpos] at hbig
  obtain ⟨u, hu, re, hre, hee⟩ := X.mem_before he
  obtain ⟨u', hu', re', hre', hee'⟩ := X.mem_before he'
  have pe' := X.pos u' re' hre' e' hee'
  have hlt := (X.isEnd u re hre e hee).lt_pow hp (X.level_pos hre)
  have hexp : S / 2 + 10 * M < Hc (u / 2) := by
    have : (p : ℤ) ^ (S / 2 + 10 * M) < (p : ℤ) ^ Hc (u / 2) := by linarith
    exact (pow_lt_pow_iff_right₀ (by exact_mod_cast (show 1 < p by omega))).mp this
  have hvis := vis_of_big hM hexp
  have huS : u / 2 ≤ S / 2 := Nat.div_le_div_right hu.le
  have hu'S : u' / 2 ≤ S / 2 := Nat.div_le_div_right hu'.le
  have m := res_idx_match hp hM hvis le_rfl le_rfl huS hu'S
    (X.level_pos hr) (X.level_pos hr) (X.level_pos hre) (X.level_pos hre')
    (X.isEnd S r hr x hxr) (X.isEnd S r' hr' x' hx'r) (X.isEnd u re hre e hee)
    (X.isEnd u' re' hre' e' hee') (show x + e' = x' + e by linarith)
  have hι : rIdx M (blk M u) u' = rIdx M (blk M u) u := by
    rcases m with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · rw [h2, h1]
  have huu : u' = u := by
    have hu0 : rIdx M (blk M u) u = idx M u := by simp [rIdx]
    rw [hu0] at hι
    unfold rIdx at hι
    split_ifs at hι with hb
    · exact eq_of_blk_idx M hb.symm hι
    · exact absurd hι.symm (idx_pos M u).ne'
  subst huu
  by_cases hre2 : re = re'
  · subst hre2
    have h1 := ends_sub_pos hee hee' (by linarith)
    have h2 := X.lab_lt u' re hre
    have h3 : (p : ℤ) ^ (u' / 2) ≤ (p : ℤ) ^ (S / 2 + 10 * M) :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by omega)
    linarith
  · have := X.cross_inj S u' r hr r' hr' hrr re hre re' hre' hre2 x hxr x' hx'r e hee e' hee'
      hpos h
    omega

theorem no_new_diff (hp : 8 < p) (hM : 0 < M) {S : ℕ} {x x' e e' : ℤ}
    (hx : x ∈ X.newEnds S) (hx' : x' ∈ X.newEnds S) (he : e ∈ X.before S)
    (he' : e' ∈ X.before S) (h : x - x' = e - e') : x = x' := by
  rcases lt_trichotomy x x' with hlt | heq | hgt
  · exact absurd (X.no_new_diff_pos hp hM hx' hx he' he (by linarith) (by linarith)) id
  · exact heq
  · exact absurd (X.no_new_diff_pos hp hM hx hx' he he' (by linarith) h) id

/-- proof.md §5: differences within one stage are unique. -/
theorem same_stage_pos {S : ℕ} {a b c d : ℤ} (ha : a ∈ X.newEnds S) (hb : b ∈ X.newEnds S)
    (hc : c ∈ X.newEnds S) (hd : d ∈ X.newEnds S) (hpos : 0 < a - b) (h : a - b = c - d) :
    a = c ∧ b = d := by
  obtain ⟨ra, hra, -, hara⟩ := X.mem_newEnds.mp ha
  obtain ⟨rb, hrb, -, hbrb⟩ := X.mem_newEnds.mp hb
  obtain ⟨rc, hrc, -, hcrc⟩ := X.mem_newEnds.mp hc
  obtain ⟨rd, hrd, -, hdrd⟩ := X.mem_newEnds.mp hd
  have hpk : (p : ℤ) ^ (S / 2) ≤ (p : ℤ) ^ (S / 2 + 10 * M) :=
    pow_le_pow_right₀ (by
      have := X.lab_lt S ra hra
      have h0 : (0 : ℤ) ≤ (ra.1 : ℤ) := by positivity
      have : (0 : ℤ) < (p : ℤ) ^ (S / 2) := by linarith
      by_contra hp0
      have hp0' : p = 0 := by omega
      subst hp0'
      have : S / 2 ≠ 0 := by have := X.level_pos hra; omega
      simp [zero_pow this] at *) (by omega)
  by_cases hab : ra = rb
  · subst hab
    have e1 := ends_sub_pos hara hbrb hpos
    by_cases hcd : rc = rd
    · subst hcd
      have e2 := ends_sub_pos hcrc hdrd (by linarith)
      have hlab : ra.1 = rc.1 := by exact_mod_cast (show (ra.1 : ℤ) = rc.1 by linarith)
      have := X.lab_inj S ra hra rc hrc hlab
      subst this
      rw [mem_ends] at hara hbrb hcrc hdrd
      constructor <;> omega
    · have := X.cross_big S rc hrc rd hrd hcd c hcrc d hdrd
      have := X.lab_lt S ra hra
      rw [← h, abs_of_pos hpos] at *
      linarith
  · have hbig := X.cross_big S ra hra rb hrb hab a hara b hbrb
    rw [abs_of_pos hpos] at hbig
    by_cases hcd : rc = rd
    · subst hcd
      have e2 := ends_sub_pos hcrc hdrd (by linarith)
      have := X.lab_lt S rc hrc
      linarith
    · have := X.cross_inj S S ra hra rb hrb hab rc hrc rd hrd hcd a hara b hbrb c hcrc d hdrd
        hpos h
      exact this.2

theorem same_stage {S : ℕ} {a b c d : ℤ} (ha : a ∈ X.newEnds S) (hb : b ∈ X.newEnds S)
    (hc : c ∈ X.newEnds S) (hd : d ∈ X.newEnds S) (h : a - b = c - d) :
    (a = c ∧ b = d) ∨ (a = b ∧ c = d) := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have := X.same_stage_pos hb ha hd hc (by linarith) (by linarith)
    exact Or.inl ⟨this.2, this.1⟩
  · exact Or.inr ⟨heq, by linarith⟩
  · exact Or.inl (X.same_stage_pos ha hb hc hd (by linarith) h)

/-- A selected endpoint has a stage: the current stage exactly for new endpoints. -/
theorem stage_of_mem (S : ℕ) {y : ℤ} (hy : y ∈ X.before (S + 1)) :
    ∃ u, u ≤ S ∧ (y ∈ X.newEnds S → u = S) ∧ (y ∉ X.newEnds S → u < S) ∧ IsEnd p M u y ∧
      1 ≤ u / 2 := by
  by_cases hn : y ∈ X.newEnds S
  · obtain ⟨r, hr, -, hyr⟩ := X.mem_newEnds.mp hn
    exact ⟨S, le_rfl, fun _ => rfl, fun h => absurd hn h, X.isEnd S r hr y hyr, X.level_pos hr⟩
  · rw [before_succ, mem_union] at hy
    have hy' : y ∈ X.before S := hy.resolve_right hn
    obtain ⟨u, hu, r, hr, hyr⟩ := X.mem_before hy'
    exact ⟨u, hu.le, fun h => absurd h hn, fun _ => hu, X.isEnd u r hr y hyr, X.level_pos hr⟩

theorem rIdx_own_iff {S u : ℕ} (hu : u ≤ S) :
    rIdx M (blk M S) u = idx M S ↔ u = S := by
  constructor
  · intro h
    unfold rIdx at h
    split_ifs at h with hb
    · exact eq_of_blk_idx M hb.symm h
    · exact absurd h.symm (idx_pos M S).ne'
  · rintro rfl; simp [rIdx]

set_option linter.unusedSimpArgs false in
/-- proof.md §5: the selected endpoints of the stages before `s` form a Sidon set. -/
theorem sidon_before (hp : 8 < p) (hM : 0 < M) (s : ℕ) :
    ∀ a ∈ X.before s, ∀ b ∈ X.before s, ∀ c ∈ X.before s, ∀ d ∈ X.before s,
      a - b = c - d → (a = c ∧ b = d) ∨ (a = b ∧ c = d) := by
  induction s with
  | zero => intro a ha; simp [before] at ha
  | succ S ih =>
    intro a ha b hb c hc d hd h
    have old : ∀ {y : ℤ}, y ∈ X.before (S + 1) → y ∉ X.newEnds S → y ∈ X.before S :=
      fun hy hn => by rw [before_succ, mem_union] at hy; exact hy.resolve_right hn
    by_cases hany : a ∈ X.newEnds S ∨ b ∈ X.newEnds S ∨ c ∈ X.newEnds S ∨ d ∈ X.newEnds S
    · have hS : 2 * M + 1 ≤ S / 2 := by
        have : ∃ y, y ∈ X.newEnds S := by
          rcases hany with h | h | h | h <;> exact ⟨_, h⟩
        obtain ⟨y, hy⟩ := this
        obtain ⟨r, hr, -, -⟩ := X.mem_newEnds.mp hy
        have := X.low S r hr; have := X.hK0; omega
      obtain ⟨ua, hua, na1, na2, ea, oa⟩ := X.stage_of_mem S ha
      obtain ⟨ub, hub, nb1, nb2, eb, ob⟩ := X.stage_of_mem S hb
      obtain ⟨uc, huc, nc1, nc2, ec, oc⟩ := X.stage_of_mem S hc
      obtain ⟨ud, hud, nd1, nd2, ed, od⟩ := X.stage_of_mem S hd
      have m := res_idx_match hp hM (vis_own hM hS) (Nat.div_le_div_right hua)
        (Nat.div_le_div_right hub) (Nat.div_le_div_right huc) (Nat.div_le_div_right hud)
        oa ob oc od ea eb ec ed (show a + d = b + c by linarith)
      have key : ∀ {y : ℤ} {u : ℕ}, u ≤ S → (y ∈ X.newEnds S → u = S) →
          (y ∉ X.newEnds S → u < S) → (rIdx M (blk M S) u = idx M S ↔ y ∈ X.newEnds S) :=
        fun {y u} hu h1 h2 => by
          rw [rIdx_own_iff hu]
          constructor
          · intro hus; by_contra hn; have := h2 hn; omega
          · exact h1
      have ka := key hua na1 na2
      have kb := key hub nb1 nb2
      have kc := key huc nc1 nc2
      have kd := key hud nd1 nd2
      have hpat : ((a ∈ X.newEnds S ↔ b ∈ X.newEnds S) ∧ (d ∈ X.newEnds S ↔ c ∈ X.newEnds S)) ∨
          ((a ∈ X.newEnds S ↔ c ∈ X.newEnds S) ∧ (d ∈ X.newEnds S ↔ b ∈ X.newEnds S)) := by
        rcases m with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [← ka, ← kb, ← kc, ← kd, h1, h2]; simp
        · right; rw [← ka, ← kb, ← kc, ← kd, h1, h2]; simp
      by_cases Na : a ∈ X.newEnds S <;> by_cases Nb : b ∈ X.newEnds S <;>
        by_cases Nc : c ∈ X.newEnds S <;> by_cases Nd : d ∈ X.newEnds S <;>
        simp only [Na, Nb, Nc, Nd, iff_true, iff_false, true_iff, false_iff, not_true,
          not_false_eq_true, and_true, and_false, true_and, false_and, or_false,
          false_or] at hpat
      -- all new
      · exact X.same_stage Na Nb Nc Nd h
      -- a, b new; c, d old
      · have := X.no_new_diff hp hM Na Nb (old hc Nc) (old hd Nd) h
        exact Or.inr ⟨this, by linarith⟩
      -- a, c new; b, d old
      · have := X.no_new_diff hp hM Na Nc (old hb Nb) (old hd Nd) (by linarith)
        exact Or.inl ⟨this, by linarith⟩
      -- b, d new; a, c old
      · have := X.no_new_diff hp hM Nd Nb (old hc Nc) (old ha Na) (by linarith)
        exact Or.inl ⟨by linarith, this.symm⟩
      -- c, d new; a, b old
      · have := X.no_new_diff hp hM Nc Nd (old ha Na) (old hb Nb) (by linarith)
        exact Or.inr ⟨by linarith, this⟩
      -- none new
      · exact absurd hany (by simp [Na, Nb, Nc, Nd])
    · simp only [not_or] at hany
      exact ih a (old ha hany.1) b (old hb hany.2.1) c (old hc hany.2.2.1) d (old hd hany.2.2.2) h

/-- The selected set. -/
def selSet : Set ℤ := {y | ∃ s, y ∈ X.before s}

theorem rep_before {s : ℕ} {r : ℕ × ℤ} (hr : r ∈ X.rows s) :
    ∃ a ∈ X.before (s + 1), ∃ b ∈ X.before (s + 1), a - b = r.1 := by
  by_cases h : (r.1 : ℤ) ∈ diffSet (X.before s)
  · obtain ⟨a, ha, b, hb, hab⟩ := mem_diffSet.mp h
    exact ⟨a, X.before_mono (Nat.le_succ s) ha, b, X.before_mono (Nat.le_succ s) hb, hab⟩
  · refine ⟨r.2 + r.1, ?_, r.2, ?_, by ring⟩ <;>
    · rw [before_succ, mem_union]; right
      exact X.mem_newEnds.mpr ⟨r, hr, h, by simp [ends]⟩

/-- proof.md §5: the selected set is a Sidon set of positive integers containing a
representation of every row label; the larger endpoint of a label of stage `s` is below
`p^{H(s/2)}`. -/
theorem perfect (hp : 8 < p) (hM : 0 < M) :
    (∀ a ∈ X.selSet, 0 < a) ∧
    (∀ a ∈ X.selSet, ∀ b ∈ X.selSet, ∀ c ∈ X.selSet, ∀ d ∈ X.selSet,
      a - b = c - d → (a = c ∧ b = d) ∨ (a = b ∧ c = d)) ∧
    (∀ s, ∀ r ∈ X.rows s, ∃ a ∈ X.selSet, ∃ b ∈ X.selSet, a - b = r.1) ∧
    (∀ s, ∀ r ∈ X.rows s, 0 < r.1 → ∀ a ∈ X.selSet, ∀ b ∈ X.selSet, a - b = r.1 →
      a < (p : ℤ) ^ Hc (s / 2)) := by
  have sid : ∀ a ∈ X.selSet, ∀ b ∈ X.selSet, ∀ c ∈ X.selSet, ∀ d ∈ X.selSet,
      a - b = c - d → (a = c ∧ b = d) ∨ (a = b ∧ c = d) := by
    rintro a ⟨sa, ha⟩ b ⟨sb, hb⟩ c ⟨sc, hc⟩ d ⟨sd, hd⟩ h
    set t := sa + sb + sc + sd
    exact X.sidon_before hp hM t a (X.before_mono (by omega) ha) b
      (X.before_mono (by omega) hb) c (X.before_mono (by omega) hc) d
      (X.before_mono (by omega) hd) h
  refine ⟨?_, sid, ?_, ?_⟩
  · rintro a ⟨s, ha⟩
    obtain ⟨u, -, r, hr, har⟩ := X.mem_before ha
    exact X.pos u r hr a har
  · intro s r hr
    obtain ⟨a, ha, b, hb, hab⟩ := X.rep_before hr
    exact ⟨a, ⟨_, ha⟩, b, ⟨_, hb⟩, hab⟩
  · intro s r hr hn a ha b hb hab
    obtain ⟨a', ha', b', hb', hab'⟩ := X.rep_before hr
    have := sid a ha b hb a' ⟨_, ha'⟩ b' ⟨_, hb'⟩ (by rw [hab, hab'])
    have haa : a = a' := by
      rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exfalso; rw [h1, sub_self] at hab; exact absurd hab (by exact_mod_cast hn.ne)
    subst haa
    obtain ⟨u, hu, ru, hru, haru⟩ := X.mem_before ha'
    have h1 := (X.isEnd u ru hru a haru).lt_pow hp (X.level_pos hru)
    have h2 : (p : ℤ) ^ Hc (u / 2) ≤ (p : ℤ) ^ Hc (s / 2) :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega))
        (Hc_mono (Nat.div_le_div_right (by omega)))
    linarith

end Stages

/-! ## Replacement rows (proof.md §4): one greedy step -/

/-- Positive differences of endpoints of two different rows (the cross differences). -/
def crossSet (R : Finset (ℕ × ℤ)) : Finset ℤ :=
  (((R ×ˢ R).filter (fun q => q.1 ≠ q.2)).biUnion
    (fun q => (ends q.1 ×ˢ ends q.2).image (fun z => z.1 - z.2))).filter (fun v => 0 < v)

theorem mem_crossSet {R : Finset (ℕ × ℤ)} {v : ℤ} : v ∈ crossSet R ↔
    0 < v ∧ ∃ r ∈ R, ∃ r' ∈ R, r ≠ r' ∧ ∃ x ∈ ends r, ∃ x' ∈ ends r', x - x' = v := by
  unfold crossSet
  simp only [mem_filter, mem_biUnion, mem_product, mem_image]
  constructor
  · rintro ⟨⟨q, ⟨⟨hq1, hq2⟩, hne⟩, z, ⟨hz1, hz2⟩, hv⟩, hpos⟩
    exact ⟨hpos, q.1, hq1, q.2, hq2, hne, z.1, hz1, z.2, hz2, hv⟩
  · rintro ⟨hpos, r, hr, r', hr', hne, x, hx, x', hx', hv⟩
    exact ⟨⟨(r, r'), ⟨⟨hr, hr'⟩, hne⟩, (x, x'), ⟨hx, hx'⟩, hv⟩, hpos⟩

theorem card_ends_le (r : ℕ × ℤ) : (ends r).card ≤ 2 := by
  unfold ends; exact card_insert_le _ _ |>.trans (by simp)

theorem card_crossSet_le (R : Finset (ℕ × ℤ)) : (crossSet R).card ≤ 4 * R.card ^ 2 := by
  unfold crossSet
  refine (card_filter_le _ _).trans ?_
  refine (card_biUnion_le).trans ?_
  calc ∑ q ∈ (R ×ˢ R).filter (fun q => q.1 ≠ q.2),
        ((ends q.1 ×ˢ ends q.2).image (fun z => z.1 - z.2)).card
      ≤ ∑ _q ∈ (R ×ˢ R).filter (fun q => q.1 ≠ q.2), 4 := by
        apply sum_le_sum; intro q _
        refine card_image_le.trans ?_
        rw [card_product]
        have := card_ends_le q.1; have := card_ends_le q.2
        nlinarith
    _ ≤ ∑ _q ∈ R ×ˢ R, 4 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)
    _ = 4 * R.card ^ 2 := by rw [sum_const, card_product, smul_eq_mul]; ring

/-- All endpoints of a family of rows. -/
def allEnds (R : Finset (ℕ × ℤ)) : Finset ℤ := R.biUnion ends

theorem card_allEnds_le (R : Finset (ℕ × ℤ)) : (allEnds R).card ≤ 2 * R.card := by
  unfold allEnds
  refine card_biUnion_le.trans ?_
  calc ∑ r ∈ R, (ends r).card ≤ ∑ _r ∈ R, 2 := sum_le_sum fun r _ => card_ends_le r
    _ = 2 * R.card := by rw [sum_const, smul_eq_mul]; ring

theorem mem_allEnds {R : Finset (ℕ × ℤ)} {x : ℤ} : x ∈ allEnds R ↔ ∃ r ∈ R, x ∈ ends r := by
  unfold allEnds; simp

/-- The properties of the rows of one stage, as required by `Stages`. -/
structure StageOK (p M s : ℕ) (R : Finset (ℕ × ℤ)) : Prop where
  isEnd : ∀ r ∈ R, ∀ x ∈ ends r, IsEnd p M s x
  pos : ∀ r ∈ R, ∀ x ∈ ends r, 0 < x
  lab_pos : ∀ r ∈ R, 0 < r.1
  lab_lt : ∀ r ∈ R, (r.1 : ℤ) < (p : ℤ) ^ (s / 2)
  lab_inj : ∀ r ∈ R, ∀ r' ∈ R, r.1 = r'.1 → r = r'
  cross_big : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∀ x ∈ ends r, ∀ x' ∈ ends r',
    (p : ℤ) ^ (s / 2 + 10 * M) < |x - x'|
  cross_inj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ∀ r₃ ∈ R, ∀ r₄ ∈ R, r₃ ≠ r₄ →
    ∀ x₁ ∈ ends r₁, ∀ x₂ ∈ ends r₂, ∀ x₃ ∈ ends r₃, ∀ x₄ ∈ ends r₄,
    0 < x₁ - x₂ → x₁ - x₂ = x₃ - x₄ → x₁ = x₃ ∧ x₂ = x₄

theorem StageOK.empty (p M s : ℕ) : StageOK p M s ∅ := by
  constructor <;> simp

section Step
variable {p M s : ℕ}

/-- No two endpoints of the earlier rows differ by a new label. -/
theorem StageOK.sub_ne_label {R : Finset (ℕ × ℤ)} (hR : StageOK p M s R) {n : ℕ}
    (hn0 : 0 < n) (hnl : (n : ℤ) < (p : ℤ) ^ (s / 2)) (hnR : ∀ r ∈ R, r.1 ≠ n)
    {x x' : ℤ} (hx : x ∈ allEnds R) (hx' : x' ∈ allEnds R) : x - x' ≠ n := by
  intro h
  obtain ⟨r, hr, hxr⟩ := mem_allEnds.mp hx
  obtain ⟨r', hr', hx'r⟩ := mem_allEnds.mp hx'
  by_cases hrr : r = r'
  · subst hrr
    have := ends_sub_pos hxr hx'r (by rw [h]; exact_mod_cast hn0)
    exact hnR r hr (by exact_mod_cast (show (r.1 : ℤ) = n by rw [← this, h]))
  · have h1 := hR.cross_big r hr r' hr' hrr x hxr x' hx'r
    rw [h, abs_of_pos (by exact_mod_cast hn0)] at h1
    have h2 : (p : ℤ) ^ (s / 2) ≤ (p : ℤ) ^ (s / 2 + 10 * M) := by
      apply pow_le_pow_right₀ _ (by omega)
      by_contra hp
      have hp0 : p = 0 := by omega
      subst hp0
      rcases Nat.eq_zero_or_pos (s / 2) with h0 | h0
      · rw [h0, pow_zero] at hnl
        have : (1 : ℤ) ≤ n := by exact_mod_cast hn0
        linarith
      · rw [Nat.cast_zero, zero_pow (by omega)] at hnl
        have : (0 : ℤ) ≤ n := by positivity
        linarith
    linarith

/-- Two different endpoints of the new row differ by `±n`. -/
theorem ends_new_sub {n : ℕ} {y ν ν' : ℤ} (hν : ν ∈ ends (n, y)) (hν' : ν' ∈ ends (n, y))
    (hne : ν ≠ ν') : ν - ν' = n ∨ ν' - ν = n := by
  rw [mem_ends] at hν hν'
  simp only at hν hν'
  rcases hν with rfl | rfl <;> rcases hν' with rfl | rfl
  · exact absurd rfl hne
  · right; ring
  · left; ring
  · exact absurd rfl hne

/-- proof.md §4, one greedy step: a new row `(n, y)` whose endpoints avoid the listed
coincidences keeps the stage properties and the avoidance of the forbidden values. -/
theorem StageOK.insert_row {R : Finset (ℕ × ℤ)} (hR : StageOK p M s R) {F : Finset ℤ}
    (hF : ∀ v ∈ crossSet R, v ∉ F) {n : ℕ} {y : ℤ} (hn0 : 0 < n)
    (hnl : (n : ℤ) < (p : ℤ) ^ (s / 2)) (hnR : ∀ r ∈ R, r.1 ≠ n)
    (hyE : ∀ ν ∈ ends (n, y), IsEnd p M s ν) (hyp : ∀ ν ∈ ends (n, y), 0 < ν)
    (ha : ∀ ν ∈ ends (n, y), ∀ x ∈ allEnds R, (p : ℤ) ^ (s / 2 + 10 * M) < |ν - x|)
    (hb : ∀ ν ∈ ends (n, y), ∀ x ∈ allEnds R, ∀ f, (f ∈ F ∨ f ∈ crossSet R) →
      ν - x ≠ f ∧ x - ν ≠ f)
    (hc : ∀ ν ∈ ends (n, y), ∀ ν' ∈ ends (n, y), ∀ x ∈ allEnds R, ∀ x' ∈ allEnds R,
      ν + ν' ≠ x + x') :
    StageOK p M s (insert (n, y) R) ∧ ∀ v ∈ crossSet (insert (n, y) R), v ∉ F := by
  have hnew : (n, y) ∉ R := fun h => hnR _ h rfl
  have cls : ∀ r ∈ insert (n, y) R, ∀ x ∈ ends r,
      (r = (n, y) ∧ x ∈ ends (n, y)) ∨ (r ∈ R ∧ r ≠ (n, y) ∧ x ∈ allEnds R) := by
    intro r hr x hx
    rcases mem_insert.mp hr with rfl | hr
    · exact Or.inl ⟨rfl, hx⟩
    · exact Or.inr ⟨hr, fun h => hnew (h ▸ hr), mem_allEnds.mpr ⟨r, hr, hx⟩⟩
  have noN : ∀ ν ∈ ends (n, y), ∀ ν' ∈ ends (n, y), ∀ x ∈ allEnds R, ∀ x' ∈ allEnds R,
      ν - x = ν' - x' → ν = ν' := by
    intro ν hν ν' hν' x hx x' hx' h
    by_contra hne
    rcases ends_new_sub hν hν' hne with h1 | h1
    · exact hR.sub_ne_label hn0 hnl hnR hx hx' (by linarith)
    · exact hR.sub_ne_label hn0 hnl hnR hx' hx (by linarith)
  have oldF : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ∀ x₁ ∈ ends r₁, ∀ x₂ ∈ ends r₂,
      0 < x₁ - x₂ → x₁ - x₂ ∈ crossSet R := fun r₁ h₁ r₂ h₂ hne x₁ hx₁ x₂ hx₂ hpos =>
    mem_crossSet.mpr ⟨hpos, r₁, h₁, r₂, h₂, hne, x₁, hx₁, x₂, hx₂, rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr x hx
    rcases cls r hr x hx with ⟨rfl, h⟩ | ⟨hr', -, -⟩
    · exact hyE x h
    · exact hR.isEnd r hr' x hx
  · intro r hr x hx
    rcases cls r hr x hx with ⟨rfl, h⟩ | ⟨hr', -, -⟩
    · exact hyp x h
    · exact hR.pos r hr' x hx
  · intro r hr
    rcases mem_insert.mp hr with rfl | hr'
    · exact hn0
    · exact hR.lab_pos r hr'
  · intro r hr
    rcases mem_insert.mp hr with rfl | hr'
    · exact hnl
    · exact hR.lab_lt r hr'
  · intro r hr r' hr' h
    rcases mem_insert.mp hr with rfl | hr1 <;> rcases mem_insert.mp hr' with rfl | hr2
    · rfl
    · exact absurd h.symm (hnR _ hr2)
    · exact absurd h (hnR _ hr1)
    · exact hR.lab_inj r hr1 r' hr2 h
  · intro r hr r' hr' hne x hx x' hx'
    rcases cls r hr x hx with ⟨rfl, h1⟩ | ⟨h1, -, h1'⟩ <;>
      rcases cls r' hr' x' hx' with ⟨rfl, h2⟩ | ⟨h2, -, h2'⟩
    · exact absurd rfl hne
    · exact ha x h1 x' h2'
    · rw [abs_sub_comm]; exact ha x' h2 x h1'
    · exact hR.cross_big r h1 r' h2 hne x hx x' hx'
  · intro r₁ hr₁ r₂ hr₂ h12 r₃ hr₃ r₄ hr₄ h34 x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hpos h
    rcases cls r₁ hr₁ x₁ hx₁ with ⟨rfl, n1⟩ | ⟨o1, d1, e1⟩ <;>
    rcases cls r₂ hr₂ x₂ hx₂ with ⟨rfl, n2⟩ | ⟨o2, d2, e2⟩ <;>
    rcases cls r₃ hr₃ x₃ hx₃ with ⟨rfl, n3⟩ | ⟨o3, d3, e3⟩ <;>
    rcases cls r₄ hr₄ x₄ hx₄ with ⟨rfl, n4⟩ | ⟨o4, d4, e4⟩
    all_goals try (first | exact absurd rfl h12 | exact absurd rfl h34)
    -- r₁ new, r₃ new
    · have := noN x₁ n1 x₃ n3 x₂ e2 x₄ e4 h
      subst this; exact ⟨rfl, by linarith⟩
    -- r₁ new, r₄ new
    · exact absurd (show x₁ + x₄ = x₂ + x₃ by linarith) (hc x₁ n1 x₄ n4 x₂ e2 x₃ e3)
    -- r₁ new, r₃ r₄ old
    · exact absurd h ((hb x₁ n1 x₂ e2 _ (Or.inr (oldF r₃ o3 r₄ o4 h34 x₃ hx₃ x₄ hx₄
        (by linarith)))).1)
    -- r₂ new, r₃ new
    · exact absurd (show x₂ + x₃ = x₁ + x₄ by linarith) (hc x₂ n2 x₃ n3 x₁ e1 x₄ e4)
    -- r₂ new, r₄ new
    · have := noN x₄ n4 x₂ n2 x₃ e3 x₁ e1 (by linarith)
      subst this; exact ⟨by linarith, rfl⟩
    -- r₂ new, r₃ r₄ old
    · exact absurd h ((hb x₂ n2 x₁ e1 _ (Or.inr (oldF r₃ o3 r₄ o4 h34 x₃ hx₃ x₄ hx₄
        (by linarith)))).2)
    -- r₁ r₂ old, r₃ new
    · exact absurd h.symm ((hb x₃ n3 x₄ e4 _ (Or.inr (oldF r₁ o1 r₂ o2 h12 x₁ hx₁ x₂ hx₂
        hpos))).1)
    -- r₁ r₂ old, r₄ new
    · exact absurd h.symm ((hb x₄ n4 x₃ e3 _ (Or.inr (oldF r₁ o1 r₂ o2 h12 x₁ hx₁ x₂ hx₂
        hpos))).2)
    -- all old
    · exact hR.cross_inj r₁ o1 r₂ o2 h12 r₃ o3 r₄ o4 h34 x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hpos h
  · intro v hv hvF
    obtain ⟨hpos, r, hr, r', hr', hne, x, hx, x', hx', rfl⟩ := mem_crossSet.mp hv
    rcases cls r hr x hx with ⟨rfl, h1⟩ | ⟨h1, -, h1'⟩ <;>
      rcases cls r' hr' x' hx' with ⟨rfl, h2⟩ | ⟨h2, -, h2'⟩
    · exact absurd rfl hne
    · exact (hb x h1 x' h2' _ (Or.inl hvF)).1 rfl
    · exact (hb x' h2 x h1' _ (Or.inl hvF)).2 rfl
    · exact hF _ (oldF r h1 r' h2 hne x hx x' hx' hpos) hvF

end Step

/-! ## The excluded values of one greedy step -/

/-- The values of `y` excluded when adding a row `(n, y)`: those within `P` of an earlier
endpoint, those creating a forbidden difference, and those solving `ν + ν' = x + x'`. -/
def badSet (P : ℤ) (E F : Finset ℤ) (n : ℤ) : Finset ℤ :=
  E.biUnion (fun x => Icc (x - P) (x + P) ∪ Icc (x - n - P) (x - n + P)) ∪
  (E ×ˢ F).biUnion (fun q => {q.1 + q.2, q.1 - q.2, q.1 - n + q.2, q.1 - n - q.2}) ∪
  (E ×ˢ E).biUnion (fun q => {(q.1 + q.2) / 2, (q.1 + q.2 - n) / 2, (q.1 + q.2 - 2 * n) / 2})

theorem card_badSet_le (P : ℕ) (E F : Finset ℤ) (n : ℤ) :
    (badSet P E F n).card ≤ E.card * (2 * (2 * P + 1)) + 4 * E.card * F.card +
      3 * E.card ^ 2 := by
  unfold badSet
  refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
    (add_le_add ?_ ?_)) ?_)
  · refine card_biUnion_le.trans ?_
    calc ∑ x ∈ E, (Icc (x - P) (x + P) ∪ Icc (x - n - P) (x - n + P)).card
        ≤ ∑ _x ∈ E, 2 * (2 * P + 1) := by
          apply sum_le_sum; intro x _
          refine (card_union_le _ _).trans ?_
          rw [Int.card_Icc, Int.card_Icc]
          have h1 : (x + (P : ℤ) + 1 - (x - P)).toNat = 2 * P + 1 := by omega
          have h2 : (x - n + (P : ℤ) + 1 - (x - n - P)).toNat = 2 * P + 1 := by omega
          rw [h1, h2]; omega
      _ = E.card * (2 * (2 * P + 1)) := by rw [sum_const, smul_eq_mul]
  · refine card_biUnion_le.trans ?_
    calc ∑ q ∈ E ×ˢ F, ({q.1 + q.2, q.1 - q.2, q.1 - n + q.2, q.1 - n - q.2} : Finset ℤ).card
        ≤ ∑ _q ∈ E ×ˢ F, 4 := by
          apply sum_le_sum; intro q _
          refine (card_insert_le _ _).trans ?_
          refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
          refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
          simp
      _ = 4 * E.card * F.card := by rw [sum_const, card_product, smul_eq_mul]; ring
  · refine card_biUnion_le.trans ?_
    calc ∑ q ∈ E ×ˢ E, ({(q.1 + q.2) / 2, (q.1 + q.2 - n) / 2, (q.1 + q.2 - 2 * n) / 2} :
          Finset ℤ).card
        ≤ ∑ _q ∈ E ×ˢ E, 3 := by
          apply sum_le_sum; intro q _
          refine (card_insert_le _ _).trans ?_
          refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
          simp
      _ = 3 * E.card ^ 2 := by rw [sum_const, card_product, smul_eq_mul]; ring

theorem not_mem_badSet {P : ℤ} {E F : Finset ℤ} {n : ℕ} {y : ℤ}
    (hy : y ∉ badSet P E F n) :
    (∀ ν ∈ ends (n, y), ∀ x ∈ E, P < |ν - x|) ∧
    (∀ ν ∈ ends (n, y), ∀ x ∈ E, ∀ f ∈ F, ν - x ≠ f ∧ x - ν ≠ f) ∧
    (∀ ν ∈ ends (n, y), ∀ ν' ∈ ends (n, y), ∀ x ∈ E, ∀ x' ∈ E, ν + ν' ≠ x + x') := by
  have m1 : ∀ x ∈ E, y ∈ Icc (x - P) (x + P) ∪ Icc (x - n - P) (x - n + P) → False :=
    fun x hx h => hy (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨x, hx, h⟩)))
  have m2 : ∀ x ∈ E, ∀ f ∈ F,
      y ∈ ({x + f, x - f, x - n + f, x - n - f} : Finset ℤ) → False :=
    fun x hx f hf h => hy (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨(x, f), mem_product.mpr ⟨hx, hf⟩, h⟩)))
  have m3 : ∀ x ∈ E, ∀ x' ∈ E,
      y ∈ ({(x + x') / 2, (x + x' - n) / 2, (x + x' - 2 * n) / 2} : Finset ℤ) → False :=
    fun x hx x' hx' h => hy (mem_union_right _
      (mem_biUnion.mpr ⟨(x, x'), mem_product.mpr ⟨hx, hx'⟩, h⟩))
  refine ⟨?_, ?_, ?_⟩
  · intro ν hν x hx
    by_contra hc
    rw [not_lt, abs_le] at hc
    apply m1 x hx
    rw [mem_ends] at hν
    simp only at hν
    rcases hν with rfl | rfl
    · exact mem_union_left _ (mem_Icc.mpr ⟨by linarith, by linarith⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨by linarith, by linarith⟩)
  · intro ν hν x hx f hf
    rw [mem_ends] at hν
    simp only at hν
    constructor <;> intro h <;> apply m2 x hx f hf <;> simp only [mem_insert, mem_singleton] <;>
      rcases hν with rfl | rfl <;> omega
  · intro ν hν ν' hν' x hx x' hx' h
    apply m3 x hx x' hx'
    simp only [mem_insert, mem_singleton]
    rw [mem_ends] at hν hν'
    simp only at hν hν'
    rcases hν with rfl | rfl <;> rcases hν' with rfl | rfl <;> omega

/-! ## Base-`p` digit sums -/

theorem digitSum_lt (p : ℕ) (hp : 0 < p) (a : ℕ → ℕ) (ha : ∀ i, a i < p) (m : ℕ) :
    ∑ i ∈ range m, a i * p ^ i < p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have := ha m
    have h2 : a m * p ^ m ≤ (p - 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    have h3 : (p - 1) * p ^ m + p ^ m = p ^ m * p := by
      rw [Nat.sub_mul, one_mul, Nat.mul_comm (p ^ m) p]
      have : p ^ m ≤ p * p ^ m := Nat.le_mul_of_pos_left _ hp
      omega
    omega

theorem digitSum_inj (p : ℕ) (hp : 0 < p) (a b : ℕ → ℕ) (ha : ∀ i, a i < p)
    (hb : ∀ i, b i < p) (m : ℕ)
    (h : ∑ i ∈ range m, a i * p ^ i = ∑ i ∈ range m, b i * p ^ i) : ∀ i < m, a i = b i := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ] at h
    have hpm : 0 < p ^ m := pow_pos hp m
    have hA := digitSum_lt p hp a ha m
    have hB := digitSum_lt p hp b hb m
    have e1 : (∑ i ∈ range m, a i * p ^ i + a m * p ^ m) / p ^ m = a m := by
      rw [Nat.add_mul_div_right _ _ hpm, Nat.div_eq_of_lt hA, zero_add]
    have e2 : (∑ i ∈ range m, b i * p ^ i + b m * p ^ m) / p ^ m = b m := by
      rw [Nat.add_mul_div_right _ _ hpm, Nat.div_eq_of_lt hB, zero_add]
    have hm : a m = b m := by rw [← e1, ← e2, h]
    rw [hm] at h
    have h' := Nat.add_right_cancel h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h' i hi
    · exact hm

/-! ## The supply of replacement endpoints (proof.md §4) -/

theorem sidonCode_mono (J : ℕ) {a b : ℕ} (h : a ≤ b) : sidonCode J a ≤ sidonCode J b := by
  unfold sidonCode
  have := Nat.mul_le_mul_left (4 * J ^ 2 + 1) h
  have := Nat.pow_le_pow_left h 2
  omega

theorem code_le (hM : 0 < M) (s : ℕ) : code M s ≤ sidonCode (2 * M) (2 * M) := by
  unfold code idx
  apply sidonCode_mono
  have := Nat.mod_lt s (show 0 < 2 * M by omega); omega

theorem one_le_code (s : ℕ) : 1 ≤ code M s := by
  unfold code sidonCode idx
  have : 1 ≤ (s % (2 * M) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

section Supply
variable (p M l : ℕ)

/-- The positions `r_j` of the blocks `j ≤ l/M`. -/
def isRes (i : ℕ) : Prop := ∃ j ∈ range (l / M + 1), resPos M j = i

instance : DecidablePred (isRes M l) := fun i => by unfold isRes; infer_instance

/-- The fixed digit at a reserved position for the replacement stage of level `l`. -/
def fixDig (i : ℕ) : ℕ := if i = resPos M (l / M) then code M (2 * l + 1) else 0

/-- Allowed digits of a replacement endpoint `y` of level `l`: a free low part, the stage
digits at the reserved positions, and free digits in `[0, ⌊p/16⌋)` elsewhere. -/
def digitChoices (i : Fin (Hc l)) : Finset ℕ :=
  if (i : ℕ) < l then range p else if isRes M l i then {fixDig M l i} else range (p / 16)

def digitsVal (g : Fin (Hc l) → ℕ) : ℕ := ∑ i : Fin (Hc l), g i * p ^ (i : ℕ)

/-- proof.md §4: the possible values of `y` for a replacement row at level `l`. -/
def supply : Finset ℤ :=
  (Fintype.piFinset (digitChoices p M l)).image (fun g => (digitsVal p l g : ℤ))

/-- The number of free high positions. -/
def freeCount : ℕ := ((Ico l (Hc l)).filter (fun i => ¬ isRes M l i)).card

/-- The digit sequence on `ℕ` of `g`. -/
def extDig (g : Fin (Hc l) → ℕ) (i : ℕ) : ℕ := if h : i < Hc l then g ⟨i, h⟩ else 0

variable {p M l}

theorem digitsVal_eq (g : Fin (Hc l) → ℕ) :
    digitsVal p l g = ∑ i ∈ range (Hc l), extDig l g i * p ^ i := by
  unfold digitsVal
  rw [← Fin.sum_univ_eq_sum_range (fun i => extDig l g i * p ^ i)]
  apply sum_congr rfl; intro i _
  simp [extDig, i.isLt]

theorem freeCount_ge :
    Hc l - l - (l / M + 1) ≤ freeCount M l := by
  unfold freeCount
  have h1 := card_filter_add_card_filter_not (s := Ico l (Hc l)) (fun i => isRes M l i)
  have h2 : ((Ico l (Hc l)).filter (fun i => isRes M l i)).card ≤ l / M + 1 := by
    calc ((Ico l (Hc l)).filter (fun i => isRes M l i)).card
        ≤ ((range (l / M + 1)).image (resPos M)).card := by
          apply card_le_card
          intro i hi
          obtain ⟨-, j, hj, rfl⟩ := mem_filter.mp hi
          exact mem_image_of_mem _ hj
      _ ≤ (range (l / M + 1)).card := card_image_le
      _ = l / M + 1 := card_range _
  rw [Nat.card_Ico] at h1
  omega

variable (hp16 : 16 ≤ p) (hcode : 8 * sidonCode (2 * M) (2 * M) < p) (hM : 0 < M)
include hp16 hcode hM

theorem fixDig_small (i : ℕ) : 8 * fixDig M l i < p := by
  unfold fixDig; split_ifs
  · have := code_le hM (2 * l + 1); omega
  · omega

theorem extDig_lt {g : Fin (Hc l) → ℕ} (hg : g ∈ Fintype.piFinset (digitChoices p M l))
    (i : ℕ) : extDig l g i < p := by
  unfold extDig
  split_ifs with h
  · have := Fintype.mem_piFinset.mp hg ⟨i, h⟩
    unfold digitChoices at this
    simp only at this
    split_ifs at this
    · exact mem_range.mp this
    · rw [mem_singleton.mp this]
      have := fixDig_small hp16 hcode hM (l := l) i; omega
    · have := mem_range.mp this; omega
  · omega

theorem card_supply :
    (supply p M l).card = p ^ l * (p / 16) ^ freeCount M l := by
  unfold supply
  rw [card_image_of_injOn]
  · rw [Fintype.card_piFinset]
    have hc : ∀ i : Fin (Hc l), (digitChoices p M l i).card =
        if (i : ℕ) < l then p else if isRes M l i then 1 else p / 16 := by
      intro i; unfold digitChoices; split_ifs <;> simp
    have hprod : ∏ i : Fin (Hc l), (if (i : ℕ) < l then p else if isRes M l i then 1
        else p / 16) = ∏ i ∈ range (Hc l), (if i < l then p else if isRes M l i then 1
        else p / 16) :=
      Fin.prod_univ_eq_prod_range (fun i : ℕ => if i < l then p else if isRes M l i then 1
        else p / 16) (Hc l)
    rw [Finset.prod_congr rfl (fun i _ => hc i), hprod]
    have hlH : l ≤ Hc l := by have := two_mul_le_Hc l; omega
    rw [← prod_range_mul_prod_Ico _ hlH]
    congr 1
    · rw [Finset.prod_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi)), prod_const,
        card_range]
    · rw [Finset.prod_congr rfl (fun i hi => ite_eq_right (by
        have := (mem_Ico.mp hi).1; omega)), prod_ite, prod_const_one, one_mul, prod_const]
      rfl
  · intro g hg g' hg' h
    have h' : digitsVal p l g = digitsVal p l g' := by
      have h2 := h; simp only at h2; exact_mod_cast h2
    rw [digitsVal_eq, digitsVal_eq] at h'
    have := digitSum_inj p (by omega) _ _ (extDig_lt hp16 hcode hM hg)
      (extDig_lt hp16 hcode hM hg') _ h'
    funext i
    have := this i i.isLt
    simpa [extDig, i.isLt] using this

omit hp16 hcode hM in
theorem lt_div_mul_add (l M : ℕ) (hM : 0 < M) : l < (l / M + 1) * M := by
  have h1 := Nat.div_add_mod l M
  have h2 := Nat.mod_lt l hM
  rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega

/-- Every member of the supply, and every shift of it by less than `p^l`, is an endpoint of
the replacement stage `2l + 1`. -/
theorem supply_isEnd {y : ℤ} (hy : y ∈ supply p M l) {n : ℕ} (hn : (n : ℤ) < (p : ℤ) ^ l) :
    IsEnd p M (2 * l + 1) (y + n) := by
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
  have hl2 : (2 * l + 1) / 2 = l := by omega
  have hlH : l ≤ Hc l := by have := two_mul_le_Hc l; omega
  set G := extDig l g
  have hG := extDig_lt hp16 hcode hM hg
  set Lnat := ∑ i ∈ range l, G i * p ^ i
  set d : ℕ → ℕ := fun i => if l ≤ i then G i else 0
  refine ⟨(Lnat : ℤ) + n, d, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl2]
    unfold endpoint
    rw [digitsVal_eq, ← sum_range_add_sum_Ico _ hlH, ← sum_range_add_sum_Ico _ hlH]
    have h0 : ∑ i ∈ range l, (d i : ℤ) * (p : ℤ) ^ i = 0 :=
      sum_eq_zero fun i hi => by simp [d, show ¬ l ≤ i by have := mem_range.mp hi; omega]
    have h1 : ∑ i ∈ Ico l (Hc l), (d i : ℤ) * (p : ℤ) ^ i =
        ∑ i ∈ Ico l (Hc l), ((G i * p ^ i : ℕ) : ℤ) :=
      sum_congr rfl fun i hi => by simp [d, (mem_Ico.mp hi).1]
    rw [h0, h1]
    simp only [Lnat, G]
    push_cast; ring
  · rw [hl2]
    have h1 : Lnat < p ^ l := digitSum_lt p (by omega) G hG l
    have h2 : (Lnat : ℤ) < (p : ℤ) ^ l := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ (n : ℤ) := by positivity
    have h4 : (0 : ℤ) ≤ (Lnat : ℤ) := by positivity
    rw [abs_of_nonneg (by linarith)]; linarith
  · intro i
    simp only [d]
    split_ifs
    · simp only [G, extDig]
      split_ifs with h
      · have := Fintype.mem_piFinset.mp hg ⟨i, h⟩
        unfold digitChoices at this
        simp only at this
        split_ifs at this with h1 h2
        · omega
        · rw [mem_singleton.mp this]; exact fixDig_small hp16 hcode hM _
        · have := mem_range.mp this; omega
      · omega
    · omega
  · intro i hi
    rw [hl2] at hi
    simp only [d, G, extDig]
    split_ifs <;> first | rfl | omega
  · intro j hj hjH
    rw [hl2] at hj hjH
    have hjle : j ≤ l / M := by
      by_contra hc
      have h1 : l + 1 ≤ j * M := by
        have := lt_div_mul_add l M hM
        have : (l / M + 1) * M ≤ j * M := Nat.mul_le_mul_right _ (by omega)
        omega
      have h2 := Hc_mono h1
      have h3 := Hc_succ l
      unfold resPos at hjH; omega
    simp only [d, G, extDig, ite_eq_left hj, dite_eq_left hjH]
    have := Fintype.mem_piFinset.mp hg ⟨resPos M j, hjH⟩
    unfold digitChoices at this
    rw [ite_eq_right (by simp only; omega), ite_eq_left ⟨j, mem_range.mpr (by omega), rfl⟩,
      mem_singleton] at this
    rw [this]
    unfold fixDig resDigit
    have hb : blk M (2 * l + 1) = l / M := by
      unfold blk; rw [← Nat.div_div_eq_div_mul, hl2]
    rw [hb]
    simp only [(resPos_injective M hM).eq_iff]

omit hcode in
/-- Members of the supply are positive (the stage digit). -/
theorem supply_pos (hl : 2 * M + 1 ≤ l) {y : ℤ} (hy : y ∈ supply p M l) : 0 < y := by
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
  have hvis := Stages.vis_own hM (S := 2 * l + 1) (by omega)
  have hl2 : (2 * l + 1) / 2 = l := by omega
  have hb : blk M (2 * l + 1) = l / M := by
    unfold blk; rw [← Nat.div_div_eq_div_mul, hl2]
  rw [hl2, hb] at hvis
  set r := resPos M (l / M)
  have hrH : r < Hc l := by
    have h1 : l / M * M ≤ l := Nat.div_mul_le_self l M
    have := Hc_mono h1
    simp only [r, resPos] at hvis ⊢; omega
  have hgr : g ⟨r, hrH⟩ = code M (2 * l + 1) := by
    have := Fintype.mem_piFinset.mp hg ⟨r, hrH⟩
    unfold digitChoices at this
    rw [ite_eq_right (by simp only; omega), ite_eq_left ⟨l / M, mem_range.mpr (by omega), rfl⟩,
      mem_singleton] at this
    rw [this]; unfold fixDig; simp [r]
  have : 0 < digitsVal p l g := by
    unfold digitsVal
    apply lt_of_lt_of_le _ (single_le_sum (fun i _ => Nat.zero_le _) (mem_univ ⟨r, hrH⟩))
    rw [hgr]
    exact Nat.mul_pos (one_le_code _) (pow_pos (by omega) _)
  exact_mod_cast this

end Supply

/-! ## Replacement rows for a whole stage (proof.md §4) -/

/-- proof.md §4: if the supply exceeds the count of excluded values, all labels of a
replacement stage receive rows, avoiding the forbidden values `F`. -/
theorem exists_stage_rows {p M s : ℕ} (F : Finset ℤ) (N : ℕ) (Sup : Finset ℤ)
    (hSup : ∀ y ∈ Sup, ∀ n : ℕ, (n : ℤ) < (p : ℤ) ^ (s / 2) → IsEnd p M s (y + n) ∧ 0 < y)
    (hcount : 2 * N * (2 * (2 * p ^ (s / 2 + 10 * M) + 1)) +
      4 * (2 * N) * (F.card + 4 * N ^ 2) + 3 * (2 * N) ^ 2 < Sup.card) :
    ∀ T : Finset ℕ, T.card ≤ N → (∀ n ∈ T, 0 < n ∧ (n : ℤ) < (p : ℤ) ^ (s / 2)) →
      ∃ R, StageOK p M s R ∧ (∀ v ∈ crossSet R, v ∉ F) ∧ R.image Prod.fst = T ∧
        R.card = T.card := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨∅, StageOK.empty p M s, by simp [crossSet], by simp, by simp⟩
  | insert a T' haT ih =>
    intro hcard hT
    rw [card_insert_of_notMem haT] at hcard
    obtain ⟨R, hR, hRF, hRT, hRc⟩ := ih (by omega) (fun n hn => hT n (mem_insert_of_mem hn))
    obtain ⟨ha0, hal⟩ := hT a (mem_insert_self a T')
    set P : ℕ := p ^ (s / 2 + 10 * M)
    set E := allEnds R
    set F' := F ∪ crossSet R
    have hE : E.card ≤ 2 * N := (card_allEnds_le R).trans (by omega)
    have hF' : F'.card ≤ F.card + 4 * N ^ 2 := by
      refine (card_union_le _ _).trans (Nat.add_le_add_left ((card_crossSet_le R).trans ?_) _)
      have : R.card ≤ N := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    have hbad := card_badSet_le P E F' (a : ℤ)
    have hlt : (badSet P E F' a).card < Sup.card := by
      refine lt_of_le_of_lt (hbad.trans ?_) hcount
      gcongr
    obtain ⟨y, hySup, hyBad⟩ : ∃ y ∈ Sup, y ∉ badSet P E F' a := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      exact absurd (card_le_card (fun y hy => hc y hy)) (not_le.mpr hlt)
    obtain ⟨b1, b2, b3⟩ := not_mem_badSet hyBad
    have hnR : ∀ r ∈ R, r.1 ≠ a := by
      intro r hr h
      apply haT
      rw [← hRT]
      exact mem_image.mpr ⟨r, hr, h⟩
    have hPZ : ((P : ℕ) : ℤ) = (p : ℤ) ^ (s / 2 + 10 * M) := by simp [P]
    obtain ⟨hR', hF2⟩ := hR.insert_row hRF ha0 hal hnR
      (fun ν hν => by
        rw [mem_ends] at hν; simp only at hν
        have ha0' : (0 : ℤ) < a := by exact_mod_cast ha0
        rcases hν with h | h <;> rw [h]
        · have := (hSup y hySup 0 (by push_cast; linarith)).1
          simpa using this
        · exact (hSup y hySup a hal).1)
      (fun ν hν => by
        have hy0 := (hSup y hySup a hal).2
        rw [mem_ends] at hν; simp only at hν
        have : (0 : ℤ) ≤ a := by positivity
        rcases hν with h | h <;> rw [h] <;> linarith)
      (fun ν hν x hx => by rw [← hPZ]; exact b1 ν hν x hx)
      (fun ν hν x hx f hf => b2 ν hν x hx f (mem_union.mpr hf))
      b3
    refine ⟨insert (a, y) R, hR', hF2, by rw [image_insert, hRT], ?_⟩
    rw [card_insert_of_notMem (fun h => hnR _ h rfl), card_insert_of_notMem haT, hRc]

/-! ## The counting inequality (proof.md §4) -/

theorem big_pow (p l : ℕ) (hp : 2 ^ 400000 ≤ p) (hl : 300000 ≤ l) :
    1000 * l * 32 ^ (2 * l) < p ^ (l / 20000 - 5) := by
  have h1 : 1000 * l * 32 ^ (2 * l) < 2 ^ (11 * l + 10) := by
    have e1 : (32 : ℕ) ^ (2 * l) = 2 ^ (10 * l) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]; ring_nf
    have e2 : (2 : ℕ) ^ (11 * l + 10) = 2 ^ 10 * 2 ^ l * 2 ^ (10 * l) := by
      rw [← pow_add, ← pow_add]; ring_nf
    rw [e1, e2]
    have := Nat.lt_two_pow_self (n := l)
    have h2 : 0 < 2 ^ (10 * l) := by positivity
    have h3 : 1000 * l < 2 ^ 10 * 2 ^ l := by
      have : (2 : ℕ) ^ 10 = 1024 := by norm_num
      rw [this]; omega
    exact Nat.mul_lt_mul_of_pos_right h3 h2
  have h2 : (2 : ℕ) ^ (11 * l + 10) < 2 ^ (400000 * (l / 20000 - 5)) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h3 : (2 : ℕ) ^ (400000 * (l / 20000 - 5)) ≤ p ^ (l / 20000 - 5) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hp _
  omega

set_option exponentiation.threshold 400001 in
theorem two_pow_big_ge_16 : 16 ≤ 2 ^ 400000 :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (i := 4) (by norm_num) (by norm_num))

/-- The counting inequality of proof.md §4. -/
theorem count_ineq {p M l N Fc F' : ℕ} (hp : 2 ^ 400000 ≤ p) (hM : 20000 ≤ M)
    (hl : 300000 ≤ l) (hlM : 10 * M ≤ l)
    (hN : N ≤ 2 * p ^ (l - l / 4000))
    (hF : Fc ≤ p ^ (2 * l + l / 20000 + 1) + 16 * l * p ^ (2 * l))
    (hF'1 : Hc l - l - (l / M + 1) ≤ F') (hF'2 : F' ≤ 2 * l) :
    2 * N * (2 * (2 * p ^ (l + 10 * M) + 1)) + 4 * (2 * N) * (Fc + 4 * N ^ 2) +
      3 * (2 * N) ^ 2 < p ^ l * (p / 16) ^ F' := by
  have key := big_pow p l hp hl
  have hp16 : 16 ≤ p := le_trans (two_pow_big_ge_16) hp
  clear hp
  set a := l / 20000 with ha
  set e := l - l / 4000 with he
  have hp0 : 0 < p := by omega
  have h5a : 5 * a ≤ l / 4000 := by omega
  set X := p ^ e
  set Y := p ^ (2 * l)
  set Z := p ^ (a + 1)
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ hp0
  have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ hp0
  have hZ1 : 1 ≤ Z := Nat.one_le_pow _ _ hp0
  have hXY : X ≤ Y := Nat.pow_le_pow_right hp0 (by omega)
  have hXX : X * X ≤ Y := by
    rw [← pow_add]; exact Nat.pow_le_pow_right hp0 (by omega)
  have hP : p ^ (l + 10 * M) ≤ Y := Nat.pow_le_pow_right hp0 (by omega)
  have hYZ : p ^ (2 * l + a + 1) = Y * Z := by rw [← pow_add]; ring_nf
  -- the excluded count is at most `1000 l XYZ`
  have hN' : 2 * N ≤ 4 * X := by omega
  have hT1 : 2 * N * (2 * (2 * p ^ (l + 10 * M) + 1)) ≤ 24 * (X * Y * Z) := by
    calc 2 * N * (2 * (2 * p ^ (l + 10 * M) + 1)) ≤ 4 * X * (6 * Y) := by
          apply Nat.mul_le_mul hN'; omega
      _ = 24 * (X * Y) := by ring
      _ ≤ 24 * (X * Y * Z) := by
          apply Nat.mul_le_mul_left; exact Nat.le_mul_of_pos_right _ hZ1
  have hN2 : 4 * N ^ 2 ≤ 16 * (X * X) := by
    have : N ≤ 2 * X := hN
    have := Nat.mul_le_mul this this
    nlinarith
  have hT2 : 4 * (2 * N) * (Fc + 4 * N ^ 2) ≤ (16 + 256 * l + 256) * (X * Y * Z) := by
    calc 4 * (2 * N) * (Fc + 4 * N ^ 2)
        ≤ 4 * (4 * X) * (Y * Z + 16 * l * Y + 16 * Y) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hN')
          rw [← hYZ]; omega
      _ = 16 * (X * Y * Z) + 256 * l * (X * Y) + 256 * (X * Y) := by ring
      _ ≤ 16 * (X * Y * Z) + 256 * l * (X * Y * Z) + 256 * (X * Y * Z) := by
          have : X * Y ≤ X * Y * Z := Nat.le_mul_of_pos_right _ hZ1
          gcongr
      _ = (16 + 256 * l + 256) * (X * Y * Z) := by ring
  have hT3 : 3 * (2 * N) ^ 2 ≤ 48 * (X * Y * Z) := by
    have h1 : 3 * (2 * N) ^ 2 ≤ 48 * (X * X) := by
      have := Nat.mul_le_mul hN' hN'; nlinarith
    have h2 : X * X ≤ X * Y * Z := by
      calc X * X ≤ X * Y := Nat.mul_le_mul_left _ hXY
        _ ≤ X * Y * Z := Nat.le_mul_of_pos_right _ hZ1
    omega
  have htot : 2 * N * (2 * (2 * p ^ (l + 10 * M) + 1)) + 4 * (2 * N) * (Fc + 4 * N ^ 2) +
      3 * (2 * N) ^ 2 ≤ 1000 * l * (X * Y * Z) := by
    have hl1 : 24 + (16 + 256 * l + 256) + 48 ≤ 1000 * l := by linarith
    have : (24 + (16 + 256 * l + 256) + 48) * (X * Y * Z) ≤ 1000 * l * (X * Y * Z) :=
      Nat.mul_le_mul_right _ hl1
    have := Nat.add_le_add (Nat.add_le_add hT1 hT2) hT3
    nlinarith
  -- `XYZ · p^{a-5} ≤ p^{l+F'}`
  have hXYZ : X * Y * Z * p ^ (a - 5) ≤ p ^ (l + F') := by
    rw [← pow_add, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right hp0
    have := three_mul_le_Hc l
    have : l / M ≤ a := Nat.div_le_div_left hM (by norm_num)
    omega
  -- `p^{F'} ≤ 32^{F'} (p/16)^{F'}`
  have hq : p ^ F' ≤ 32 ^ F' * (p / 16) ^ F' := by
    rw [← mul_pow]; apply Nat.pow_le_pow_left; omega
  set T := 2 * N * (2 * (2 * p ^ (l + 10 * M) + 1)) + 4 * (2 * N) * (Fc + 4 * N ^ 2) +
      3 * (2 * N) ^ 2
  have hpos : 0 < X * Y * Z := Nat.mul_pos (Nat.mul_pos hX1 hY1) hZ1
  have h1 : T * 32 ^ F' ≤ 1000 * l * (X * Y * Z) * 32 ^ (2 * l) :=
    Nat.mul_le_mul htot (Nat.pow_le_pow_right (by norm_num) hF'2)
  have h2 : 1000 * l * (X * Y * Z) * 32 ^ (2 * l) < X * Y * Z * p ^ (a - 5) := by
    have := Nat.mul_lt_mul_of_pos_left key hpos
    calc 1000 * l * (X * Y * Z) * 32 ^ (2 * l) = X * Y * Z * (1000 * l * 32 ^ (2 * l)) := by
          ring
      _ < _ := this
  have h3 : X * Y * Z * p ^ (a - 5) ≤ p ^ l * (32 ^ F' * (p / 16) ^ F') :=
    hXYZ.trans (by rw [pow_add]; exact Nat.mul_le_mul_left _ hq)
  have h4 : 32 ^ F' * T < 32 ^ F' * (p ^ l * (p / 16) ^ F') := by
    calc 32 ^ F' * T = T * 32 ^ F' := by ring
      _ < p ^ l * (32 ^ F' * (p / 16) ^ F') := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      _ = 32 ^ F' * (p ^ l * (p / 16) ^ F') := by ring
  exact Nat.lt_of_mul_lt_mul_left h4

/-! ## The primary construction lemma (proof.md §3) -/

/-- Labels of level `k`: exactly `k` balanced base-`p` digits, `p^{k-1} < 2n < p^k`. -/
def levelSet (p k : ℕ) : Finset ℕ :=
  (range (p ^ k)).filter (fun n => p ^ (k - 1) < 2 * n ∧ 2 * n < p ^ k)

/-- **Primary construction lemma** (proof.md §3), with the stage conventions of §2: primary
rows at every level `k ≥ k₀` (stage `2k`), all omitted labels at level `k` numbering at most
`p^{k - ⌊k/4000⌋}` (at least `p^{0.99975k}`), all cross differences distinct over all levels
and above `p^{k+10M}`, and at most `p^{2l + ⌊l/20000⌋ + 1}` (at least `p^{2.00005 l}`) cross
differences below `p^{H(l)+3}` for every `l ≥ k₀`, counting all levels. -/
structure Primary (p M k0 : ℕ) where
  rows : ℕ → Finset (ℕ × ℤ)
  below : ∀ k < k0, rows k = ∅
  level : ∀ k, ∀ r ∈ rows k, p ^ (k - 1) < 2 * r.1 ∧ 2 * r.1 < p ^ k
  ok : ∀ k, StageOK p M (2 * k) (rows k)
  cross_inj : ∀ k k', ∀ r₁ ∈ rows k, ∀ r₂ ∈ rows k, r₁ ≠ r₂ → ∀ r₃ ∈ rows k', ∀ r₄ ∈ rows k',
    r₃ ≠ r₄ → ∀ x₁ ∈ ends r₁, ∀ x₂ ∈ ends r₂, ∀ x₃ ∈ ends r₃, ∀ x₄ ∈ ends r₄,
    0 < x₁ - x₂ → x₁ - x₂ = x₃ - x₄ → k = k' ∧ x₁ = x₃ ∧ x₂ = x₄
  omit_le : ∀ k, k0 ≤ k →
    ((levelSet p k).filter (fun n => ∀ r ∈ rows k, r.1 ≠ n)).card ≤ p ^ (k - k / 4000)
  short : ∀ l, k0 ≤ l → ∀ K,
    (((range K).biUnion fun k => crossSet (rows k)).filter
      (fun v => v < (p : ℤ) ^ (Hc l + 3))).card ≤ p ^ (2 * l + l / 20000 + 1)

/-- The primary construction lemma for the prime-size parameter `p` and block length `M`. -/
def PrimaryLemma (p M : ℕ) : Prop := ∃ k0, Nonempty (Primary p M k0)

namespace Primary

variable {p M k0 : ℕ}

/-- Drop the primary stages below `k1` (proof.md §3: "we can increase `k₀`"). -/
def raise (P : Primary p M k0) (k1 : ℕ) (h : k0 ≤ k1) : Primary p M k1 where
  rows k := if k < k1 then ∅ else P.rows k
  below k hk := by simp [hk]
  level k r hr := by
    split_ifs at hr with h1
    · simp at hr
    · exact P.level k r hr
  ok k := by
    split_ifs
    · exact StageOK.empty _ _ _
    · exact P.ok k
  cross_inj k k' r₁ h₁ r₂ h₂ h12 r₃ h₃ r₄ h₄ h34 := by
    have sub : ∀ j, (if j < k1 then (∅ : Finset (ℕ × ℤ)) else P.rows j) ⊆ P.rows j := by
      intro j; split_ifs
      · exact empty_subset _
      · exact subset_rfl
    exact P.cross_inj k k' r₁ (sub k h₁) r₂ (sub k h₂) h12 r₃ (sub k' h₃) r₄ (sub k' h₄) h34
  omit_le k hk := by
    rw [ite_eq_right (by omega)]; exact P.omit_le k (by omega)
  short l hl K := by
    refine le_trans (card_le_card ?_) (P.short l (by omega) K)
    intro v hv
    simp only [mem_filter, mem_biUnion, mem_range] at hv ⊢
    obtain ⟨⟨k, hk, hv⟩, hlt⟩ := hv
    refine ⟨⟨k, hk, ?_⟩, hlt⟩
    split_ifs at hv
    · simp [crossSet] at hv
    · exact hv

end Primary

end Erdos1194PerfectDifferences
