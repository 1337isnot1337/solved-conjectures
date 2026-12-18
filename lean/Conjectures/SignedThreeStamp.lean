import Mathlib.Tactic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# The signed three-stamp range for `h = 60k - 1`

See `results/signed-three-stamp-exceptional-class/` for the written proof.
-/

open Pointwise

namespace SignedThreeStamp

/-- `Covers h A R` says `{0, 1, …, R} ⊆ hA`, where `hA = h • A` is the pointwise
`h`-fold sumset (sums of exactly `h` elements of `A`, repetition allowed). -/
def Covers (h : ℕ) (A : Finset ℤ) (R : ℤ) : Prop :=
  ∀ n : ℤ, 0 ≤ n → n ≤ R → n ∈ h • A

/-- A three-element set of integers with a negative element. -/
def Admissible (A : Finset ℤ) : Prop :=
  A.card = 3 ∧ ∃ a ∈ A, a < 0

/-- The set of all `R` such that `[0, R] ⊆ hA` for some admissible `A`.
Its greatest element is `M(h)`. -/
def rangeValues (h : ℕ) : Set ℤ :=
  {R | ∃ A : Finset ℤ, Admissible A ∧ Covers h A R}

/-- `ℓ_h(A) = R`: `R` is the largest integer with `[0, R] ⊆ hA`. -/
def IsRange (h : ℕ) (A : Finset ℤ) (R : ℤ) : Prop :=
  IsGreatest {R' | Covers h A R'} R

/-- Stöhr's nonnegative optimum `⌊(h² + 6h + 1)/4⌋`. -/
def stohrN (h : ℕ) : ℤ := ((h : ℤ) ^ 2 + 6 * h + 1) / 4

theorem Covers.mono {h : ℕ} {A : Finset ℤ} {R R' : ℤ} (hc : Covers h A R) (hR : R' ≤ R) :
    Covers h A R' := fun n h0 h1 => hc n h0 (h1.trans hR)

/-- Membership in the `h`-fold sumset of a three-element set. -/
theorem mem_nsmul_three (a0 a1 a2 : ℤ) (h : ℕ) (n : ℤ) :
    n ∈ h • ({a0, a1, a2} : Finset ℤ) ↔
      ∃ s t : ℕ, s + t ≤ h ∧ n = h * a0 + s * (a1 - a0) + t * (a2 - a0) := by
  induction h generalizing n with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero]
    constructor
    · rintro rfl; exact ⟨0, 0, le_rfl, by simp⟩
    · rintro ⟨s, t, hst, rfl⟩
      have hs : s = 0 := by omega
      have ht : t = 0 := by omega
      subst hs; subst ht; simp
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add]
    constructor
    · rintro ⟨m, hm, a, ha, rfl⟩
      obtain ⟨s, t, hst, rfl⟩ := (ih m).1 hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨s, t, by omega, by push_cast; ring⟩
      · exact ⟨s + 1, t, by omega, by push_cast; ring⟩
      · exact ⟨s, t + 1, by omega, by push_cast; ring⟩
    · rintro ⟨s, t, hst, rfl⟩
      by_cases h1 : s + t ≤ h
      · refine ⟨h * a0 + s * (a1 - a0) + t * (a2 - a0), (ih _).2 ⟨s, t, h1, rfl⟩, a0,
          by simp, by push_cast; ring⟩
      · by_cases h2 : 1 ≤ s
        · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
          refine ⟨h * a0 + s' * (a1 - a0) + t * (a2 - a0), (ih _).2 ⟨s', t, by omega, rfl⟩, a1,
            by simp, by push_cast; ring⟩
        · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          refine ⟨h * a0 + s * (a1 - a0) + t' * (a2 - a0), (ih _).2 ⟨s, t', by omega, rfl⟩, a2,
            by simp, by push_cast; ring⟩

/-- In the normal form `A = {-q, x - q, y - q}`, `n ∈ hA` iff
`n + hq = sx + ty` with `s, t ≥ 0` and `s + t ≤ h`. -/
theorem mem_iff (h : ℕ) (q x y n : ℤ) :
    n ∈ h • ({-q, x - q, y - q} : Finset ℤ) ↔
      ∃ s t : ℤ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ h ∧ n + h * q = s * x + t * y := by
  rw [mem_nsmul_three]
  constructor
  · rintro ⟨s, t, hst, he⟩
    exact ⟨s, t, by positivity, by positivity, by exact_mod_cast hst, by rw [he]; ring⟩
  · rintro ⟨s, t, hs, ht, hst, he⟩
    refine ⟨s.toNat, t.toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hs, Int.toNat_of_nonneg ht]
    linear_combination he

/-- Part (i) of the interval criterion. -/
theorem covers_of_criterion (h : ℕ) (q x y : ℤ) (hx : 0 < x) (hxy : x < y)
    (hcop : IsCoprime x y) (hP : (x - 1) * (y - 1) ≤ h * q) :
    Covers h {-q, x - q, y - q} (h * y - (y - x - 1) * (y - 1) - h * q) := by
  intro n hn hnR
  rw [mem_iff]
  obtain ⟨u, v, huv⟩ := hcop
  have hy : 0 < y := by omega
  set z := n + h * q with hz
  set s := (z * u) % y with hsdef
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (ne_of_gt hy)
  have hs1 : s < y := Int.emod_lt_of_pos _ hy
  have hsd : s = z * u - y * (z * u / y) := Int.emod_def _ _
  obtain ⟨t, ht⟩ : ∃ t, z - s * x = y * t :=
    ⟨z * v + (z * u / y) * x, by rw [hsd]; linear_combination (-z) * huv⟩
  have hh0 : (0 : ℤ) ≤ h := by positivity
  have ht0 : 0 ≤ t := by
    by_contra hneg
    push Not at hneg
    have h1 : s * x ≤ (y - 1) * x := mul_le_mul_of_nonneg_right (by omega) hx.le
    have h2 : y * t ≤ -y := by nlinarith
    nlinarith
  have hst : s + t ≤ h := by
    by_contra hbig
    push Not at hbig
    have h1 : s * (y - x) ≤ (y - 1) * (y - x) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (h + 1) * y ≤ (s + t) * y := mul_le_mul_of_nonneg_right (by omega) hy.le
    nlinarith
  exact ⟨s, t, hs0, ht0, hst, by linear_combination ht⟩

section necessity

variable {h : ℕ} {q x y R : ℤ}

theorem rep_of_covers (hcov : Covers h {-q, x - q, y - q} R) {n : ℤ} (h0 : 0 ≤ n) (h1 : n ≤ R) :
    ∃ s t : ℤ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ h ∧ n + h * q = s * x + t * y :=
  (mem_iff h q x y n).1 (hcov n h0 h1)

theorem coprime_of_covers (hcov : Covers h {-q, x - q, y - q} R) (hR : 1 ≤ R) :
    IsCoprime x y := by
  obtain ⟨s0, t0, -, -, -, e0⟩ := rep_of_covers hcov le_rfl (by linarith)
  obtain ⟨s1, t1, -, -, -, e1⟩ := rep_of_covers hcov zero_le_one hR
  exact ⟨s1 - s0, t1 - t0, by linear_combination e0 - e1⟩

theorem y_le_of_covers (hcov : Covers h {-q, x - q, y - q} R) (hR : (h : ℤ) + 1 ≤ R) :
    y ≤ h + 1 := by
  by_contra hcon
  push Not at hcon
  have rep : ∀ n : ℕ, n ∈ Finset.range (h + 2) →
      ∃ s : ℕ, s ∈ Finset.range (h + 1) ∧ ∃ t : ℤ, (n : ℤ) + h * q = s * x + t * y := by
    intro n hn
    rw [Finset.mem_range] at hn
    obtain ⟨s, t, hs, ht, hst, e⟩ := rep_of_covers hcov (n := n) (by positivity) (by omega)
    exact ⟨s.toNat, by rw [Finset.mem_range]; omega, t, by rw [Int.toNat_of_nonneg hs]; exact e⟩
  choose! f hf ht using rep
  obtain ⟨n, hn, m, hm, hne, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (Finset.range (h + 1)).card < (Finset.range (h + 2)).card)
    (f := f) (fun n hn => hf n hn)
  obtain ⟨t1, e1⟩ := ht n hn
  obtain ⟨t2, e2⟩ := ht m hm
  rw [hfe] at e1
  have key : (n : ℤ) - m = (t1 - t2) * y := by linear_combination e1 - e2
  have hn' : n < h + 2 := Finset.mem_range.1 hn
  have hm' : m < h + 2 := Finset.mem_range.1 hm
  rcases lt_trichotomy (t1 - t2) 0 with h' | h' | h'
  · have : (t1 - t2) * y ≤ -y := by nlinarith
    omega
  · rw [h', zero_mul] at key
    omega
  · have : y ≤ (t1 - t2) * y := by nlinarith
    omega

theorem s_ge (hcop : IsCoprime x y) {s t n : ℤ} (hs : 0 ≤ s)
    (e : n + h * q = s * x + t * y) (hd : y ∣ n + h * q + x) : y - 1 ≤ s := by
  have h1 : y ∣ (s + 1) * x := by
    have : (s + 1) * x = (n + h * q + x) - t * y := by linear_combination -e
    rw [this]
    exact dvd_sub hd (dvd_mul_left y t)
  have h2 := hcop.symm.dvd_of_dvd_mul_right h1
  have := Int.le_of_dvd (by omega) h2
  omega

/-- Part (ii) of the interval criterion. -/
theorem criterion_of_covers (hx : 0 < x) (hxy : x < y)
    (hcov : Covers h {-q, x - q, y - q} R) (hR : (h : ℤ) + 1 ≤ R) :
    IsCoprime x y ∧ (x - 1) * (y - 1) ≤ h * q ∧
      R + h * q ≤ h * y - (y - x - 1) * (y - 1) := by
  have hy : 0 < y := by omega
  have hh0 : (0 : ℤ) ≤ h := by positivity
  have hcop := coprime_of_covers hcov (by omega)
  have hyh := y_le_of_covers hcov hR
  refine ⟨hcop, ?_, ?_⟩
  · set n0 := (-x - h * q) % y with hn0
    have a0 : 0 ≤ n0 := Int.emod_nonneg _ (ne_of_gt hy)
    have a1 : n0 < y := Int.emod_lt_of_pos _ hy
    have a2 : n0 = (-x - h * q) - y * ((-x - h * q) / y) := Int.emod_def _ _
    obtain ⟨s, t, hs, ht, hst, e⟩ := rep_of_covers hcov a0 (by omega)
    have hd : y ∣ n0 + h * q + x := ⟨-((-x - h * q) / y), by rw [a2]; ring⟩
    have hsy := s_ge hcop hs e hd
    have h1 : (y - 1) * x ≤ s * x := mul_le_mul_of_nonneg_right hsy hx.le
    have h2 : 0 ≤ t * y := mul_nonneg ht hy.le
    nlinarith
  · set n1 := R - (R + h * q + x) % y with hn1
    have a0 : 0 ≤ (R + h * q + x) % y := Int.emod_nonneg _ (ne_of_gt hy)
    have a1 : (R + h * q + x) % y < y := Int.emod_lt_of_pos _ hy
    have a2 : (R + h * q + x) % y = (R + h * q + x) - y * ((R + h * q + x) / y) :=
      Int.emod_def _ _
    obtain ⟨s, t, hs, ht, hst, e⟩ := rep_of_covers hcov (n := n1) (by omega) (by omega)
    have hd : y ∣ n1 + h * q + x := ⟨(R + h * q + x) / y, by rw [hn1, a2]; ring⟩
    have hsy := s_ge hcop hs e hd
    have h1 : (y - 1) * (y - x) ≤ s * (y - x) := mul_le_mul_of_nonneg_right hsy (by omega)
    have h2 : (s + t) * y ≤ h * y := mul_le_mul_of_nonneg_right hst hy.le
    nlinarith

end necessity

theorem cbound {H c E : ℤ} (hH : 0 < H) (heq : H * c = E) (lo hi : ℤ)
    (h1 : lo * H < E) (h2 : E < hi * H) : lo < c ∧ c < hi := by
  constructor
  · by_contra hh
    rw [not_lt] at hh
    have : H * c ≤ H * lo := mul_le_mul_of_nonneg_left hh hH.le
    nlinarith
  · by_contra hh
    rw [not_lt] at hh
    have : H * hi ≤ H * c := mul_le_mul_of_nonneg_left hh hH.le
    nlinarith

theorem not_coprime_of_dvd {p a b : ℤ} (hp : 2 ≤ p) (ha : p ∣ a) (hb : p ∣ b) :
    ¬ IsCoprime a b := by
  rintro ⟨u, v, huv⟩
  have : p ∣ 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)
  have := Int.le_of_dvd one_pos this
  omega

/-- The classification of all coprime triples with total deficit `d² + δ ≤ 6`
for `h = 60k - 1`. -/
theorem classify (k q x y : ℤ) (hk : 1 ≤ k) (hq : 0 < q) (hx : 0 < x) (hxy : x < y)
    (hcop : IsCoprime x y) (hP : (x - 1) * (y - 1) ≤ (60 * k - 1) * q)
    (hdef : (y - 30 * k - 1) ^ 2 + ((60 * k - 1) * q - (x - 1) * (y - 1)) ≤ 6) :
    (q = 3 ∧ x = 7 ∧ y = 30 * k ∧ ¬ (7 : ℤ) ∣ k) ∨
      (q = 5 ∧ x = 11 ∧ y = 30 * k ∧ ¬ (11 : ℤ) ∣ k) ∨
      (q = 10 * k ∧ x = 20 * k + 2 ∧ y = 30 * k - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, y = 30 * k + 1 + d := ⟨y - 30 * k - 1, by ring⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (60 * k - 1) * q - (x - 1) * (y - 1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * q - (x - 1) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hdd : d ^ 2 + δ ≤ 6 := by
    rw [hδ]; have : d = y - 30 * k - 1 := by rw [hd]; ring
    rw [this]; exact hdef
  have heq : (60 * k - 1) * c = 2 * δ + (2 * d + 1) * (x - 1) := by
    rw [hc, hδ, hd]; ring
  have hH : (0 : ℤ) < 60 * k - 1 := by omega
  have hdl : -2 ≤ d := by nlinarith
  have hdu : d ≤ 2 := by nlinarith
  subst hd
  interval_cases d
  · -- d = -2
    have hδ2 : δ ≤ 2 := by linarith
    have hb := cbound hH heq (-2) 1 (by linarith) (by linarith)
    have hc' : c = -1 ∨ c = 0 := by omega
    rcases hc' with rfl | rfl
    · right; right
      have : δ = 2 := by omega
      refine ⟨by omega, by omega, by ring⟩
    · exfalso; omega
  · -- d = -1
    have hδ2 : δ ≤ 5 := by linarith
    have hb := cbound hH heq (-1) 1 (by linarith) (by linarith)
    have hc0 : c = 0 := by omega
    subst hc0
    have hx' : x = 2 * δ + 1 := by linarith
    have hq' : q = δ := by omega
    have h1 : 1 ≤ q := by omega
    have h5 : q ≤ 5 := by omega
    subst hx' hq'
    have hy' : 30 * k + 1 + -1 = 30 * k := by ring
    rw [hy'] at hcop ⊢
    interval_cases q
    · exact absurd hcop (not_coprime_of_dvd (p := 3) (by norm_num) (by norm_num) ⟨10 * k, by ring⟩)
    · exact absurd hcop (not_coprime_of_dvd (p := 5) (by norm_num) (by norm_num) ⟨6 * k, by ring⟩)
    · left
      refine ⟨rfl, by norm_num, rfl, ?_⟩
      rintro ⟨j, rfl⟩
      exact not_coprime_of_dvd (p := 7) (by norm_num) (by norm_num) ⟨30 * j, by ring⟩ hcop
    · exact absurd hcop (not_coprime_of_dvd (p := 3) (by norm_num) (by norm_num) ⟨10 * k, by ring⟩)
    · right; left
      refine ⟨rfl, by norm_num, rfl, ?_⟩
      rintro ⟨j, rfl⟩
      exact not_coprime_of_dvd (p := 11) (by norm_num) (by norm_num) ⟨30 * j, by ring⟩ hcop
  · -- d = 0
    have hb := cbound hH heq (-1) 1 (by linarith) (by linarith)
    have hc0 : c = 0 := by omega
    subst hc0
    exfalso; omega
  · -- d = 1
    have hb := cbound hH heq (-1) 2 (by linarith) (by linarith)
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl
    · exfalso; omega
    · exfalso
      exact not_coprime_of_dvd (p := 2) (by norm_num) ⟨q, by omega⟩ ⟨15 * k + 1, by ring⟩ hcop
  · -- d = 2
    have hδ2 : δ ≤ 2 := by linarith
    have hb := cbound hH heq (-1) 3 (by linarith) (by linarith)
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc' with rfl | rfl | rfl
    · exfalso; omega
    · exfalso
      have hx' : x = 12 * k := by omega
      exact not_coprime_of_dvd (p := 3) (by norm_num) ⟨4 * k, by omega⟩ ⟨10 * k + 1, by ring⟩ hcop
    · exfalso; omega

/-- The core estimate: if `[0, R] ⊆ hA` with `R ≥ N - 6`, then `A` is one of the three
surviving triples and `R` is at most the corresponding value. -/
theorem core {h : ℕ} {k q x y R : ℤ} (hh : (h : ℤ) = 60 * k - 1) (hk : 1 ≤ k) (hq : 0 < q)
    (hx : 0 < x) (hxy : x < y) (hcov : Covers h {-q, x - q, y - q} R)
    (hR : 900 * k ^ 2 + 60 * k - 1 - 6 ≤ R) :
    (q = 3 ∧ x = 7 ∧ y = 30 * k ∧ ¬ (7 : ℤ) ∣ k ∧ R ≤ 900 * k ^ 2 + 60 * k - 1 - 4) ∨
      (q = 5 ∧ x = 11 ∧ y = 30 * k ∧ ¬ (11 : ℤ) ∣ k ∧ R ≤ 900 * k ^ 2 + 60 * k - 1 - 6) ∨
      (q = 10 * k ∧ x = 20 * k + 2 ∧ y = 30 * k - 1 ∧ R ≤ 900 * k ^ 2 + 60 * k - 1 - 6) := by
  have hR' : (h : ℤ) + 1 ≤ R := by rw [hh]; nlinarith
  obtain ⟨hcop, hP, hU⟩ := criterion_of_covers hx hxy hcov hR'
  rw [hh] at hP hU
  have hdef : (y - 30 * k - 1) ^ 2 + ((60 * k - 1) * q - (x - 1) * (y - 1)) ≤ 6 := by
    nlinarith
  rcases classify k q x y hk hq hx hxy hcop hP hdef with
    ⟨rfl, rfl, rfl, h7⟩ | ⟨rfl, rfl, rfl, h11⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl, h7, by nlinarith⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, h11, by nlinarith⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, by nlinarith⟩)

theorem sort3 (a b c : ℤ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p r w : ℤ, p < r ∧ r < w ∧ ({a, b, c} : Finset ℤ) = {p, r, w} := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3 <;>
    first
    | exact ⟨a, b, c, by omega, by omega, rfl⟩
    | exact ⟨a, c, b, by omega, by omega, by ext; simp; tauto⟩
    | exact ⟨b, a, c, by omega, by omega, by ext; simp; tauto⟩
    | exact ⟨b, c, a, by omega, by omega, by ext; simp; tauto⟩
    | exact ⟨c, a, b, by omega, by omega, by ext; simp; tauto⟩
    | exact ⟨c, b, a, by omega, by omega, by ext; simp; tauto⟩

/-- Every admissible set can be written as `{-q, x - q, y - q}` with `q > 0`, `0 < x < y`. -/
theorem normal_form {A : Finset ℤ} (hA : Admissible A) :
    ∃ q x y : ℤ, 0 < q ∧ 0 < x ∧ x < y ∧ A = {-q, x - q, y - q} := by
  obtain ⟨hcard, m, hm, hneg⟩ := hA
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  obtain ⟨p, r, w, h1, h2, he⟩ := sort3 a b c hab hac hbc
  rw [he] at hm ⊢
  have hp : p < 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> omega
  refine ⟨-p, r - p, w - p, by omega, by omega, by omega, ?_⟩
  simp

theorem cast_h (k : ℕ) (hk : 0 < k) : ((60 * k - 1 : ℕ) : ℤ) = 60 * (k : ℤ) - 1 := by
  omega

theorem stohrN_eq (k : ℕ) (hk : 0 < k) :
    stohrN (60 * k - 1) = 900 * (k : ℤ) ^ 2 + 60 * k - 1 := by
  unfold stohrN
  rw [cast_h k hk]
  have : (60 * (k : ℤ) - 1) ^ 2 + 6 * (60 * k - 1) + 1 = 4 * (900 * k ^ 2 + 60 * k - 1) := by
    ring
  rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem natdvd_iff (p k : ℕ) : (p : ℤ) ∣ (k : ℤ) ↔ p ∣ k := Int.natCast_dvd_natCast

/-- The upper bound together with the shape of every near-extremal set. -/
theorem upper (k : ℕ) (hk : 0 < k) {A : Finset ℤ} (hA : Admissible A) {R : ℤ}
    (hcov : Covers (60 * k - 1) A R) (hR : stohrN (60 * k - 1) - 6 ≤ R) :
    (A = {-3, 4, 30 * (k : ℤ) - 3} ∧ ¬ 7 ∣ k ∧ R ≤ stohrN (60 * k - 1) - 4) ∨
      (A = {-5, 6, 30 * (k : ℤ) - 5} ∧ ¬ 11 ∣ k ∧ R ≤ stohrN (60 * k - 1) - 6) ∨
      (A = {-(10 * (k : ℤ)), 10 * (k : ℤ) + 2, 20 * (k : ℤ) - 1} ∧ R ≤ stohrN (60 * k - 1) - 6) := by
  obtain ⟨q, x, y, hq, hx, hxy, rfl⟩ := normal_form hA
  rw [stohrN_eq k hk] at hR ⊢
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  rcases core (cast_h k hk) hk1 hq hx hxy hcov hR with
    ⟨rfl, rfl, rfl, h7, hle⟩ | ⟨rfl, rfl, rfl, h11, hle⟩ | ⟨rfl, rfl, rfl, hle⟩
  · refine Or.inl ⟨by norm_num, fun h => h7 ?_, hle⟩
    exact_mod_cast (natdvd_iff 7 k).2 h
  · refine Or.inr (Or.inl ⟨by norm_num, fun h => h11 ?_, hle⟩)
    exact_mod_cast (natdvd_iff 11 k).2 h
  · refine Or.inr (Or.inr ⟨?_, hle⟩)
    rw [show 20 * (k : ℤ) + 2 - 10 * k = 10 * k + 2 by ring,
      show 30 * (k : ℤ) - 1 - 10 * k = 20 * k - 1 by ring]

theorem coprime_prime_mul (p : ℕ) (hp : p.Prime) (k : ℕ) (hpk : ¬ p ∣ k)
    (hp30 : IsCoprime (p : ℤ) 30) : IsCoprime (p : ℤ) (30 * (k : ℤ)) := by
  refine hp30.mul_right ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ?_)
  rw [natdvd_iff]; exact hpk

theorem witness1 (k : ℕ) (hk : 0 < k) (h7 : ¬ 7 ∣ k) :
    Covers (60 * k - 1) {-3, 4, 30 * (k : ℤ) - 3} (stohrN (60 * k - 1) - 4) := by
  have hcop : IsCoprime (7 : ℤ) (30 * (k : ℤ)) :=
    coprime_prime_mul 7 (by norm_num) k h7 ⟨13, -3, by norm_num⟩
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hc := covers_of_criterion (60 * k - 1) 3 7 (30 * k) (by norm_num) (by omega) hcop
    (by rw [cast_h k hk]; nlinarith)
  rw [show (-3 : ℤ) = -(3 : ℤ) by norm_num, show (4 : ℤ) = 7 - 3 by norm_num, stohrN_eq k hk]
  exact hc.mono (le_of_eq (by rw [cast_h k hk]; ring))

theorem witness2 (k : ℕ) (hk : 0 < k) (h11 : ¬ 11 ∣ k) :
    Covers (60 * k - 1) {-5, 6, 30 * (k : ℤ) - 5} (stohrN (60 * k - 1) - 6) := by
  have hcop : IsCoprime (11 : ℤ) (30 * (k : ℤ)) :=
    coprime_prime_mul 11 (by norm_num) k h11 ⟨11, -4, by norm_num⟩
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hc := covers_of_criterion (60 * k - 1) 5 11 (30 * k) (by norm_num) (by omega) hcop
    (by rw [cast_h k hk]; nlinarith)
  rw [show (-5 : ℤ) = -(5 : ℤ) by norm_num, show (6 : ℤ) = 11 - 5 by norm_num, stohrN_eq k hk]
  exact hc.mono (le_of_eq (by rw [cast_h k hk]; ring))

theorem witness3 (k : ℕ) (hk : 0 < k) :
    Covers (60 * k - 1) {-(10 * (k : ℤ)), 10 * (k : ℤ) + 2, 20 * (k : ℤ) - 1} (stohrN (60 * k - 1) - 6) := by
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h2 : IsCoprime (2 : ℤ) (30 * k - 1) := ⟨15 * k, -1, by ring⟩
  have h8 : IsCoprime (3 * (20 * (k : ℤ) + 2) - 2 * (30 * k - 1)) (30 * k - 1) := by
    rw [show 3 * (20 * (k : ℤ) + 2) - 2 * (30 * k - 1) = 2 ^ 3 by ring]
    exact h2.pow_left
  have hcop : IsCoprime (20 * (k : ℤ) + 2) (30 * k - 1) := by
    obtain ⟨u, v, huv⟩ := h8
    exact ⟨3 * u, v - 2 * u, by linear_combination huv⟩
  have hc := covers_of_criterion (60 * k - 1) (10 * k) (20 * k + 2) (30 * k - 1)
    (by omega) (by omega) hcop (by rw [cast_h k hk]; nlinarith)
  rw [show 10 * (k : ℤ) + 2 = 20 * k + 2 - 10 * k by ring,
    show 20 * (k : ℤ) - 1 = 30 * k - 1 - 10 * k by ring, stohrN_eq k hk]
  exact hc.mono (le_of_eq (by rw [cast_h k hk]; ring))

theorem admissible_of (a b c : ℤ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a < 0) :
    Admissible {a, b, c} :=
  ⟨Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩, a, by simp, ha⟩

theorem adm1 (k : ℕ) (hk : 0 < k) : Admissible {-3, 4, 30 * (k : ℤ) - 3} :=
  admissible_of _ _ _ (by norm_num) (by omega) (by omega) (by norm_num)

theorem adm2 (k : ℕ) (hk : 0 < k) : Admissible {-5, 6, 30 * (k : ℤ) - 5} :=
  admissible_of _ _ _ (by norm_num) (by omega) (by omega) (by norm_num)

theorem adm3 (k : ℕ) (hk : 0 < k) : Admissible {-(10 * (k : ℤ)), 10 * (k : ℤ) + 2, 20 * (k : ℤ) - 1} :=
  admissible_of _ _ _ (by omega) (by omega) (by omega) (by omega)

/-! ## Main theorems -/

/-- `M(60k - 1) = N - 4` when `7 ∤ k`, where `N = ⌊(h² + 6h + 1)/4⌋`. -/
theorem M_eq_of_not_seven_dvd (k : ℕ) (hk : 0 < k) (h7 : ¬ 7 ∣ k) :
    IsGreatest (rangeValues (60 * k - 1)) (stohrN (60 * k - 1) - 4) := by
  refine ⟨⟨_, adm1 k hk, witness1 k hk h7⟩, ?_⟩
  rintro R ⟨A, hA, hc⟩
  by_cases hR : stohrN (60 * k - 1) - 6 ≤ R
  · rcases upper k hk hA hc hR with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> linarith
  · linarith

/-- `M(60k - 1) = N - 6` when `7 ∣ k`. -/
theorem M_eq_of_seven_dvd (k : ℕ) (hk : 0 < k) (h7 : 7 ∣ k) :
    IsGreatest (rangeValues (60 * k - 1)) (stohrN (60 * k - 1) - 6) := by
  refine ⟨⟨_, adm3 k hk, witness3 k hk⟩, ?_⟩
  rintro R ⟨A, hA, hc⟩
  by_cases hR : stohrN (60 * k - 1) - 6 ≤ R
  · rcases upper k hk hA hc hR with ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · exact absurd h7 h
    · exact h
    · exact h
  · linarith

theorem isRange_iff_covers {h : ℕ} {M : ℤ} (hM : IsGreatest (rangeValues h) M)
    {A : Finset ℤ} (hA : Admissible A) : IsRange h A M ↔ Covers h A M :=
  ⟨fun hr => hr.1, fun hc => ⟨hc, fun _ hR => hM.2 ⟨A, hA, hR⟩⟩⟩

/-- Extremal sets when `7 ∤ k`: `ℓ_h(A) = M(h) = N - 4` iff `A = {-3, 4, 30k - 3}`. -/
theorem extremal_iff_of_not_seven_dvd (k : ℕ) (hk : 0 < k) (h7 : ¬ 7 ∣ k)
    (A : Finset ℤ) (hA : Admissible A) :
    IsRange (60 * k - 1) A (stohrN (60 * k - 1) - 4) ↔ A = {-3, 4, 30 * (k : ℤ) - 3} := by
  rw [isRange_iff_covers (M_eq_of_not_seven_dvd k hk h7) hA]
  constructor
  · intro hc
    rcases upper k hk hA hc (by linarith) with ⟨hA', -, -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · exact hA'
    · linarith
    · linarith
  · rintro rfl
    exact witness1 k hk h7

/-- Extremal sets when `7 ∣ k`: `ℓ_h(A) = M(h) = N - 6` iff
`A = {-10k, 10k + 2, 20k - 1}`, or `11 ∤ k` and `A = {-5, 6, 30k - 5}`. -/
theorem extremal_iff_of_seven_dvd (k : ℕ) (hk : 0 < k) (h7 : 7 ∣ k)
    (A : Finset ℤ) (hA : Admissible A) :
    IsRange (60 * k - 1) A (stohrN (60 * k - 1) - 6) ↔
      A = {-(10 * (k : ℤ)), 10 * (k : ℤ) + 2, 20 * (k : ℤ) - 1} ∨
        (¬ 11 ∣ k ∧ A = {-5, 6, 30 * (k : ℤ) - 5}) := by
  rw [isRange_iff_covers (M_eq_of_seven_dvd k hk h7) hA]
  constructor
  · intro hc
    rcases upper k hk hA hc le_rfl with ⟨-, h, -⟩ | ⟨hA', h11, -⟩ | ⟨hA', -⟩
    · exact absurd h7 h
    · exact Or.inr ⟨h11, hA'⟩
    · exact Or.inl hA'
  · rintro (rfl | ⟨h11, rfl⟩)
    · exact witness3 k hk
    · exact witness2 k hk h11

/-- The full theorem for `h = 60k - 1`, `k ≥ 1`: the value of `M(h)` and every extremal set. -/
theorem main_theorem (k : ℕ) (hk : 0 < k) :
    (¬ 7 ∣ k →
      IsGreatest (rangeValues (60 * k - 1)) (stohrN (60 * k - 1) - 4) ∧
      ∀ A : Finset ℤ, Admissible A →
        (IsRange (60 * k - 1) A (stohrN (60 * k - 1) - 4) ↔ A = {-3, 4, 30 * (k : ℤ) - 3})) ∧
    (7 ∣ k →
      IsGreatest (rangeValues (60 * k - 1)) (stohrN (60 * k - 1) - 6) ∧
      ∀ A : Finset ℤ, Admissible A →
        (IsRange (60 * k - 1) A (stohrN (60 * k - 1) - 6) ↔
          A = {-(10 * (k : ℤ)), 10 * (k : ℤ) + 2, 20 * (k : ℤ) - 1} ∨
            (¬ 11 ∣ k ∧ A = {-5, 6, 30 * (k : ℤ) - 5}))) :=
  ⟨fun h7 => ⟨M_eq_of_not_seven_dvd k hk h7, extremal_iff_of_not_seven_dvd k hk h7⟩,
    fun h7 => ⟨M_eq_of_seven_dvd k hk h7, extremal_iff_of_seven_dvd k hk h7⟩⟩

/-- Sanity check: `N = 959` for `h = 59`, so `M(59) = N - 4 = 955` as in the written examples. -/
example : stohrN 59 = 959 := by decide

end SignedThreeStamp
