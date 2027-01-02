import Conjectures.Erdos124Powers.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The surplus of a family with `σ ≥ 1`

* `surplus` — `prefix-density.md`, "Application to Erdős 124": if `σ(D) ≥ 1`, the labels of value
  below any `x` have total at least `x - ∑_{d ∈ D} d^s/(d-1)`, also for the first label of a tie.
* `total_upper` — the total of the labels of value at most `x` is at most `∑_d d x/(d-1)`.
* `cover_finset` and `labelSums_boundedGaps` — consequently `P(D)` has bounded gaps whenever
  `σ(D) ≥ 1` (no gcd hypothesis).
* `refSurplus_ge` — `translations.md`, Section 3: the reference surplus
  `F₀(m) = σ + ∑_a ∑_{a^i < m} a^i - m` satisfies `F₀(m) ≥ σ ≥ 1` for every `m ≥ 2` when
  `gcd(D) = 1` and `σ ≥ 1`.
* `not_banachNull_of_gcd_ne_one` — failure of `gcd(D) = 1` leaves an omitted residue class, so
  the density-one conclusion fails.
-/

namespace Erdos124Powers

open Finset

/-- Labels `(d, j)`, `d ∈ D`, `j ≥ s`, of value below `x`. -/
def labelsBelow (D : Finset ℕ) (s x : ℕ) : Finset (ℕ × ℕ) :=
  (D ×ˢ range x).filter fun p => s ≤ p.2 ∧ p.1 ^ p.2 < x

lemma lt_of_pow_lt {d j x : ℕ} (hd : 2 ≤ d) (h : d ^ j < x) : j < x :=
  (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hd j) |>.trans h

lemma mem_labelsBelow {D : Finset ℕ} {s x : ℕ} (hD : ∀ d ∈ D, 2 ≤ d) {p : ℕ × ℕ} :
    p ∈ labelsBelow D s x ↔ p.1 ∈ D ∧ s ≤ p.2 ∧ p.1 ^ p.2 < x := by
  simp only [labelsBelow, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, h3, h4⟩; exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h3, h4⟩; exact ⟨⟨h1, lt_of_pow_lt (hD _ h1) h4⟩, h3, h4⟩

/-- The constant `∑_{d ∈ D} d^s / (d-1)`. -/
def surplusConst (D : Finset ℕ) (s : ℕ) : ℚ := ∑ d ∈ D, (d : ℚ) ^ s / ((d : ℚ) - 1)

lemma sum_labelsBelow (D : Finset ℕ) (s x : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ p ∈ labelsBelow D s x, f p.1 p.2 =
      ∑ d ∈ D, ∑ j ∈ (range x).filter (fun j => s ≤ j ∧ d ^ j < x), f d j := by
  rw [labelsBelow, sum_filter, sum_product]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_filter]

/-- One ray: `x ≤ (d-1) ∑_{s ≤ j, d^j < x} d^j + d^s`. -/
lemma ray_lower (d s x : ℕ) (hd : 2 ≤ d) :
    (x : ℚ) ≤ ((d : ℚ) - 1) * ∑ j ∈ (range x).filter (fun j => s ≤ j ∧ d ^ j < x), (d : ℚ) ^ j +
      (d : ℚ) ^ s := by
  have hex : ∃ j, s ≤ j ∧ x ≤ d ^ j :=
    ⟨max s x, le_max_left _ _, (Nat.lt_two_pow_self (n := x)).le.trans
      ((Nat.pow_le_pow_left hd x).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))⟩
  classical
  set J := Nat.find hex
  have hJ : s ≤ J ∧ x ≤ d ^ J := Nat.find_spec hex
  have hset : (range x).filter (fun j => s ≤ j ∧ d ^ j < x) = Ico s J := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨_, h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hJj
      push Not at hJj
      have : d ^ J ≤ d ^ j := Nat.pow_le_pow_right (by omega) hJj
      omega
    · rintro ⟨h1, h2⟩
      have hmin := Nat.find_min hex h2
      push Not at hmin
      have h3 := hmin h1
      exact ⟨lt_of_pow_lt hd h3, h1, h3⟩
  rw [hset]
  have hgeom := geom_sum_Ico_mul (d : ℚ) hJ.1
  have hxJ : (x : ℚ) ≤ (d : ℚ) ^ J := by exact_mod_cast hJ.2
  rw [mul_comm] at hgeom
  linarith

/-- **Surplus at every coin.** If `σ(D) ≥ 1`, the labels of value below `x` have total at least
`x - ∑_d d^s/(d-1)`. -/
theorem surplus (D : Finset ℕ) (s : ℕ) (hD : ∀ d ∈ D, 2 ≤ d) (hσ : 1 ≤ sigma D) (x : ℕ) :
    (x : ℚ) - surplusConst D s ≤ ∑ p ∈ labelsBelow D s x, ((p.1 : ℚ) ^ p.2) := by
  rw [sum_labelsBelow D s x (fun d j => (d : ℚ) ^ j)]
  have hray : ∀ d ∈ D, ((x : ℚ) - (d : ℚ) ^ s) / ((d : ℚ) - 1) ≤
      ∑ j ∈ (range x).filter (fun j => s ≤ j ∧ d ^ j < x), (d : ℚ) ^ j := by
    intro d hd
    have hd1 : (0 : ℚ) < (d : ℚ) - 1 := by
      have : (2 : ℚ) ≤ d := by exact_mod_cast hD d hd
      linarith
    rw [div_le_iff₀ hd1]
    have := ray_lower d s x (hD d hd)
    linarith
  calc (x : ℚ) - surplusConst D s ≤ x * sigma D - surplusConst D s := by
        have : (x : ℚ) ≤ x * sigma D := by
          have hx : (0 : ℚ) ≤ x := Nat.cast_nonneg _
          nlinarith
        linarith
    _ = ∑ d ∈ D, ((x : ℚ) - (d : ℚ) ^ s) / ((d : ℚ) - 1) := by
        rw [sigma, surplusConst, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun d _ => ?_
        ring
    _ ≤ _ := sum_le_sum hray

/-- One ray, upper bound: `∑_{j < m, d^j ≤ x} d^j ≤ d x/(d-1)`. -/
lemma ray_upper (d x : ℕ) (hd : 2 ≤ d) :
    ∀ m, ∑ j ∈ (range m).filter (fun j => d ^ j ≤ x), (d : ℚ) ^ j ≤ d * x / ((d : ℚ) - 1) := by
  have hd1 : (0 : ℚ) < (d : ℚ) - 1 := by
    have : (2 : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have hnn : (0 : ℚ) ≤ d * x / ((d : ℚ) - 1) := by
    have : (0 : ℚ) ≤ d * x := by positivity
    positivity
  intro m
  induction m with
  | zero => simpa using hnn
  | succ m ih =>
    by_cases hm : d ^ m ≤ x
    · have hall : (range (m + 1)).filter (fun j => d ^ j ≤ x) = range (m + 1) := by
        apply filter_true_of_mem
        intro j hj
        exact (Nat.pow_le_pow_right (by omega) (by simpa [Nat.lt_succ_iff] using hj)).trans hm
      have hd1' : (d : ℚ) ≠ 1 := ne_of_gt (show (d : ℚ) > 1 by linarith)
      rw [hall, geom_sum_eq hd1']
      rw [div_le_div_iff_of_pos_right hd1, pow_succ]
      have : ((d : ℚ) ^ m) ≤ x := by exact_mod_cast hm
      have hd0 : (0 : ℚ) ≤ d := Nat.cast_nonneg _
      nlinarith
    · simp only [range_add_one, filter_insert, hm, ↓reduceIte]
      exact ih

/-- **Total through a coin.** The labels of value at most `x` have total at most
`(∑_d d/(d-1)) x`. -/
theorem total_upper (D : Finset ℕ) (s : ℕ) (hD : ∀ d ∈ D, 2 ≤ d) (x : ℕ) :
    ∑ p ∈ labelsBelow D s (x + 1), ((p.1 : ℚ) ^ p.2) ≤
      (∑ d ∈ D, (d : ℚ) / ((d : ℚ) - 1)) * x := by
  rw [sum_labelsBelow D s (x + 1) (fun d j => (d : ℚ) ^ j), sum_mul]
  refine sum_le_sum fun d hd => ?_
  calc ∑ j ∈ (range (x + 1)).filter (fun j => s ≤ j ∧ d ^ j < x + 1), (d : ℚ) ^ j
      ≤ ∑ j ∈ (range (x + 1)).filter (fun j => d ^ j ≤ x), (d : ℚ) ^ j := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj; simp only [mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩
        · intros; positivity
    _ ≤ d * x / ((d : ℚ) - 1) := ray_upper d x (hD d hd) _
    _ = (d : ℚ) / ((d : ℚ) - 1) * x := by ring

/-! ## Bounded gaps -/

/-- **Covering by subset sums of a finite family of labels.** If every label is at most `c`
plus the total of the strictly smaller labels, every `y < ∑ F + c` lies in `[z, z + c)` for a
subset sum `z`. -/
theorem cover_finset {α : Type*} [DecidableEq α] (val : α → ℕ) (c : ℕ) (F : Finset α)
    (hF : ∀ p ∈ F, val p ≤ c + ∑ q ∈ F.filter (fun q => val q < val p), val q) :
    ∀ y, y < ∑ q ∈ F, val q + c → ∃ G ⊆ F, ∑ q ∈ G, val q ≤ y ∧ y < ∑ q ∈ G, val q + c := by
  induction F using Finset.induction_on_max_value val with
  | empty =>
    intro y hy
    exact ⟨∅, subset_refl _, by simp, by simpa using hy⟩
  | insert ℓ F hℓ hmax ih =>
    have hF' : ∀ p ∈ F, val p ≤ c + ∑ q ∈ F.filter (fun q => val q < val p), val q := by
      intro p hp
      have := hF p (mem_insert_of_mem hp)
      rwa [filter_insert, ite_eq_right_of_eq_false _ _ (eq_false (by have := hmax p hp; omega))] at this
    intro y hy
    rw [sum_insert hℓ] at hy
    by_cases hlt : y < ∑ q ∈ F, val q + c
    · obtain ⟨G, hG, h1, h2⟩ := ih hF' y hlt
      exact ⟨G, hG.trans (subset_insert _ _), h1, h2⟩
    · have hℓle : val ℓ ≤ c + ∑ q ∈ F, val q := by
        have := hF ℓ (mem_insert_self _ _)
        rw [filter_insert, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _))] at this
        exact this.trans (by gcongr; exact filter_subset _ _)
      obtain ⟨G, hG, h1, h2⟩ := ih hF' (y - val ℓ) (by omega)
      have hℓG : ℓ ∉ G := fun h => hℓ (hG h)
      refine ⟨insert ℓ G, insert_subset_insert _ hG, ?_, ?_⟩ <;> rw [sum_insert hℓG] <;> omega

/-- **Bounded gaps for `σ ≥ 1`.** If `σ(D) ≥ 1`, then `P(D)` has bounded gaps, at every
cutoff `s`, with no gcd hypothesis. The gap bound is `⌈∑_d d^s/(d-1)⌉`. -/
theorem labelSums_boundedGaps (D : Finset ℕ) (s : ℕ) (hD : ∀ d ∈ D, 2 ≤ d)
    (hσ : 1 ≤ sigma D) : ∀ y, ∃ z ∈ labelSums D s, z ≤ y ∧ y < z + ⌈surplusConst D s⌉₊ := by
  intro y
  set c := ⌈surplusConst D s⌉₊
  have hc : surplusConst D s ≤ c := Nat.le_ceil _
  set F := labelsBelow D s (y + 1)
  let val : ℕ × ℕ → ℕ := fun p => p.1 ^ p.2
  have hF : ∀ p ∈ F, val p ≤ c + ∑ q ∈ F.filter (fun q => val q < val p), val q := by
    intro p hp
    have hp' := (mem_labelsBelow hD).1 hp
    have hsub : labelsBelow D s (val p) ⊆ F.filter (fun q => val q < val p) := by
      intro q hq
      have hq' := (mem_labelsBelow hD).1 hq
      refine mem_filter.2 ⟨(mem_labelsBelow hD).2 ⟨hq'.1, hq'.2.1, ?_⟩, hq'.2.2⟩
      have : val p < y + 1 := hp'.2.2
      have : q.1 ^ q.2 < val p := hq'.2.2
      omega
    have h1 := surplus D s hD hσ (val p)
    have h2 : ∑ q ∈ labelsBelow D s (val p), ((q.1 : ℚ) ^ q.2) ≤
        ((∑ q ∈ F.filter (fun q => val q < val p), val q : ℕ) : ℚ) := by
      have e : ((∑ q ∈ F.filter (fun q => val q < val p), val q : ℕ) : ℚ) =
          ∑ q ∈ F.filter (fun q => val q < val p), ((q.1 : ℚ) ^ q.2) := by
        simp [val]
      rw [e]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have : (val p : ℚ) ≤ c + ((∑ q ∈ F.filter (fun q => val q < val p), val q : ℕ) : ℚ) := by
      linarith
    exact_mod_cast this
  have hy : y < ∑ q ∈ F, val q + c := by
    have h1 := surplus D s hD hσ (y + 1)
    have e : ((∑ q ∈ F, val q : ℕ) : ℚ) = ∑ p ∈ labelsBelow D s (y + 1), ((p.1 : ℚ) ^ p.2) := by
      simp [val, F]
    have : ((y + 1 : ℕ) : ℚ) ≤ ((∑ q ∈ F, val q : ℕ) : ℚ) + c := by
      rw [e]; push_cast at h1 ⊢; linarith
    have : y + 1 ≤ ∑ q ∈ F, val q + c := by exact_mod_cast this
    omega
  obtain ⟨G, hG, h1, h2⟩ := cover_finset val c F hF y hy
  refine ⟨∑ q ∈ G, val q, ⟨G, fun p hp => ?_, rfl⟩, h1, h2⟩
  have := (mem_labelsBelow hD).1 (hG hp)
  exact ⟨this.1, this.2.1⟩

/-! ## The reference surplus -/

/-- `F₀(m) = σ + ∑_{a ∈ D} ∑_{i ≥ 0, a^i < m} a^i - m` (`translations.md`, Section 3). -/
def refSurplus (D : Finset ℕ) (m : ℕ) : ℚ :=
  sigma D + ∑ a ∈ D, ∑ i ∈ (range m).filter (fun i => a ^ i < m), (a : ℚ) ^ i - m

/-- One ray of the reference family: `1/(a-1) + ∑_{a^i < m} a^i = P_a(m)/(a-1)` where
`P_a(m) ≥ m` is the least power of `a` that is at least `m`. -/
lemma ref_ray (a m : ℕ) (ha : 2 ≤ a) : ∃ J : ℕ, m ≤ a ^ J ∧ (2 ≤ m → 1 ≤ J) ∧
    1 / ((a : ℚ) - 1) + ∑ i ∈ (range m).filter (fun i => a ^ i < m), (a : ℚ) ^ i =
      (a : ℚ) ^ J / ((a : ℚ) - 1) := by
  have hex : ∃ j, m ≤ a ^ j :=
    ⟨m, (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left ha m)⟩
  classical
  set J := Nat.find hex
  have hJ : m ≤ a ^ J := Nat.find_spec hex
  have hset : (range m).filter (fun i => a ^ i < m) = range J := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, h⟩
      by_contra hJj
      push Not at hJj
      have : a ^ J ≤ a ^ j := Nat.pow_le_pow_right (by omega) hJj
      omega
    · intro h
      have hmin := Nat.find_min hex h
      push Not at hmin
      exact ⟨lt_of_pow_lt ha hmin, hmin⟩
  refine ⟨J, hJ, fun hm2 => ?_, ?_⟩
  · by_contra h0
    have : J = 0 := by omega
    rw [this, pow_zero] at hJ
    omega
  · have h2a : (2 : ℚ) ≤ a := by exact_mod_cast ha
    rw [hset, geom_sum_eq (ne_of_gt (show (a : ℚ) > 1 by linarith))]
    have hd1 : (a : ℚ) - 1 ≠ 0 := by linarith
    field_simp
    ring

/-- **The reference surplus is at least `σ`.** If `gcd(D) = 1` and `σ(D) ≥ 1`, then
`F₀(m) ≥ σ(D) ≥ 1` for every integer `m ≥ 2`. -/
theorem refSurplus_ge (D : Finset ℕ) (hD : ∀ d ∈ D, 2 ≤ d) (hg : D.gcd id = 1)
    (hσ : 1 ≤ sigma D) (m : ℕ) (hm : 2 ≤ m) : sigma D ≤ refSurplus D m := by
  have hray : ∀ a ∈ D, ∃ J : ℕ, m ≤ a ^ J ∧ 1 ≤ J ∧
      1 / ((a : ℚ) - 1) + ∑ i ∈ (range m).filter (fun i => a ^ i < m), (a : ℚ) ^ i =
        (a : ℚ) ^ J / ((a : ℚ) - 1) := by
    intro a ha
    obtain ⟨J, h1, h2, h3⟩ := ref_ray a m (hD a ha)
    exact ⟨J, h1, h2 (by omega), h3⟩
  choose! J hJm hJ1 hJeq using hray
  have hpos : ∀ a ∈ D, (0 : ℚ) < (a : ℚ) - 1 := fun a ha => by
    have : (2 : ℚ) ≤ a := by exact_mod_cast hD a ha
    linarith
  -- decomposition `F₀ = ∑ (P_a - m)/(a-1) + (σ - 1) m`
  have hdecomp : refSurplus D m =
      ∑ a ∈ D, (((a : ℚ) ^ J a - m) / ((a : ℚ) - 1)) + (sigma D - 1) * m := by
    have : ∑ a ∈ D, (1 / ((a : ℚ) - 1) +
        ∑ i ∈ (range m).filter (fun i => a ^ i < m), (a : ℚ) ^ i) =
        ∑ a ∈ D, (a : ℚ) ^ J a / ((a : ℚ) - 1) := sum_congr rfl hJeq
    rw [sum_add_distrib] at this
    rw [refSurplus, sigma] at *
    have e : ∑ a ∈ D, (((a : ℚ) ^ J a - m) / ((a : ℚ) - 1)) =
        ∑ a ∈ D, (a : ℚ) ^ J a / ((a : ℚ) - 1) - m * ∑ a ∈ D, 1 / ((a : ℚ) - 1) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      ring
    rw [e]
    linarith
  have hterm : ∀ a ∈ D, (0 : ℚ) ≤ ((a : ℚ) ^ J a - m) / ((a : ℚ) - 1) := by
    intro a ha
    have : (m : ℚ) ≤ (a : ℚ) ^ J a := by exact_mod_cast hJm a ha
    exact div_nonneg (by linarith) (hpos a ha).le
  have hsumnn := sum_nonneg hterm
  -- the integer part
  set N : ℤ := ((∑ a ∈ D, ∑ i ∈ (range m).filter (fun i => a ^ i < m), a ^ i : ℕ) : ℤ) - m
  have hN : refSurplus D m = sigma D + N := by
    simp only [refSurplus, N]; push_cast; ring
  have hmr : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hN0 : 0 ≤ N := by
    rcases eq_or_lt_of_le hσ with h1 | h1
    · -- `σ = 1`
      have hge : (0 : ℚ) ≤ refSurplus D m := by rw [hdecomp, ← h1]; simpa using hsumnn
      have hNm1 : -1 ≤ N := by
        have : (-1 : ℚ) ≤ N := by rw [hN, ← h1] at hge; linarith
        exact_mod_cast this
      by_contra hneg
      have hNeq : N = -1 := by omega
      have hzero : ∑ a ∈ D, (((a : ℚ) ^ J a - m) / ((a : ℚ) - 1)) = 0 := by
        have h2 : refSurplus D m = 0 := by rw [hN, hNeq, ← h1]; push_cast; ring
        rw [hdecomp, ← h1] at h2; simpa using h2
      have heach := (sum_eq_zero_iff_of_nonneg hterm).1 hzero
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      have hpa : ∀ a ∈ D, p ∣ a := by
        intro a ha
        have h0 := heach a ha
        rw [div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · have : (a : ℚ) ^ J a = m := by linarith
          have : a ^ J a = m := by exact_mod_cast this
          exact hp.dvd_of_dvd_pow (this ▸ hpm)
        · exact absurd h0 (hpos a ha).ne'
      have : p ∣ D.gcd id := dvd_gcd fun a ha => hpa a ha
      rw [hg] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    · -- `σ > 1`
      have hge : (sigma D - 1) * 2 ≤ refSurplus D m := by
        rw [hdecomp]; nlinarith
      have : (-1 : ℚ) < N := by rw [hN] at hge; linarith
      have : (-1 : ℤ) < N := by exact_mod_cast this
      omega
  rw [hN]
  have : (0 : ℚ) ≤ N := by exact_mod_cast hN0
  linarith

/-! ## The gcd condition is necessary -/

/-- If a common divisor `g ≥ 2` divides every base and `s ≥ 1`, the complement of `P(D)` does
not have upper Banach density zero. -/
theorem not_banachNull_of_dvd (D : Finset ℕ) (s g : ℕ) (hg : 2 ≤ g) (hdiv : ∀ d ∈ D, g ∣ d)
    (hs : 1 ≤ s) : ¬ ComplementBanachNull (labelSums D s) := by
  intro h
  have hmul : ∀ n ∈ labelSums D s, g ∣ n := by
    rintro n ⟨F, hF, rfl⟩
    refine dvd_sum fun p hp => ?_
    obtain ⟨h1, h2⟩ := hF p hp
    exact (hdiv _ h1).pow (by omega)
  obtain ⟨U, hU⟩ := h (1 / (2 * g)) (by positivity)
  set u := g * (U + 1)
  have hu := hU u (by simp only [u]; nlinarith) 0
  -- the points `g i + 1`, `i ≤ U`, are omitted
  have hsub : (((range (U + 1)).image fun i => g * i + 1 : Finset ℕ) : Set ℕ) ⊆
      Set.Ico 0 (0 + u) \ labelSums D s := by
    intro n hn
    simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hn
    obtain ⟨i, hi, rfl⟩ := hn
    refine ⟨⟨Nat.zero_le _, ?_⟩, fun hmem => ?_⟩
    · simp only [u, zero_add]; nlinarith
    · have h1 := hmul _ hmem
      have : g ∣ 1 := (Nat.dvd_add_right (dvd_mul_right g i)).1 h1
      have := Nat.le_of_dvd one_pos this
      omega
  have hcard := Set.ncard_le_ncard hsub (Set.finite_Ico _ _ |>.sdiff)
  rw [Set.ncard_coe_finset, card_image_of_injective _ (fun i j h => by
    simpa [Nat.mul_left_cancel_iff (by omega : 0 < g)] using h), card_range] at hcard
  have hgr : (0 : ℝ) < g := by positivity
  have : ((U + 1 : ℕ) : ℝ) ≤ 1 / (2 * g) * (g * (U + 1) : ℕ) := (Nat.cast_le.2 hcard).trans hu
  push_cast at this
  field_simp at this
  nlinarith

/-- **The gcd condition is necessary** for the density-one conclusion. -/
theorem not_banachNull_of_gcd_ne_one (D : Finset ℕ) (s : ℕ) (hD : ∀ d ∈ D, 2 ≤ d)
    (hg : D.gcd id ≠ 1) (hs : 1 ≤ s) : ¬ ComplementBanachNull (labelSums D s) := by
  by_cases h0 : D.gcd id = 0
  · have : D = ∅ := by
      rw [Finset.gcd_eq_zero_iff] at h0
      refine eq_empty_of_forall_notMem fun d hd => ?_
      have h1 := h0 d hd; have h2 := hD d hd; simp only [id] at h1; omega
    exact not_banachNull_of_dvd D s 2 le_rfl (by simp [this]) hs
  · exact not_banachNull_of_dvd D s (D.gcd id) (by omega) (fun d hd => gcd_dvd hd) hs

end Erdos124Powers
