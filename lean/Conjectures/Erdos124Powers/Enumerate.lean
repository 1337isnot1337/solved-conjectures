import Conjectures.Erdos124Powers.Prefix
import Conjectures.Erdos124Powers.Surplus
import Mathlib.Data.Nat.Nth

/-!
# Natural density of `P(D)` when `σ(D) ≥ 1` (`prefix-density.md`, "Application to Erdős 124")

The labels `(d, j)`, `d ∈ D`, `j ≥ s`, are listed in nondecreasing order of value, with ties
broken by the base (`labelSeq`).  The subset sums of this sequence are exactly `P(D)`
(`allSums_labelSeq`).  The surplus estimate gives the bounded overshoot `a_{n+1} ≤ S_n + c`,
even for the first label of a tie, and the upper estimate gives `S_n = O(a_n)`.  Part 3 of
the finite-prefix lemma then gives natural density (`labelSums_hasDensity`), without any gcd
hypothesis; bounded gaps make the density positive.  These are the positive densities
`α_A, α_B` used in `two-parts.md`.
-/

namespace Erdos124Powers

open Finset Filter Topology

section Enum

variable (D : Finset ℕ) (s : ℕ)

/-- The base of the ordering key. -/
def keyBase : ℕ := D.sup id + 1

/-- The key `d^j · B + d` orders labels by value, then by base. -/
def key (p : ℕ × ℕ) : ℕ := p.1 ^ p.2 * keyBase D + p.1

/-- Keys of labels. -/
def IsKey (k : ℕ) : Prop := ∃ p : ℕ × ℕ, (p.1 ∈ D ∧ s ≤ p.2) ∧ key D p = k

variable {D s}

lemma lt_keyBase {d : ℕ} (hd : d ∈ D) : d < keyBase D :=
  Nat.lt_succ_of_le (le_sup (f := id) hd)

lemma key_div {p : ℕ × ℕ} (hp : p.1 ∈ D) : key D p / keyBase D = p.1 ^ p.2 := by
  unfold key
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by unfold keyBase; omega),
    Nat.div_eq_of_lt (lt_keyBase hp), zero_add]

lemma key_mod {p : ℕ × ℕ} (hp : p.1 ∈ D) : key D p % keyBase D = p.1 := by
  unfold key
  rw [Nat.mul_add_mod_of_lt (lt_keyBase hp)]

lemma key_injOn {p q : ℕ × ℕ} (hD : ∀ d ∈ D, 2 ≤ d) (hp : p.1 ∈ D) (hq : q.1 ∈ D)
    (h : key D p = key D q) : p = q := by
  have h1 : p.1 = q.1 := by rw [← key_mod hp, ← key_mod hq, h]
  have h2 : p.1 ^ p.2 = q.1 ^ q.2 := by rw [← key_div hp, ← key_div hq, h]
  rw [h1] at h2
  exact Prod.ext h1 (Nat.pow_right_injective (hD _ hq) h2)

lemma isKey_infinite (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) :
    (Set.ofPred (IsKey D s)).Infinite := by
  obtain ⟨d, hd⟩ := hne
  refine Set.infinite_of_injective_forall_mem (f := fun j => key D (d, s + j)) ?_ ?_
  · intro i j h
    have hB : 0 < keyBase D := by unfold keyBase; omega
    simp only [key] at h
    have : d ^ (s + i) = d ^ (s + j) := by
      have := congrArg (· / keyBase D) h
      simpa [Nat.add_comm _ d, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (lt_keyBase hd)]
        using this
    have := Nat.pow_right_injective (hD d hd) this
    omega
  · intro j
    show IsKey D s (key D (d, s + j))
    exact ⟨(d, s + j), ⟨hd, by simp⟩, rfl⟩

variable (D s)

/-- The `i`-th key in increasing order. -/
noncomputable def keySeq (i : ℕ) : ℕ := Nat.nth (IsKey D s) i

open Classical in
/-- The `i`-th label in nondecreasing order of value. -/
noncomputable def labelAt (i : ℕ) : ℕ × ℕ :=
  if h : IsKey D s (keySeq D s i) then Classical.choose h else (0, 0)

/-- The labelled powers listed in nondecreasing order: `a i = d^j` for the `i`-th label. -/
noncomputable def labelSeq (i : ℕ) : ℕ := (labelAt D s i).1 ^ (labelAt D s i).2

variable {D s}

lemma labelAt_spec (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) (i : ℕ) :
    ((labelAt D s i).1 ∈ D ∧ s ≤ (labelAt D s i).2) ∧ key D (labelAt D s i) = keySeq D s i := by
  have h : IsKey D s (keySeq D s i) := Nat.nth_mem_of_infinite (isKey_infinite hD hne) i
  unfold labelAt
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

lemma labelSeq_eq_div (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) (i : ℕ) : labelSeq D s i = keySeq D s i / keyBase D := by
  rw [← (labelAt_spec hD hne i).2, key_div (labelAt_spec hD hne i).1.1]; rfl

lemma keySeq_strictMono (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) : StrictMono (keySeq D s) :=
  Nat.nth_strictMono (isKey_infinite hD hne)

/-- Every label occurs: `labelAt (idx p) = p`. -/
lemma exists_idx (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) {p : ℕ × ℕ} (hp : p.1 ∈ D ∧ s ≤ p.2) :
    ∃ i, labelAt D s i = p := by
  obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := IsKey D s) (show key D p ∈ Set.ofPred (IsKey D s)
    from ⟨p, hp, rfl⟩)
  refine ⟨i, key_injOn hD (labelAt_spec hD hne i).1.1 hp.1 ?_⟩
  rw [(labelAt_spec hD hne i).2]
  exact hi

lemma labelAt_injective (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) :
    Function.Injective (labelAt D s) := by
  intro i j h
  have : keySeq D s i = keySeq D s j := by
    rw [← (labelAt_spec hD hne i).2, ← (labelAt_spec hD hne j).2, h]
  exact (keySeq_strictMono hD hne).injective this

/-- The subset sums of the ordered sequence are exactly the labelled sums `P(D)`. -/
theorem allSums_labelSeq (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) :
    allSums (labelSeq D s) = labelSums D s := by
  ext m
  constructor
  · rintro ⟨I, rfl⟩
    refine ⟨I.image (labelAt D s), fun p hp => ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hp
      exact (labelAt_spec hD hne i).1
    · rw [sum_image (fun i _ j _ h => labelAt_injective hD hne h)]
      rfl
  · rintro ⟨F, hF, rfl⟩
    choose! idx hidx using fun p (hp : p ∈ F) => exists_idx hD hne (hF p hp)
    refine ⟨F.image idx, ?_⟩
    rw [sum_image (fun p hp q hq h => by rw [← hidx p hp, ← hidx q hq, h])]
    refine sum_congr rfl fun p hp => ?_
    simp only [labelSeq, hidx p hp]

lemma labelSeq_pos (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) (i : ℕ) : 0 < labelSeq D s i :=
  Nat.pow_pos (by have := hD _ (labelAt_spec (s := s) hD hne i).1.1; omega)

lemma labelSeq_mono (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) : Monotone (labelSeq D s) := by
  intro i j h
  rw [labelSeq_eq_div hD hne, labelSeq_eq_div hD hne]
  exact Nat.div_le_div_right ((keySeq_strictMono hD hne).monotone h)

lemma labelSeq_tendsto (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) : Tendsto (labelSeq D s) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * keyBase D, fun i hi => ?_⟩
  rw [labelSeq_eq_div hD hne]
  have : i ≤ keySeq D s i := (keySeq_strictMono hD hne).le_apply
  rw [Nat.le_div_iff_mul_le (by unfold keyBase; omega)]
  omega

/-- A label of value below `a_n` comes before index `n`. -/
lemma idx_lt_of_val_lt (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) {n i : ℕ}
    (h : labelSeq D s i < labelSeq D s n) : i < n := by
  by_contra hin
  exact absurd (labelSeq_mono (s := s) hD hne (not_lt.1 hin)) (not_le.2 h)

lemma labelsBelow_subset (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) (n : ℕ) :
    labelsBelow D s (labelSeq D s n) ⊆ (range n).image (labelAt D s) := by
  intro p hp
  have hp' := (mem_labelsBelow hD).1 hp
  obtain ⟨i, rfl⟩ := exists_idx hD hne ⟨hp'.1, hp'.2.1⟩
  exact mem_image.2 ⟨i, mem_range.2 (idx_lt_of_val_lt hD hne hp'.2.2), rfl⟩

lemma S_labelSeq (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) (n : ℕ) :
    S (labelSeq D s) n = ∑ p ∈ (range n).image (labelAt D s), p.1 ^ p.2 := by
  rw [sum_image (fun i _ j _ h => labelAt_injective hD hne h)]
  rfl

/-- **Bounded overshoot** for the ordered labels when `σ ≥ 1`. -/
theorem labelSeq_overshoot (hD : ∀ d ∈ D, 2 ≤ d) (hσ : 1 ≤ sigma D) (hne : D.Nonempty) (n : ℕ) :
    labelSeq D s n ≤ S (labelSeq D s) n + ⌈surplusConst D s⌉₊ := by
  have h1 := surplus D s hD hσ (labelSeq D s n)
  have h2 : ∑ p ∈ labelsBelow D s (labelSeq D s n), ((p.1 : ℚ) ^ p.2) ≤ S (labelSeq D s) n := by
    rw [S_labelSeq hD hne]
    push_cast
    exact sum_le_sum_of_subset_of_nonneg (labelsBelow_subset hD hne n)
      (fun _ _ _ => by positivity)
  have h3 := Nat.le_ceil (surplusConst D s)
  have : (labelSeq D s n : ℚ) ≤ S (labelSeq D s) n + ⌈surplusConst D s⌉₊ := by linarith
  exact_mod_cast this

/-- **`S_n = O(a_n)`** for the ordered labels. -/
theorem labelSeq_total (hD : ∀ d ∈ D, 2 ≤ d) (hne : D.Nonempty) (n : ℕ) :
    S (labelSeq D s) (n + 1) ≤ ⌈∑ d ∈ D, (d : ℚ) / ((d : ℚ) - 1)⌉₊ * labelSeq D s n := by
  have hsub : (range (n + 1)).image (labelAt D s) ⊆ labelsBelow D s (labelSeq D s n + 1) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    refine (mem_labelsBelow hD).2 ⟨(labelAt_spec hD hne i).1.1, (labelAt_spec hD hne i).1.2, ?_⟩
    have := labelSeq_mono (s := s) hD hne (Nat.lt_succ_iff.1 (mem_range.1 hi))
    simp only [labelSeq] at this ⊢
    omega
  have h1 := total_upper D s hD (labelSeq D s n)
  have h2 : (S (labelSeq D s) (n + 1) : ℚ) ≤
      ∑ p ∈ labelsBelow D s (labelSeq D s n + 1), ((p.1 : ℚ) ^ p.2) := by
    rw [S_labelSeq hD hne]
    push_cast
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h3 := Nat.le_ceil (∑ d ∈ D, (d : ℚ) / ((d : ℚ) - 1))
  have h4 : (0 : ℚ) ≤ labelSeq D s n := Nat.cast_nonneg _
  have : (S (labelSeq D s) (n + 1) : ℚ) ≤
      (⌈∑ d ∈ D, (d : ℚ) / ((d : ℚ) - 1)⌉₊ : ℕ) * (labelSeq D s n : ℚ) := by nlinarith
  exact_mod_cast this

end Enum

/-- Bounded gaps give natural density at least `1/g`. -/
lemma density_ge_of_gaps {A : Set ℕ} {g : ℕ} (hg : ∀ y, ∃ z ∈ A, z ≤ y ∧ y < z + g) {α : ℝ}
    (hα : HasNatDensity A α) : 0 < α := by
  have hg1 : 1 ≤ g := by obtain ⟨z, _, h1, h2⟩ := hg 0; omega
  choose! w hwA hw1 hw2 using fun j : ℕ => hg ((j + 1) * g - 1)
  have hcount : ∀ x : ℕ, x / g ≤ (A ∩ Set.Iio x).ncard := by
    intro x
    have hsub : (((range (x / g)).image w : Finset ℕ) : Set ℕ) ⊆ A ∩ Set.Iio x := by
      intro z hz
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hz
      obtain ⟨j, hj, rfl⟩ := hz
      refine ⟨hwA j, ?_⟩
      have h1 := hw1 j
      have : (j + 1) * g ≤ x / g * g := Nat.mul_le_mul_right g hj
      have := Nat.div_mul_le_self x g
      show w j < x
      have : (j + 1) * g - 1 < (j + 1) * g := by
        have h0 : 0 < (j + 1) * g := Nat.mul_pos (Nat.succ_pos j) (by omega)
        omega
      omega
    have hinj : Set.InjOn w ↑(range (x / g)) := by
      intro i _ j _ h
      have hi1 := hw1 i; have hi2 := hw2 i; have hj1 := hw1 j; have hj2 := hw2 j
      rw [h] at hi1 hi2
      have e1 : (i + 1) * g = i * g + g := by ring
      have e2 : (j + 1) * g = j * g + g := by ring
      rcases lt_trichotomy i j with hij | hij | hij
      · have : (i + 1) * g ≤ j * g := Nat.mul_le_mul_right g hij; omega
      · exact hij
      · have : (j + 1) * g ≤ i * g := Nat.mul_le_mul_right g hij; omega
    have := Set.ncard_le_ncard hsub ((Set.finite_Iio x).inter_of_right _)
    rwa [Set.ncard_coe_finset, card_image_of_injOn hinj, card_range] at this
  have hlim : Tendsto (fun x : ℕ => (1 : ℝ) / g - 1 / x) atTop (𝓝 (1 / g - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  have hle : (1 : ℝ) / g ≤ α := by
    have := le_of_tendsto_of_tendsto hlim hα (by
      filter_upwards [eventually_ge_atTop 1] with x hx
      have hx' : (0 : ℝ) < x := by exact_mod_cast hx
      have h1 : ((x / g : ℕ) : ℝ) ≤ (A ∩ Set.Iio x).ncard := by exact_mod_cast hcount x
      have h2 : (x : ℝ) / g - 1 ≤ ((x / g : ℕ) : ℝ) := by
        have := Nat.lt_div_mul_add (a := x) (show 0 < g by omega)
        have hgr : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
        rw [div_sub_one hgr.ne', div_le_iff₀ hgr]
        have : (x : ℝ) < (x / g : ℕ) * g + g := by exact_mod_cast this
        linarith
      rw [le_div_iff₀ hx', sub_mul, one_div_mul_cancel hx'.ne', div_mul_eq_mul_div, one_mul]
      linarith)
    simpa using this
  have : (0 : ℝ) < 1 / g := by
    have : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    positivity
  linarith

/-- **Natural density of `P(D)` for `σ(D) ≥ 1`** (`prefix-density.md`, application of part 3).
If `σ(D) ≥ 1`, then at every cutoff `s` the labelled sums `P(D)` have a positive natural density
`α ≤ 1`, which is also a lower bound for the proportion in every long interval. No gcd
hypothesis is needed. -/
theorem labelSums_hasDensity (D : Finset ℕ) (s : ℕ) (hD : ∀ d ∈ D, 2 ≤ d) (hσ : 1 ≤ sigma D) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ HasNatDensity (labelSums D s) α ∧
      LowerBanachAtLeast (labelSums D s) α := by
  have hne : D.Nonempty := by
    rcases D.eq_empty_or_nonempty with h | h
    · rw [h, sigma, sum_empty] at hσ; norm_num at hσ
    · exact h
  set c := ⌈surplusConst D s⌉₊ + 1
  obtain ⟨α, h0, h1, -, -, h3⟩ := prefixLemma (labelSeq D s) c
    ⟨labelSeq_pos hD hne, labelSeq_mono hD hne, labelSeq_tendsto hD hne⟩ (by omega)
    (Eventually.of_forall fun n => by have := labelSeq_overshoot (s := s) hD hσ hne n; omega)
  obtain ⟨hdens, hban⟩ := h3 ⟨_, Eventually.of_forall (labelSeq_total hD hne)⟩
  rw [allSums_labelSeq hD hne] at hdens hban
  exact ⟨α, density_ge_of_gaps (labelSums_boundedGaps D s hD hσ) hdens, h1, hdens, hban⟩

end Erdos124Powers
