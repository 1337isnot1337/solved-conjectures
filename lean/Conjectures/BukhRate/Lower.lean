import Conjectures.BukhIndependentDistances.Main
import Conjectures.BukhRate.Converse
import Conjectures.BukhRate.Decouple

/-!
# The lower bound for the number of colours

Dilation factors chosen one after the other, each large and transcendental over the previous ones,
give finite point sets which need `m⁻ᵏ` colours.
-/

noncomputable section

open Filter Topology MeasureTheory BukhIndependentDistances

namespace BukhRate

variable {d : ℕ}

/-- The union of the dilates `t i • B`. -/
def dilates (B : Set ℝ) {k : ℕ} (t : Fin k → ℝ) : Set ℝ := ⋃ i, (fun r => t i * r) '' B

theorem mem_dilates {B : Set ℝ} {k : ℕ} {t : Fin k → ℝ} {x : ℝ} :
    x ∈ dilates B t ↔ ∃ i, ∃ r ∈ B, t i * r = x := by
  simp [dilates]

theorem dilates_cons (B : Set ℝ) {k : ℕ} (t : Fin k → ℝ) (s : ℝ) :
    dilates B (Fin.cons s t : Fin (k + 1) → ℝ) = dilates B t ∪ (fun r => s * r) '' B := by
  ext x
  simp only [mem_dilates, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, Set.mem_union,
    Set.mem_image]
  exact or_comm

theorem dilates_pos {B : Set ℝ} (hB : ∀ r ∈ B, 0 < r) {k : ℕ} {t : Fin k → ℝ}
    (ht : ∀ i, 0 < t i) : ∀ r ∈ dilates B t, 0 < r := by
  intro x hx
  obtain ⟨i, r, hr, rfl⟩ := mem_dilates.mp hx
  exact mul_pos (ht i) (hB r hr)

/-- An algebraically independent family extends by a number in any given interval. -/
theorem exists_cons_algebraicIndependent {k : ℕ} {t : Fin k → ℝ} (ht : AlgebraicIndependent ℚ t)
    {lo hi : ℝ} (h : lo < hi) :
    ∃ s ∈ Set.Ioo lo hi, AlgebraicIndependent ℚ (Fin.cons s t : Fin (k + 1) → ℝ) := by
  have hcount : Countable (Algebra.adjoin ℚ (Set.range t)) :=
    countable_adjoin _ (Set.countable_range t)
  obtain ⟨s, hs, htr⟩ := exists_transcendental_mem (Algebra.adjoin ℚ (Set.range t)) lo hi h
  refine ⟨s, hs, (algebraicIndependent_equiv' (finSuccEquiv k) ?_).2
    ((ht.option_iff_transcendental s).2 htr)⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Successive decoupling: `k` algebraically independent dilates have a finite bound near `mᵏ`. -/
theorem exists_dilates_bound (hd : 2 ≤ d) {B : Set ℝ} (hB : ∀ r ∈ B, 0 < r) (k : ℕ) :
    ∀ ε > 0, ∃ t : Fin k → ℝ, (∀ i, 0 < t i) ∧ AlgebraicIndependent ℚ t ∧
      Bound d (dilates B t) (avoidDensity d B ^ k + ε) := by
  induction k with
  | zero =>
    intro ε hε
    refine ⟨Fin.elim0, fun i => i.elim0, algebraicIndependent_empty_type,
      (bound_one _).mono subset_rfl ?_⟩
    rw [pow_zero]
    linarith
  | succ k ih =>
    intro ε hε
    set m := avoidDensity d B
    have hc : Continuous fun x : ℝ => (m ^ k + x) * (m + x) + x := by fun_prop
    have h0 : (m ^ k + 0) * (m + 0) + 0 < m ^ (k + 1) + ε := by
      rw [add_zero, add_zero, add_zero, ← pow_succ]
      linarith
    obtain ⟨x, hx, hx0⟩ := ((((hc.tendsto 0).eventually_lt_const h0).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
    have hx0 : 0 < x := hx0
    obtain ⟨t, ht0, hti, htb⟩ := ih x hx0
    obtain ⟨T, hT0, hT⟩ := decouple hd (dilates_pos hB ht0) hB htb
      (bound_of_lt hd hB (by linarith : m < m + x)) hx0
    obtain ⟨s, hs, hsi⟩ := exists_cons_algebraicIndependent hti (lt_add_one T)
    refine ⟨Fin.cons s t, Fin.cases (by simpa using hT0.trans hs.1) (by simpa using ht0), hsi, ?_⟩
    rw [dilates_cons]
    exact (hT s hs.1.le).mono subset_rfl hx.le

/-- A finite bound `c` gives a finite point set all of whose proper colourings use at least `1 / c`
colours. -/
theorem Bound.exists_finset {D : Set ℝ} (hD : ∀ r ∈ D, 0 < r) {c : ℝ} (h : Bound d D c) :
    ∃ P : Finset (Eu d), ∀ q : ℕ,
      ((distGraph d D).induce (P : Set (Eu d))).Colorable q → 1 ≤ q * c := by
  classical
  obtain ⟨n, p, hn, hp⟩ := h
  refine ⟨Finset.univ.image p, fun q ⟨C⟩ => ?_⟩
  have hmem (i : Fin n) : p i ∈ ((Finset.univ.image p : Finset (Eu d)) : Set (Eu d)) := by simp
  let f : Fin n → Fin q := fun i => C ⟨p i, hmem i⟩
  have hclass (j : Fin q) : ((Finset.univ.filter fun i => f i = j).card : ℝ) ≤ c * n := by
    let S : Set (Eu d) := {x | ∃ i, p i = x ∧ f i = j}
    have hS : Avoids D S := by
      rintro _ ⟨i, rfl, hi⟩ _ ⟨i', rfl, hi'⟩ hd
      have hne : p i ≠ p i' := fun h => (hD _ hd).ne' (by rw [h, dist_self])
      have hadj : ((distGraph d D).induce _).Adj ⟨p i, hmem i⟩ ⟨p i', hmem i'⟩ := ⟨hne, hd⟩
      exact C.valid hadj (hi.trans hi'.symm)
    refine le_trans ?_ (hp S hS)
    have h1 : ((Finset.univ.filter fun i => f i = j : Finset (Fin n)) : Set (Fin n)) ⊆
        {i | p i ∈ S} := fun i hi => ⟨i, rfl, by simpa using hi⟩
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h2
    exact Nat.cast_le.mpr h2
  have hsum : (n : ℝ) = ∑ j, ((Finset.univ.filter fun i => f i = j).card : ℝ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1
  have h2 : (n : ℝ) ≤ q * (c * n) := by
    calc (n : ℝ) = ∑ j, ((Finset.univ.filter fun i => f i = j).card : ℝ) := hsum
      _ ≤ ∑ _ : Fin q, c * n := Finset.sum_le_sum fun j _ => hclass j
      _ = q * (c * n) := by simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_of_mul_le_mul_right ?_ hn'
  linarith

/-- **Lower bound.** In every dimension at least two there are `k` algebraically independent
positive dilation factors and a finite point set which needs at least `m⁻ᵏ` colours. -/
theorem exists_dilates_lower (hd : 2 ≤ d) {B : Set ℝ} (hB : ∀ r ∈ B, 0 < r)
    (hm : 0 < avoidDensity d B) (k : ℕ) :
    ∃ t : Fin k → ℝ, (∀ i, 0 < t i) ∧ AlgebraicIndependent ℚ t ∧ ∃ P : Finset (Eu d), ∀ q : ℕ,
      ((distGraph d (dilates B t)).induce (P : Set (Eu d))).Colorable q →
        (avoidDensity d B ^ k)⁻¹ ≤ q := by
  set M := avoidDensity d B ^ k with hM
  have hM0 : 0 < M := pow_pos hm k
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, (n : ℝ) * M < 1 ∧ ∀ q : ℕ, (q : ℝ) < M⁻¹ → q ≤ n := by
    have hc : 0 < ⌈M⁻¹⌉₊ := Nat.ceil_pos.mpr (inv_pos.mpr hM0)
    refine ⟨⌈M⁻¹⌉₊ - 1, ?_, fun q hq => Nat.le_sub_one_of_lt (Nat.lt_ceil.mpr hq)⟩
    rw [← lt_div_iff₀ hM0, one_div]
    exact Nat.lt_ceil.mp (Nat.sub_one_lt hc.ne')
  let ε : ℝ := (1 - n * M) / (n + 1)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨t, ht0, hti, htb⟩ := exists_dilates_bound hd hB k ε hε
  obtain ⟨P, hP⟩ := htb.exists_finset (dilates_pos hB ht0)
  refine ⟨t, ht0, hti, P, fun q hq => ?_⟩
  by_contra hlt
  have h1 : (q : ℝ) ≤ n := by exact_mod_cast hn2 q (not_le.mp hlt)
  have h2 := hP q hq
  have h3 : (n : ℝ) * ε < 1 - n * M := by
    have h4 : (n + 1 : ℝ) * ε = 1 - n * M := by
      simp only [ε]
      field_simp
    linarith
  rw [← hM] at h2
  have h5 : (q : ℝ) * (M + ε) ≤ n * (M + ε) := mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith

end BukhRate
