import Conjectures.GorensteinHilbertMinima.Colex
import Conjectures.GorensteinHilbertMinima.LowerValues
import Conjectures.GorensteinHilbertMinima.Sharpness
import Conjectures.GorensteinHilbertMinima.UpperValues
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.RingTheory.Finiteness.Small

/-!
# Pairs of entries of Gorenstein Hilbert functions over every field

Let `k` be a field and `1 ≤ i < j ≤ e / 2`. For standard graded Artinian Gorenstein algebras over `k`
of socle degree `e` with `h_i = n ≥ 1`, the possible values of `h_j` are all integers from
`minEntry e i j n`, a finite formula in Macaulay growth, to `growthFrom i j n`, Macaulay growth from
degree `i` to degree `j`. In particular they do not depend on `k`.

* `possible_entries`: the interval theorem.
* `isLeast_minEntry`, `isGreatest_maxDrop`: the least value and its formula.
* `isGorensteinHilbert_four_iff`, `isGorensteinHilbert_five_iff`: the Hilbert functions of socle
  degree four and five.
* `mnzBound_attained_iff`: the sharpness test for the bound of Migliore, Nagel and Zanello for `h_2`.
* `ncard_divisors`: the numbers in the formula count divisors of initial segments.

A Gorenstein algebra is `IsStandardGorenstein`, and `IsGorensteinHilbert k e h` says that `h` is the
Hilbert function of one of socle degree `e`.
-/

namespace GorensteinHilbertMinima

open Module Submodule

universe u v

/-- **The interval theorem.** The possible entries in degree `j`, given the entry `n` in degree `i`,
form the interval from the least entry of the formula to Macaulay growth. -/
theorem possible_entries (k : Type u) [Field k] {e i j n : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hje : 2 * j ≤ e) (hn : 1 ≤ n) :
    {b | ∃ h, IsGorensteinHilbert k e h ∧ h i = n ∧ h j = b} =
      Set.Icc (minEntry e i j n) (growthFrom i j n) := by
  ext b
  constructor
  · rintro ⟨h, ⟨A, _, _, 𝒜, _, hA, hh⟩, rfl, rfl⟩
    rw [hh i, hh j]
    exact ⟨hA.minEntry_le hij hje, hA.le_growthFrom hi hij.le⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨h, h3, h4, h5⟩ : ∃ h, IsRank k e h ∧ h i = n ∧ h j = b := by
      rcases le_total b n with hb | hb
      · exact exists_isRank_of_le hi hij hje h1 hb
      · exact exists_isRank_of_ge hi hij hje hb h2
    obtain ⟨H, h6, h7⟩ := h3.exists_gorenstein hi (by omega) (by omega)
    exact ⟨H, h6, (h7 i hi (by omega)).trans h4, (h7 j (by omega) (by omega)).trans h5⟩

/-- **The least entry.** -/
theorem isLeast_minEntry (k : Type u) [Field k] {e i j n : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hje : 2 * j ≤ e) (hn : 1 ≤ n) :
    IsLeast {b | ∃ h, IsGorensteinHilbert k e h ∧ h i = n ∧ h j = b} (minEntry e i j n) := by
  obtain ⟨H, h1, h2, h3⟩ : n ∈ {b | ∃ h, IsRank k e h ∧ h i = n ∧ h j = b} :=
    ⟨_, (IsRank.zero e).add n, Nat.zero_add _, Nat.zero_add _⟩
  obtain ⟨G, h4, h5⟩ := h1.exists_gorenstein hi (by omega) (by omega)
  have h6 : n ∈ Set.Icc (minEntry e i j n) (growthFrom i j n) := by
    rw [← possible_entries k hi hij hje hn]
    exact ⟨G, h4, (h5 i hi (by omega)).trans h2, (h5 j (by omega) (by omega)).trans h3⟩
  rw [possible_entries k hi hij hje hn]
  exact isLeast_Icc (h6.1.trans h6.2)

/-- **The formula.** The difference `n - minEntry e i j n` is the maximum of `0` and of the
integers `T(s) - Q(s)` for `1 ≤ s ≤ n` with `T(s) ≥ s`, where `T(s)` is the minimum of `n - P(s)` and
the sum of `F_{m,l}(s)` for `m ≤ l ≤ e - i`, and `m = e - j + 1`. -/
theorem isGreatest_maxDrop (e i j n : ℕ) :
    IsGreatest ({0} ∪ {d : ℤ | ∃ s : ℕ, 1 ≤ s ∧ s ≤ n ∧
        (s : ℤ) ≤ min ((n : ℤ) - costP e i j s)
          (∑ l ∈ Finset.Icc (e - j + 1) (e - i), (growthFrom (e - j + 1) l s : ℤ)) ∧
        d = min ((n : ℤ) - costP e i j s)
          (∑ l ∈ Finset.Icc (e - j + 1) (e - i), (growthFrom (e - j + 1) l s : ℤ)) - costQ e i j s})
      ((n : ℤ) - minEntry e i j n) := by
  have h0 : (n : ℤ) - minEntry e i j n = maxDrop e i j n := by
    have := maxDrop_le e i j n
    rw [minEntry]
    omega
  have hT : ∀ s : ℕ, 1 ≤ s → ((s : ℤ) ≤ min ((n : ℤ) - costP e i j s)
      (∑ l ∈ Finset.Icc (e - j + 1) (e - i), (growthFrom (e - j + 1) l s : ℤ)) ↔
        s ≤ gainT e i j n s) ∧ (s ≤ gainT e i j n s → min ((n : ℤ) - costP e i j s)
      (∑ l ∈ Finset.Icc (e - j + 1) (e - i), (growthFrom (e - j + 1) l s : ℤ)) =
        gainT e i j n s) := by
    intro s hs
    rw [← Nat.cast_sum, gainT]
    constructor
    · rw [le_min_iff, le_min_iff]
      omega
    · rw [le_min_iff]
      intro h
      omega
  rw [h0]
  constructor
  · rcases Nat.eq_zero_or_pos (maxDrop e i j n) with h | h
    · exact Or.inl (by rw [h]; rfl)
    · right
      obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup
        ((Finset.Icc 1 n).filter fun s ↦ s ≤ gainT e i j n s) (by
          rw [Finset.nonempty_iff_ne_empty]
          intro h1
          rw [maxDrop, h1, Finset.sup_empty] at h
          exact absurd h (lt_irrefl _)) fun s ↦ gainT e i j n s - costQ e i j s
      change maxDrop e i j n = _ at hmax
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      refine ⟨s, hs.1.1, hs.1.2, (hT s hs.1.1).1.2 hs.2, ?_⟩
      rw [(hT s hs.1.1).2 hs.2]
      omega
  · rintro d (rfl | ⟨s, h1, h2, h3, rfl⟩)
    · exact Int.natCast_nonneg _
    · have h4 := (hT s h1).1.1 h3
      rw [(hT s h1).2 h4]
      have h5 := Finset.le_sup (f := fun s ↦ gainT e i j n s - costQ e i j s)
        (Finset.mem_filter (p := fun s ↦ s ≤ gainT e i j n s).2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, h4⟩)
      change _ ≤ maxDrop e i j n at h5
      omega

/-- Macaulay growth from degree one to degree two. -/
lemma growthFrom_one_two (n : ℕ) : growthFrom 1 2 n = (n + 1).choose 2 := by
  have h := growth_mc 0 n
  rw [Nat.zero_add, Nat.zero_add, Nat.multichoose_one_right] at h
  rw [show growthFrom 1 2 n = growth 1 n from rfl, h, Nat.multichoose_eq,
    show n + 2 - 1 = n + 1 by omega]

section Symmetry

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {𝒜 : ℕ → Submodule k A}
  [GradedAlgebra 𝒜] {e : ℕ}

/-- The Hilbert function of a Gorenstein algebra is symmetric. -/
theorem IsStandardGorenstein.finrank_symm (h : IsStandardGorenstein 𝒜 e) {l : ℕ} (hl : l ≤ e) :
    finrank k (𝒜 l) = finrank k (𝒜 (e - l)) := by
  have := h.finite
  obtain ⟨φ, hφ⟩ := h.exists_nondeg
  have h0 : ∀ l ≤ e, rad φ (𝒜 l) (𝒜 (e - l)) = ⊥ := fun l hl ↦ by
    rw [eq_bot_iff]
    intro x hx
    rw [mem_rad, h.eq_pow l, h.eq_pow (e - l)] at hx
    exact hφ l hl x hx.1 hx.2
  have h1 := finrank_rad φ (𝒜 l) (𝒜 (e - l))
  have h2 := h0 (e - l) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hl] at h2
  rwa [h0 l hl, h2, finrank_bot, add_zero, add_zero] at h1

theorem IsStandardGorenstein.finrank_zero (h : IsStandardGorenstein 𝒜 e) :
    finrank k (𝒜 0) = 1 := by
  rw [h.finrank_symm (Nat.zero_le e), Nat.sub_zero, ← h.socle_eq, h.finrank_socle]

lemma IsStandardGorenstein.finrank_one_pos (h : IsStandardGorenstein 𝒜 e) (he : 1 ≤ e) :
    1 ≤ finrank k (𝒜 1) := by
  have := h.finite
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h1
  refine h.top_ne_bot ?_
  rw [h.eq_pow e, h1, ← Nat.sub_add_cancel he, pow_succ, Submodule.mul_bot]

end Symmetry

lemma IsGorensteinHilbert.basic {k : Type u} [Field k] {e : ℕ} {h : ℕ → ℕ}
    (hh : IsGorensteinHilbert k e h) :
    h 0 = 1 ∧ (∀ l ≤ e, h l = h (e - l)) ∧ (∀ l, e < l → h l = 0) ∧ (1 ≤ e → 1 ≤ h 1) := by
  obtain ⟨A, _, _, 𝒜, _, hA, hh⟩ := hh
  simp only [hh]
  refine ⟨hA.finrank_zero, fun l hl ↦ hA.finrank_symm hl, fun l hl ↦ ?_, hA.finrank_one_pos⟩
  rw [hA.eq_bot_of_lt l hl, finrank_bot]

/-- **Socle degree four.** The condition does not mention the field. -/
theorem isGorensteinHilbert_four_iff (k : Type u) [Field k] (h : ℕ → ℕ) :
    IsGorensteinHilbert k 4 h ↔ h 0 = 1 ∧ 1 ≤ h 1 ∧ h 3 = h 1 ∧ h 4 = 1 ∧ (∀ l, 4 < l → h l = 0) ∧
      minEntry 4 1 2 (h 1) ≤ h 2 ∧ h 2 ≤ (h 1 + 1).choose 2 := by
  constructor
  · intro hh
    obtain ⟨h0, h1, h2, h3⟩ := hh.basic
    have h4 : h 2 ∈ Set.Icc (minEntry 4 1 2 (h 1)) ((h 1 + 1).choose 2) := by
      rw [← growthFrom_one_two, ← possible_entries k (e := 4) (j := 2) le_rfl (by norm_num) le_rfl (h3 (by norm_num))]
      exact ⟨h, hh, rfl, rfl⟩
    exact ⟨h0, h3 (by norm_num), h1 3 (by norm_num), (h1 4 le_rfl).trans h0, h2, h4.1, h4.2⟩
  · rintro ⟨h0, h1, h3, h4, h5, h6, h7⟩
    have h8 : h 2 ∈ Set.Icc (minEntry 4 1 2 (h 1)) ((h 1 + 1).choose 2) := ⟨h6, h7⟩
    rw [← growthFrom_one_two, ← possible_entries k (e := 4) (j := 2) le_rfl (by norm_num) le_rfl h1] at h8
    obtain ⟨H, hH, H1, H2⟩ := h8
    obtain ⟨g0, g1, g2, -⟩ := hH.basic
    suffices h = H from this ▸ hH
    funext l
    rcases Nat.lt_or_ge 4 l with hl | hl
    · rw [h5 l hl, g2 l hl]
    · have g3 := g1 3 (by norm_num)
      have g4 := g1 4 le_rfl
      simp only [show 4 - 3 = 1 from rfl, Nat.sub_self] at g3 g4
      obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
      all_goals omega

/-- **Socle degree five.** The condition does not mention the field. -/
theorem isGorensteinHilbert_five_iff (k : Type u) [Field k] (h : ℕ → ℕ) :
    IsGorensteinHilbert k 5 h ↔ h 0 = 1 ∧ 1 ≤ h 1 ∧ h 3 = h 2 ∧ h 4 = h 1 ∧ h 5 = 1 ∧
      (∀ l, 5 < l → h l = 0) ∧ minEntry 5 1 2 (h 1) ≤ h 2 ∧ h 2 ≤ (h 1 + 1).choose 2 := by
  constructor
  · intro hh
    obtain ⟨h0, h1, h2, h3⟩ := hh.basic
    have h4 : h 2 ∈ Set.Icc (minEntry 5 1 2 (h 1)) ((h 1 + 1).choose 2) := by
      rw [← growthFrom_one_two, ← possible_entries k (e := 5) (j := 2) le_rfl (by norm_num) (by norm_num) (h3 (by norm_num))]
      exact ⟨h, hh, rfl, rfl⟩
    exact ⟨h0, h3 (by norm_num), h1 3 (by norm_num), h1 4 (by norm_num), (h1 5 le_rfl).trans h0, h2,
      h4.1, h4.2⟩
  · rintro ⟨h0, h1, h3, h4, h5, h5', h6, h7⟩
    have h8 : h 2 ∈ Set.Icc (minEntry 5 1 2 (h 1)) ((h 1 + 1).choose 2) := ⟨h6, h7⟩
    rw [← growthFrom_one_two, ← possible_entries k (e := 5) (j := 2) le_rfl (by norm_num) (by norm_num) h1] at h8
    obtain ⟨H, hH, H1, H2⟩ := h8
    obtain ⟨g0, g1, g2, -⟩ := hH.basic
    suffices h = H from this ▸ hH
    funext l
    rcases Nat.lt_or_ge 5 l with hl | hl
    · rw [h5' l hl, g2 l hl]
    · have g3 := g1 3 (by norm_num)
      have g4 := g1 4 (by norm_num)
      have g5 := g1 5 le_rfl
      simp only [show 5 - 3 = 2 from rfl, show 5 - 4 = 1 from rfl, Nat.sub_self] at g3 g4 g5
      obtain rfl | rfl | rfl | rfl | rfl | rfl :
        l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
      all_goals omega

/-- **The Hilbert functions of socle degree four or five are the same over all fields.** -/
theorem isGorensteinHilbert_field_independent (k : Type u) [Field k] (K : Type v) [Field K] {e : ℕ}
    (he : e = 4 ∨ e = 5) (h : ℕ → ℕ) : IsGorensteinHilbert k e h ↔ IsGorensteinHilbert K e h := by
  rcases he with rfl | rfl
  · rw [isGorensteinHilbert_four_iff, isGorensteinHilbert_four_iff]
  · rw [isGorensteinHilbert_five_iff, isGorensteinHilbert_five_iff]

/-- The bound of Migliore, Nagel and Zanello holds over every field. -/
theorem mnzBound_le_of_isGorensteinHilbert {k : Type u} [Field k] {e : ℕ} (he : 4 ≤ e) {h : ℕ → ℕ}
    (hh : IsGorensteinHilbert k e h) : mnzBound e (h 1) ≤ h 2 := by
  have h1 := hh.basic.2.2.2 (by omega)
  exact (mnzBound_le_minEntry he _).trans
    ((isLeast_minEntry k le_rfl (by norm_num) (by omega) h1).2 ⟨h, hh, rfl, rfl⟩)

/-- **The sharpness test.** Let `L = mnzBound e r` be the bound of Migliore, Nagel and Zanello for
codimension `r` and socle degree `e`. Over every field it is attained exactly when `L = r`, or the
least `1 ≤ s ≤ r` with `s - b_2(s) ≥ r - L` exists and satisfies
`s + ∑ b_l(s) + 1 + b_1(s) ≤ r`, with the sum over `0 ≤ l < e - 1`. -/
theorem mnzBound_attained_iff (k : Type u) [Field k] {e r : ℕ} (he : 4 ≤ e) (hr : 2 ≤ r) :
    (∃ h, IsGorensteinHilbert k e h ∧ h 1 = r ∧ h 2 = mnzBound e r) ↔ mnzBound e r = r ∨
      ∃ s, IsLeast {s : ℕ | 1 ≤ s ∧ s ≤ r ∧
          (r : ℤ) - mnzBound e r ≤ (s : ℤ) - lowCount (e - 1) 2 s} s ∧
        s + ∑ l ∈ Finset.range (e - 1), lowCount (e - 1) l s + 1 + lowCount (e - 1) 1 s ≤ r := by
  have h1 := isLeast_minEntry k (e := e) (i := 1) (j := 2) (n := r) le_rfl (by norm_num) (by omega)
    (by omega)
  have h2 : (∃ h, IsGorensteinHilbert k e h ∧ h 1 = r ∧ h 2 = mnzBound e r) ↔
      minEntry e 1 2 r = mnzBound e r := by
    refine ⟨fun h ↦ le_antisymm (h1.2 h) (mnzBound_le_minEntry he r), fun h ↦ ?_⟩
    have := h1.1
    rwa [h] at this
  rw [h2, minEntry_eq_mnzBound_iff he]
  have h3 : ∀ s, (r + lowCount (e - 1) 2 s ≤ s + mnzBound e r ↔
      (r : ℤ) - mnzBound e r ≤ (s : ℤ) - lowCount (e - 1) 2 s) := fun s ↦ by omega
  simp only [h3]
  rfl

/-- For `e = 4` and `r = 10` the bound `9` is not attained. -/
theorem example_ten (k : Type u) [Field k] : mnzBound 4 10 = 9 ∧
    ¬ ∃ h, IsGorensteinHilbert k 4 h ∧ h 1 = 10 ∧ h 2 = 9 := by
  refine ⟨by decide +kernel, fun h ↦ ?_⟩
  have h1 := (isLeast_minEntry k (e := 4) (i := 1) (j := 2) (n := 10) le_rfl (by norm_num) le_rfl
    (by norm_num)).2 h
  have h2 : minEntry 4 1 2 10 = 10 := by
    rw [minEntry_eq_sup le_rfl]
    decide +kernel
  omega

/-- For `e = 4` and `r = 13` the bound `12` is attained. -/
theorem example_thirteen (k : Type u) [Field k] : mnzBound 4 13 = 12 ∧
    ∃ h, IsGorensteinHilbert k 4 h ∧ h 1 = 13 ∧ h 2 = 12 := by
  refine ⟨by decide +kernel, ?_⟩
  have h1 := (isLeast_minEntry k (e := 4) (i := 1) (j := 2) (n := 13) le_rfl (by norm_num) le_rfl
    (by norm_num)).1
  have h2 : minEntry 4 1 2 13 = 12 := by
    rw [minEntry_eq_sup le_rfl]
    decide +kernel
  rwa [h2] at h1

/-- For `e = 4` and `r = 23` the bound is `19`, and the entries `h_2` are the integers from `20`
to `276`. -/
theorem example_twentythree (k : Type u) [Field k] : mnzBound 4 23 = 19 ∧
    {b | ∃ h, IsGorensteinHilbert k 4 h ∧ h 1 = 23 ∧ h 2 = b} = Set.Icc 20 276 := by
  refine ⟨by decide +kernel, ?_⟩
  have h2 : minEntry 4 1 2 23 = 20 := by
    rw [minEntry_eq_sup le_rfl]
    decide +kernel
  rw [possible_entries k (e := 4) (j := 2) le_rfl (by norm_num) le_rfl (by norm_num), h2,
    show growthFrom 1 2 23 = 276 by decide +kernel]

/-- The universe of the algebra in `IsGorensteinHilbert` is no restriction: the Hilbert function of
a standard graded Artinian Gorenstein algebra in any universe satisfies the definition. -/
theorem IsStandardGorenstein.isGorensteinHilbert {k : Type u} [Field k] {A : Type v} [CommRing A]
    [Algebra k A] {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] {e : ℕ}
    (h : IsStandardGorenstein 𝒜 e) : IsGorensteinHilbert k e fun l ↦ finrank k (𝒜 l) := by
  have := h.finite
  have : Small.{u} A := Module.Finite.small k A
  let f : A ≃ₐ[k] Shrink.{u} A := (Shrink.algEquiv k A).symm
  let ℬ : ℕ → Submodule k (Shrink.{u} A) := fun l ↦ (𝒜 l).map f.toLinearMap
  have h1 : DirectSum.IsInternal ℬ := by
    have h2 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒜).1
      (DirectSum.Decomposition.isInternal 𝒜)
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top ℬ).2
      ⟨h2.1.map_orderIso (Submodule.orderIsoMapComap f.toLinearEquiv), ?_⟩
    change ⨆ l, (𝒜 l).map f.toLinearMap = ⊤
    rw [← Submodule.map_iSup, h2.2, Submodule.map_top]
    exact LinearMap.range_eq_top.2 f.surjective
  let _ : GradedAlgebra ℬ :=
    { h1.chooseDecomposition with
      one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one f⟩
      mul_mem := by
        rintro l l' _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, SetLike.GradedMul.mul_mem ha hb, map_mul f a b⟩ }
  have h3 : socle ℬ = (socle 𝒜).map f.toLinearMap := by
    ext y
    obtain ⟨a, rfl⟩ := f.surjective y
    constructor
    · intro hy
      refine ⟨a, fun l hl x hx ↦ f.injective ?_, rfl⟩
      rw [map_mul, map_zero]
      exact hy l hl _ ⟨x, hx, rfl⟩
    · rintro ⟨b, hb, hab⟩ l hl _ ⟨x, hx, rfl⟩
      obtain rfl : b = a := f.injective hab
      change f b * f x = 0
      rw [← map_mul, hb l hl x hx, map_zero]
  have h4 : ∀ p : Submodule k A, finrank k (p.map f.toLinearMap) = finrank k p := fun p ↦
    LinearEquiv.finrank_map_eq f.toLinearEquiv p
  refine ⟨Shrink.{u} A, inferInstance, inferInstance, ℬ, inferInstance,
    ⟨inferInstance, ?_, ?_, ?_, fun l hl ↦ ?_, ?_⟩, fun l ↦ (h4 _).symm⟩
  · change (𝒜 0).map f.toLinearMap = 1
    rw [h.connected]
    exact Submodule.map_one f.toAlgHom
  · change Algebra.adjoin k (f '' (𝒜 1 : Set A)) = ⊤
    rw [← AlgEquiv.coe_toAlgHom, ← AlgHom.map_adjoin, h.generated, Algebra.map_top]
    exact (AlgHom.range_eq_top _).2 f.surjective
  · intro h5
    refine h.top_ne_bot ((Submodule.finrank_eq_zero (R := k)).1 ?_)
    rw [← h4]
    change finrank k (ℬ e) = 0
    rw [h5, finrank_bot]
  · change (𝒜 l).map f.toLinearMap = ⊥
    rw [h.eq_bot_of_lt l hl, Submodule.map_bot]
  · rw [h3, h4, h.finrank_socle]

end GorensteinHilbertMinima
