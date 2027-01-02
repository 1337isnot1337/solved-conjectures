import Conjectures.Erdos951Shapiro.Box
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The uniform extremum: statements and the final deduction

This file states the main theorems of `UNIFORM.md` over all totally real subfields `L ⊂ ℝ` of
degree at least two (first embedding the inclusion `L.subtype`) and proves the note's final
deduction ("Both lower bounds exceed the corresponding upper bounds for other fields. Applying
the finiteness assertion ... gives the conclusions") from the three ingredients that the note
proves by analytic number theory and that are **not** formalized here:

* `FixedFieldBounds`: for every field other than `ℚ(√5)`, the limiting upper proportions are
  below `0.675` (signed box) and `0.588` (positive box);
* `GoldenFieldBounds`: the asymptotics in `ℚ(√5)`, namely upper bounds
  `(cSigned + ε) π(X)` and `(cPos + ε) π(X)`, and families attaining `cSigned`, `cPos` and, with
  separation, `cSep`;
* `FinitenessAssertion`: for every `0 < ε ≤ 1` a finite list of fields outside of which no box
  family has `ε π(X)` independent elements, for all large `X`.

Here `cPos = (1 - φ⁻²) / (2 log φ)`, `cSigned = (1 - φ⁻¹) / log φ`,
`cSep = √(φ/2) (1 - φ⁻¹) / log φ` and `π(X)` is `Nat.primeCounting ⌊X⌋₊`. A field is golden
(`IsGolden`) when it contains `φ` and has degree two, that is, it is `ℚ(√5)`.

`uniform_extremum_of_ingredients` derives `PositiveExtremum`, `SignedExtremum`,
`SeparatedBounds` and the three eventual uniqueness statements `GoldenUniquelyMaximal`. The
consequences `small_of_large_degree` and `small_of_large_discr` of the finiteness assertion
(`m_K(X) = o(π(X))` when degree or discriminant tends to infinity) are proved too.

The asymptotic `sup_K m_K(X) ∼ c π(X)` is stated without a supremum: for every `ε > 0` and all
large `X`, every family in every field has at most `(c + ε) π(X)` elements, and some family in
some field has at least `(c - ε) π(X)`. This is equivalent, since `m_K(X)` is the largest family
size.

`ShapiroEventual` records the open problem itself (the eventual reading of Erdős 951); it is not
proved.
-/

noncomputable section

namespace Erdos951Shapiro

open NumberField Real Filter Module

open scoped goldenRatio

/-- The prime counting function at a real cutoff. -/
def primePi (X : ℝ) : ℝ := (Nat.primeCounting ⌊X⌋₊ : ℝ)

/-- Shapiro's condition: an increasing sequence of reals above one whose products over distinct
finitely supported exponent vectors are at least one apart. -/
def IsShapiroSystem (g : ℕ → ℝ) : Prop :=
  StrictMono g ∧ (∀ i, 1 < g i) ∧
    ∀ e f : ℕ →₀ ℕ, e ≠ f → 1 ≤ |e.prod (fun i k => g i ^ k) - f.prod (fun i k => g i ^ k)|

/-- The eventual reading of Erdős Problem 951 (open; not proved here): every Shapiro system
eventually has at most `π(X)` generators up to `X`. -/
def ShapiroEventual : Prop :=
  ∀ g : ℕ → ℝ, IsShapiroSystem g → ∀ᶠ X in atTop, (Nat.card {i // g i ≤ X} : ℝ) ≤ primePi X

/-- The sharp positive coefficient `(1 - φ⁻²) / (2 log φ) ≈ 0.642`. -/
def cPos : ℝ := (1 - (φ ^ 2)⁻¹) / (2 * log φ)

/-- The sharp signed coefficient `(1 - φ⁻¹) / log φ ≈ 0.794`. -/
def cSigned : ℝ := (1 - φ⁻¹) / log φ

/-- The separated signed coefficient `√(φ/2) (1 - φ⁻¹) / log φ ≈ 0.714`. -/
def cSep : ℝ := √(φ / 2) * (1 - φ⁻¹) / log φ

/-- The golden-ratio field `ℚ(√5)`. -/
def IsGolden (L : Subfield ℝ) : Prop := φ ∈ L ∧ finrank ℚ L = 2

/-- A multiplicatively independent family in the box of `L` for the cutoff `X`. -/
def BoxFamily (L : Subfield ℝ) (X : ℝ) (s : Finset (𝓞 L)) : Prop :=
  (∀ x ∈ s, InBox L.subtype X x) ∧ MulIndependent s

/-- A multiplicatively independent family in the positive box. -/
def PosBoxFamily (L : Subfield ℝ) (X : ℝ) (s : Finset (𝓞 L)) : Prop :=
  (∀ x ∈ s, InPosBox L.subtype X x) ∧ MulIndependent s

/-- A separated family in the box: all products are at least one apart. -/
def SepBoxFamily (L : Subfield ℝ) (X : ℝ) (s : Finset (𝓞 L)) : Prop :=
  (∀ x ∈ s, InBox L.subtype X x) ∧ ProdSeparated L.subtype s

/-- The first line of the main display: `sup_K m_K^+(X) ∼ cPos π(X)`. -/
def PositiveExtremum : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop,
    (∀ (L : Subfield ℝ) [NumberField L] [IsTotallyReal L], 2 ≤ finrank ℚ L →
      ∀ s, PosBoxFamily L X s → (s.card : ℝ) ≤ (cPos + ε) * primePi X) ∧
    ∃ (L : Subfield ℝ) (_ : NumberField L) (_ : IsTotallyReal L), 2 ≤ finrank ℚ L ∧
      ∃ s, PosBoxFamily L X s ∧ (cPos - ε) * primePi X ≤ s.card

/-- The second line of the main display: `sup_K m_K(X) ∼ cSigned π(X)`. -/
def SignedExtremum : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop,
    (∀ (L : Subfield ℝ) [NumberField L] [IsTotallyReal L], 2 ≤ finrank ℚ L →
      ∀ s, BoxFamily L X s → (s.card : ℝ) ≤ (cSigned + ε) * primePi X) ∧
    ∃ (L : Subfield ℝ) (_ : NumberField L) (_ : IsTotallyReal L), 2 ≤ finrank ℚ L ∧
      ∃ s, BoxFamily L X s ∧ (cSigned - ε) * primePi X ≤ s.card

/-- The separated display: `cSep ≤ liminf sup_K m_K^sep(X) / π(X)` and
`limsup sup_K m_K^sep(X) / π(X) ≤ cSigned`. -/
def SeparatedBounds : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop,
    (∀ (L : Subfield ℝ) [NumberField L] [IsTotallyReal L], 2 ≤ finrank ℚ L →
      ∀ s, SepBoxFamily L X s → (s.card : ℝ) ≤ (cSigned + ε) * primePi X) ∧
    ∃ (L : Subfield ℝ) (_ : NumberField L) (_ : IsTotallyReal L), 2 ≤ finrank ℚ L ∧
      ∃ s, SepBoxFamily L X s ∧ (cSep - ε) * primePi X ≤ s.card

/-- `ℚ(√5)` is the unique maximizing field for all large `X`, for the family notion `Fam`:
every family in another field is strictly smaller than some family in `ℚ(√5)`. -/
def GoldenUniquelyMaximal (Fam : ∀ L : Subfield ℝ, ℝ → Finset (𝓞 L) → Prop) : Prop :=
  ∀ᶠ X in atTop, ∀ (L : Subfield ℝ) [NumberField L] [IsTotallyReal L], 2 ≤ finrank ℚ L →
    ¬ IsGolden L → ∀ s, Fam L X s →
      ∃ (L' : Subfield ℝ) (_ : NumberField L') (_ : IsTotallyReal L'), IsGolden L' ∧
        ∃ t, Fam L' X t ∧ s.card < t.card

/-- Ingredient (the section "What happens in a fixed field"): for `K ≠ ℚ(√5)`,
`limsup m_K(X)/π(X) < 0.675` and `limsup m_K^+(X)/π(X) < 0.588`. Not formalized. -/
def FixedFieldBounds : Prop :=
  ∀ (L : Subfield ℝ) [NumberField L] [IsTotallyReal L], 2 ≤ finrank ℚ L → ¬ IsGolden L →
    ∃ c < (0.675 : ℝ), ∃ c' < (0.588 : ℝ), ∀ᶠ X in atTop,
      (∀ s, BoxFamily L X s → (s.card : ℝ) ≤ c * primePi X) ∧
      (∀ s, PosBoxFamily L X s → (s.card : ℝ) ≤ c' * primePi X)

/-- Ingredient (the earlier positive-window theorem and `SIGNED.md`): the asymptotics in
`ℚ(√5)`, with a separated family attaining `cSep`. Not formalized. -/
def GoldenFieldBounds : Prop :=
  (∀ (L : Subfield ℝ) [NumberField L] [IsTotallyReal L], IsGolden L → ∀ ε > 0,
    ∀ᶠ X in atTop,
      (∀ s, BoxFamily L X s → (s.card : ℝ) ≤ (cSigned + ε) * primePi X) ∧
      (∀ s, PosBoxFamily L X s → (s.card : ℝ) ≤ (cPos + ε) * primePi X)) ∧
  ∃ (L : Subfield ℝ) (_ : NumberField L) (_ : IsTotallyReal L), IsGolden L ∧ ∀ ε > 0,
    ∀ᶠ X in atTop,
      (∃ s, BoxFamily L X s ∧ (cSigned - ε) * primePi X ≤ s.card) ∧
      (∃ s, PosBoxFamily L X s ∧ (cPos - ε) * primePi X ≤ s.card) ∧
      (∃ s, SepBoxFamily L X s ∧ (cSep - ε) * primePi X ≤ s.card)

/-- Ingredient (the main finiteness assertion): for every `0 < ε ≤ 1` there are a finite list of
fields and a cutoff such that `m_K(X) ≥ ε π(X)` above the cutoff forces `K` onto the list.
Not formalized. -/
def FinitenessAssertion : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ F : Finset (Subfield ℝ), ∀ᶠ X in atTop,
    ∀ (L : Subfield ℝ) [NumberField L] [IsTotallyReal L], 2 ≤ finrank ℚ L →
      ∀ s, BoxFamily L X s → ε * primePi X ≤ s.card → L ∈ F

theorem primePi_nonneg (X : ℝ) : 0 ≤ primePi X := Nat.cast_nonneg _

theorem eventually_one_le_primePi : ∀ᶠ X in atTop, 1 ≤ primePi X := by
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
  unfold primePi
  have h2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have : Nat.primeCounting 2 ≤ Nat.primeCounting ⌊X⌋₊ := Nat.monotone_primeCounting h2
  have h1 : Nat.primeCounting 2 = 1 := by decide
  exact_mod_cast h1 ▸ this

theorem PosBoxFamily.toBoxFamily {L : Subfield ℝ} {X : ℝ} {s : Finset (𝓞 L)}
    (h : PosBoxFamily L X s) : BoxFamily L X s :=
  ⟨fun x hx => (h.1 x hx).1, h.2⟩

theorem SepBoxFamily.toBoxFamily {L : Subfield ℝ} {X : ℝ} {s : Finset (𝓞 L)}
    (h : SepBoxFamily L X s) : BoxFamily L X s :=
  ⟨h.1, separated_mulIndependent (fun x hx => (h.1 x hx).1) h.2⟩

theorem cPos_gt : (0.642 : ℝ) < cPos := sharp_positive_coeff_bounds.1
theorem cSigned_gt : (0.793 : ℝ) < cSigned := sharp_signed_coeff_bounds.1
theorem cSep_gt : (0.713 : ℝ) < cSep := signed_separated_coeff_bounds.1

/-- The combined upper bound in every field, for all large `X`. -/
theorem eventually_upper (Hfix : FixedFieldBounds) (Hgold : GoldenFieldBounds)
    (Hfin : FinitenessAssertion) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ (L : Subfield ℝ) [NumberField L] [IsTotallyReal L], 2 ≤ finrank ℚ L →
      (∀ s, BoxFamily L X s →
        (s.card : ℝ) ≤ (cSigned + ε) * primePi X ∧
          (¬ IsGolden L → (s.card : ℝ) ≤ 0.675 * primePi X)) ∧
      (∀ s, PosBoxFamily L X s →
        (s.card : ℝ) ≤ (cPos + ε) * primePi X ∧
          (¬ IsGolden L → (s.card : ℝ) ≤ 0.588 * primePi X)) := by
  classical
  obtain ⟨F, hF⟩ := Hfin (1 / 2) (by norm_num) (by norm_num)
  have h1 := cPos_gt; have h2 := cSigned_gt
  -- the fieldwise statement for the finitely many listed fields
  set P : Subfield ℝ → ℝ → Prop := fun L X =>
    ∀ (_ : NumberField L) (_ : IsTotallyReal L), 2 ≤ finrank ℚ L →
      (∀ s, BoxFamily L X s →
        (s.card : ℝ) ≤ (cSigned + ε) * primePi X ∧
          (¬ IsGolden L → (s.card : ℝ) ≤ 0.675 * primePi X)) ∧
      (∀ s, PosBoxFamily L X s →
        (s.card : ℝ) ≤ (cPos + ε) * primePi X ∧
          (¬ IsGolden L → (s.card : ℝ) ≤ 0.588 * primePi X))
  have hP : ∀ L ∈ F, ∀ᶠ X in atTop, P L X := by
    intro L _
    by_cases hinst : NumberField L ∧ IsTotallyReal L ∧ 2 ≤ finrank ℚ L
    · obtain ⟨i1, i2, hd⟩ := hinst
      by_cases hg : IsGolden L
      · filter_upwards [Hgold.1 L hg ε hε] with X hX
        intro _ _ _
        exact ⟨fun s hs => ⟨(hX.1 s hs), fun h => absurd hg h⟩,
          fun s hs => ⟨hX.2 s hs, fun h => absurd hg h⟩⟩
      · obtain ⟨c, hc, c', hc', hev⟩ := Hfix L hd hg
        filter_upwards [hev] with X hX
        intro _ _ _
        have hpi := primePi_nonneg X
        refine ⟨fun s hs => ?_, fun s hs => ?_⟩
        · have := hX.1 s hs
          exact ⟨this.trans (by nlinarith), fun _ => this.trans (by nlinarith)⟩
        · have := hX.2 s hs
          exact ⟨this.trans (by nlinarith), fun _ => this.trans (by nlinarith)⟩
    · exact Eventually.of_forall fun X i1 i2 hd => absurd ⟨i1, i2, hd⟩ hinst
  have hall := (eventually_all_finset F).mpr hP
  filter_upwards [hF, hall] with X hFX hallX
  intro L _ _ hd
  have hpi := primePi_nonneg X
  have small : ∀ s : Finset (𝓞 L), (s.card : ℝ) < 1 / 2 * primePi X →
      (s.card : ℝ) ≤ (cSigned + ε) * primePi X ∧ (s.card : ℝ) ≤ (cPos + ε) * primePi X ∧
        (s.card : ℝ) ≤ 0.675 * primePi X ∧ (s.card : ℝ) ≤ 0.588 * primePi X := by
    intro s hs
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · by_cases hbig : 1 / 2 * primePi X ≤ s.card
    · exact (hallX L (hFX L hd s hs hbig) ‹_› ‹_› hd).1 s hs
    · push Not at hbig
      obtain ⟨a, -, b, -⟩ := small s hbig
      exact ⟨a, fun _ => b⟩
  · by_cases hbig : 1 / 2 * primePi X ≤ s.card
    · exact (hallX L (hFX L hd s hs.toBoxFamily hbig) ‹_› ‹_› hd).2 s hs
    · push Not at hbig
      obtain ⟨-, a, -, b⟩ := small s hbig
      exact ⟨a, fun _ => b⟩

/-- **The uniform extremum**, derived from the three ingredients: both asymptotics, the
separated bounds, and the eventual unique maximality of `ℚ(√5)` for independent, positive and
separated families. -/
theorem uniform_extremum_of_ingredients (Hfix : FixedFieldBounds) (Hgold : GoldenFieldBounds)
    (Hfin : FinitenessAssertion) :
    PositiveExtremum ∧ SignedExtremum ∧ SeparatedBounds ∧
      GoldenUniquelyMaximal PosBoxFamily ∧ GoldenUniquelyMaximal BoxFamily ∧
      GoldenUniquelyMaximal SepBoxFamily := by
  obtain ⟨L5, i1, i2, hg5, hlow⟩ := Hgold.2
  have hd5 : 2 ≤ finrank ℚ L5 := hg5.2.ge
  have h1 := cPos_gt; have h2 := cSigned_gt; have h3 := cSep_gt
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_upper Hfix Hgold Hfin hε, hlow ε hε] with X hup hlo
    exact ⟨fun L _ _ hd s hs => ((hup L hd).2 s hs).1,
      ⟨L5, i1, i2, hd5, hlo.2.1⟩⟩
  · filter_upwards [eventually_upper Hfix Hgold Hfin hε, hlow ε hε] with X hup hlo
    exact ⟨fun L _ _ hd s hs => ((hup L hd).1 s hs).1,
      ⟨L5, i1, i2, hd5, hlo.1⟩⟩
  · filter_upwards [eventually_upper Hfix Hgold Hfin hε, hlow ε hε] with X hup hlo
    exact ⟨fun L _ _ hd s hs => ((hup L hd).1 s hs.toBoxFamily).1,
      ⟨L5, i1, i2, hd5, hlo.2.2⟩⟩
  all_goals
    filter_upwards [eventually_upper Hfix Hgold Hfin (ε := 1) one_pos,
      hlow (1 / 100) (by norm_num), eventually_one_le_primePi] with X hup hlo hpi
  · intro L _ _ hd hng s hs
    obtain ⟨t, ht, htc⟩ := hlo.2.1
    refine ⟨L5, i1, i2, hg5, t, ht, ?_⟩
    have := ((hup L hd).2 s hs).2 hng
    exact_mod_cast (show (s.card : ℝ) < t.card by nlinarith)
  · intro L _ _ hd hng s hs
    obtain ⟨t, ht, htc⟩ := hlo.1
    refine ⟨L5, i1, i2, hg5, t, ht, ?_⟩
    have := ((hup L hd).1 s hs).2 hng
    exact_mod_cast (show (s.card : ℝ) < t.card by nlinarith)
  · intro L _ _ hd hng s hs
    obtain ⟨t, ht, htc⟩ := hlo.2.2
    refine ⟨L5, i1, i2, hg5, t, ht, ?_⟩
    have := ((hup L hd).1 s hs.toBoxFamily).2 hng
    exact_mod_cast (show (s.card : ℝ) < t.card by nlinarith)

/-- Consequence of the finiteness assertion: `m_K(X) = o(π(X))` as the degree tends to
infinity, uniformly for all large `X`. -/
theorem small_of_large_degree (Hfin : FinitenessAssertion) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ᶠ X in atTop, ∀ (L : Subfield ℝ) [NumberField L] [IsTotallyReal L],
      D ≤ finrank ℚ L → ∀ s, BoxFamily L X s → (s.card : ℝ) < ε * primePi X := by
  obtain ⟨F, hF⟩ := Hfin (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  refine ⟨F.sup (fun L => finrank ℚ L) + 2, ?_⟩
  filter_upwards [hF] with X hX
  intro L _ _ hD s hs
  have hd : 2 ≤ finrank ℚ L := le_trans (by omega) hD
  by_contra hc
  push Not at hc
  have hmem := hX L hd s hs (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (primePi_nonneg X)) hc)
  have := Finset.le_sup (f := fun L : Subfield ℝ => finrank ℚ L) hmem
  omega

/-- Consequence of the finiteness assertion: `m_K(X) = o(π(X))` as the discriminant tends to
infinity, uniformly for all large `X`. -/
theorem small_of_large_discr (Hfin : FinitenessAssertion) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ᶠ X in atTop, ∀ (L : Subfield ℝ) [NumberField L] [IsTotallyReal L],
      2 ≤ finrank ℚ L → D ≤ (discr L).natAbs → ∀ s, BoxFamily L X s →
        (s.card : ℝ) < ε * primePi X := by
  classical
  obtain ⟨F, hF⟩ := Hfin (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  set δ : Subfield ℝ → ℕ := fun L => if h : NumberField L then (@discr L _ h).natAbs else 0
  refine ⟨F.sup δ + 1, ?_⟩
  filter_upwards [hF] with X hX
  intro L inst _ hd hD s hs
  by_contra hc
  push Not at hc
  have hmem := hX L hd s hs (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (primePi_nonneg X)) hc)
  have := Finset.le_sup (f := δ) hmem
  have hδ : δ L = (discr L).natAbs := by simp [δ, inst]
  rw [hδ] at this
  omega

end Erdos951Shapiro

end
