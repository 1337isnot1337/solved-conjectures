import Conjectures.LiftingsRespectCoordinates.Density
import Conjectures.LiftingsRespectCoordinates.Example
import Conjectures.LiftingsRespectCoordinates.Remarks

/-!
# Every product of probability spaces has a lifting that respects coordinates

A positive answer to Problem 346Z(a) in D. H. Fremlin, *Measure Theory*, Volume 3. The written proof
is in `results/liftings-respect-coordinates/PROOF.md`.

Main results:

* `exists_lifting_respectsCoordinates`: for every family of probability spaces, over an arbitrary
  index set, the completed product measure has a lifting `θ` such that `θ E` is determined by the
  coordinates in `J` whenever `E` is, for all sets `J` of coordinates at the same time.
* `exists_lifting_of_propertyStar`: Proposition 1, the reduction to finite sets of points.
* `exists_compatible_lowerDensities`: Proposition 2, the compatible lower densities on products of
  finite sets.
* `isLowerDensity_productDensity`, `propertyStar_productDensity`: Section 3, a lower density with
  property (∗) for every product.
* `exists_lifting_densityPoints`: the example of sequences of finite spaces.
* `exists_lifting_biasedCoin`: the coin with probabilities 1/3 and 2/3.
* `induced_liftings`, `liftFun_spec`, `liftFun_respectsCoordinates`: Remark 1.

The written proof uses Maharam's theorem. The formal proof does not: the module `Coupling` constructs
the required connection between a probability space and fair coins directly. No published theorem is
assumed.
-/

open MeasureTheory Set Filter

namespace LiftingsRespectCoordinates

universe u v

/-- A lifting for a measure `P`: a homomorphism of Boolean algebras from the algebra of measurable
sets to itself (a lattice homomorphism that preserves `∅` and the whole space, and hence complements)
such that the image of a null set is `∅` and every set differs from its image by a null set. -/
structure Lifting {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) extends
    BoundedLatticeHom {E : Set Ω // MeasurableSet E} {E : Set Ω // MeasurableSet E} where
  null : ∀ E : {E : Set Ω // MeasurableSet E}, P E.1 = 0 → (toFun E).1 = ∅
  ae_eq : ∀ E : {E : Set Ω // MeasurableSet E}, P (symmDiff E.1 (toFun E).1) = 0

/-- A lifting on the null-measurable sets is a lifting for the completed measure. -/
def IsLifting.toLifting {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ : Set Ω → Set Ω}
    (h : IsLifting P θ) : Lifting P.completion where
  toFun E := ⟨θ E.1, h.nullMeasurableSet E.2⟩
  map_sup' E F := Subtype.ext (h.union E.2 F.2)
  map_inf' E F := Subtype.ext (h.inter E.1 F.1 E.2 F.2)
  map_top' := Subtype.ext h.univ
  map_bot' := Subtype.ext h.empty
  null E hE := h.null E.1 ((Measure.completion_apply P E.1).symm.trans hE)
  ae_eq E := (Measure.completion_apply P _).trans
    (measure_symmDiff_eq_zero_iff.2 (h.ae_eq E.1 E.2).symm)

variable {ι : Type u} {X : ι → Type v} [∀ i, MeasurableSpace (X i)]

/-- **Theorem** (Fremlin's Problem 346Z(a)). For every family of probability spaces, the completed
product measure has a lifting that respects coordinates: if a set `E` in the domain of the completed
product measure is determined by the coordinates in `J`, then so is its image. The sets in this
domain are the measurable sets of `NullMeasurableSpace (∀ i, X i) (Measure.infinitePi μ)`. -/
theorem exists_lifting_respectsCoordinates (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ θ : Lifting (Measure.infinitePi μ).completion,
      ∀ (J : Set ι) (E : {E : Set (NullMeasurableSpace (∀ i, X i) (Measure.infinitePi μ)) //
        MeasurableSet E}), DeterminedBy (X := X) J E.1 →
          DeterminedBy (X := X) J (θ.toFun E).1 := by
  obtain ⟨θ, h1, h2⟩ := exists_isLifting_respectsCoordinates μ
  exact ⟨h1.toLifting, fun J E hE => h2 J E.1 E.2 hE⟩

/-- The example of sequences of finite (or countable) discrete spaces whose points all have positive
measure, such as the tosses of a biased coin: there is a lifting `θ` that respects coordinates such
that `θ E` contains all points at which `E` has density one along the first `n` coordinates. -/
theorem exists_lifting_densityPoints {X : ℕ → Type v} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)] (μ : ∀ n, Measure (X n))
    [∀ n, IsProbabilityMeasure (μ n)] (hpos : ∀ n a, μ n {a} ≠ 0) :
    ∃ θ : Set (∀ n, X n) → Set (∀ n, X n), IsLifting (Measure.infinitePi μ) θ ∧
      RespectsCoordinates (Measure.infinitePi μ) θ ∧
      ∀ E, NullMeasurableSet E (Measure.infinitePi μ) → densityPoints μ E ⊆ θ E :=
  exists_lifting_of_propertyStar μ (isLowerDensity_densityPoints μ hpos)
    (propertyStar_densityPoints μ hpos)

section Extra

/-- A lifting preserves complements. -/
theorem Lifting.compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (θ : Lifting P)
    (E : {E : Set Ω // MeasurableSet E}) : (θ.toFun Eᶜ).1 = (θ.toFun E).1ᶜ :=
  congrArg Subtype.val (map_compl' θ.toBoundedLatticeHom E)

/-- The biased coin of Problem EU: for sequences of independent tosses with probability `2/3` for
`true` there is a lifting that respects coordinates. -/
theorem exists_lifting_biasedCoin :
    ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ μ {true} = 2 / 3 ∧
      ∃ θ : Lifting (Measure.infinitePi fun _ : ℕ => μ).completion,
        ∀ (J : Set ℕ) (E : {E : Set (NullMeasurableSpace (ℕ → Bool)
            (Measure.infinitePi fun _ : ℕ => μ)) // MeasurableSet E}),
          DeterminedBy (X := fun _ => Bool) J E.1 →
            DeterminedBy (X := fun _ => Bool) J (θ.toFun E).1 := by
  have h : (2 / 3 : ENNReal) + 1 / 3 = 1 := by
    rw [← ENNReal.add_div, two_add_one_eq_three]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  let μ : Measure Bool := (2 / 3 : ENNReal) • Measure.dirac true + (1 / 3 : ENNReal) •
    Measure.dirac false
  have hμ : IsProbabilityMeasure μ := ⟨by simpa [μ] using h⟩
  exact ⟨μ, hμ, by simp [μ], exists_lifting_respectsCoordinates fun _ : ℕ => μ⟩

variable {ι : Type u} {X : ι → Type v} [∀ i, MeasurableSpace (X i)]

/-- The factors are probability spaces also after completion. -/
local instance (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    IsProbabilityMeasure (μ i).completion :=
  ⟨(Measure.completion_apply _ _).trans (measure_univ (μ := μ i))⟩

/-- The product measure of the completed factors. -/
noncomputable def completedPi (μ : ∀ i, Measure (X i)) :
    Measure (∀ i, NullMeasurableSpace (X i) (μ i)) :=
  Measure.infinitePi (X := fun i => NullMeasurableSpace (X i) (μ i)) fun i => (μ i).completion

/-- The identity map from the completed product to the product of the completed factors. -/
def toFactors (μ : ∀ i, Measure (X i)) (x : NullMeasurableSpace (∀ i, X i) (Measure.infinitePi μ)) :
    ∀ i, NullMeasurableSpace (X i) (μ i) := x

/-- The identity map from the product of the completed factors to the product. -/
def fromFactors (μ : ∀ i, Measure (X i)) (x : ∀ i, NullMeasurableSpace (X i) (μ i)) :
    ∀ i, X i := x

variable (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem measurePreserving_toFactors :
    MeasurePreserving (toFactors μ) (Measure.infinitePi μ).completion (completedPi μ) := by
  have hm : Measurable (toFactors μ) := by
    refine measurable_pi_iff.2 fun i s hs => ?_
    have hs' : NullMeasurableSet (α := X i) s (μ i) := hs
    exact hs'.preimage (measurePreserving_eval_infinitePi μ i).quasiMeasurePreserving
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have ht' : ∀ i, NullMeasurableSet (α := X i) (t i) (μ i) := ht
  rw [Measure.map_apply hm (.pi s.countable_toSet fun _ _ => ht _)]
  have h1 : (toFactors μ ⁻¹' (s : Set ι).pi t : Set (∀ i, X i)) =ᵐ[Measure.infinitePi μ]
      (s : Set ι).pi fun i => toMeasurable (μ i) (t i) := by
    have h2 : ∀ᵐ x ∂Measure.infinitePi μ, ∀ i ∈ s, (x i ∈ t i ↔ x i ∈ toMeasurable (μ i) (t i)) :=
      (Filter.eventually_all_finset s).2 fun i _ =>
        (measurePreserving_eval_infinitePi μ i).quasiMeasurePreserving.ae
          (ht' i).toMeasurable_ae_eq.symm.mem_iff
    refine Filter.Eventually.set_eq ?_
    filter_upwards [h2] with x hx
    exact forall₂_congr hx
  refine (Measure.completion_apply _ _).trans ((measure_congr h1).trans ?_)
  refine (Measure.infinitePi_pi μ fun i _ => measurableSet_toMeasurable _ _).trans ?_
  exact Finset.prod_congr rfl fun i _ =>
    (measure_toMeasurable _).trans (Measure.completion_apply _ _).symm

theorem measurePreserving_fromFactors :
    MeasurePreserving (fromFactors μ) (completedPi μ) (Measure.infinitePi μ) := by
  have hm : Measurable (fromFactors μ) := by
    refine measurable_pi_iff.2 fun i s hs => ?_
    have hs' : MeasurableSet (α := NullMeasurableSpace (X i) (μ i)) s := hs.nullMeasurableSet
    exact measurable_pi_apply (X := fun i => NullMeasurableSpace (X i) (μ i)) i hs'
  refine ⟨hm, Measure.eq_infinitePi μ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun _ _ => ht _)]
  refine (Measure.infinitePi_pi (X := fun i => NullMeasurableSpace (X i) (μ i))
    (fun i => (μ i).completion) (s := s) (t := t) fun i _ => (ht i).nullMeasurableSet).trans ?_
  exact Finset.prod_congr rfl fun i _ => Measure.completion_apply _ _

/-- Completion of the factors changes neither the domain of the completed product measure nor its
values (Fremlin, 254I). -/
theorem completion_factors (E : Set (∀ i, X i)) :
    (NullMeasurableSet (fromFactors μ ⁻¹' E) (completedPi μ) ↔
      NullMeasurableSet E (Measure.infinitePi μ)) ∧
    completedPi μ (fromFactors μ ⁻¹' E) = Measure.infinitePi μ E := by
  have h1 := measurePreserving_toFactors μ
  have h2 := measurePreserving_fromFactors μ
  refine ⟨⟨fun h => ?_, fun h => h.preimage h2.quasiMeasurePreserving⟩, le_antisymm ?_ ?_⟩
  · obtain ⟨t, ht, hEt⟩ := h.preimage h1.quasiMeasurePreserving
    have ht' : NullMeasurableSet (α := ∀ i, X i) t (Measure.infinitePi μ) := ht
    exact ht'.congr hEt.symm
  · obtain ⟨t, hEt, ht, h0⟩ := exists_measurable_superset (Measure.infinitePi μ) E
    rw [← h0, ← h2.measure_preimage ht.nullMeasurableSet]
    exact measure_mono (preimage_mono hEt)
  · obtain ⟨t, hEt, ht, h0⟩ := exists_measurable_superset (completedPi μ) (fromFactors μ ⁻¹' E)
    rw [← h0, ← h1.measure_preimage ht.nullMeasurableSet]
    exact (measure_mono (μ := Measure.infinitePi μ) hEt).trans (Measure.completion_apply _ _).ge

end Extra

end LiftingsRespectCoordinates
