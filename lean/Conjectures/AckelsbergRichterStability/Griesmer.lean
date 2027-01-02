import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.GroupTheory.Index

/-!
# Griesmer's inverse theorem

The only published result that is not proved in this development is Theorem 1.15 of J. T.
Griesmer, *Semicontinuity of structure for small sumsets in compact abelian groups*.  It is stated
here in the generality of the source, as the proposition `GriesmerTheorem`.  The source says that
exactly one of its three conclusions holds; `GriesmerTheorem` only asks for at least one, which is
weaker.  The groups are Hausdorff and live in the universe `Type`.

`GriesmerTheorem.finite` is the specialization to finite cyclic groups.
-/

namespace AckelsbergRichterStability

open MeasureTheory Set
open scoped Pointwise

section Definitions

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- The inner measure: the supremum of the measures of the compact subsets. -/
noncomputable def innerReal (m : Measure G) (S : Set G) : ℝ :=
  (⨆ (C : Set G) (_ : C ⊆ S) (_ : IsCompact C), m C).toReal

/-- `S` is `ε`-periodic with respect to `K`. -/
def EpsPeriodic (m : Measure G) (ε : ℝ) (K : AddSubgroup G) (S : Set G) : Prop :=
  m.real (S + K) - innerReal m S ≤ ε * m.real K

/-- `S₁ ∪ S₀` is an `ε`-quasi-periodic decomposition of `S` with respect to `K`. -/
structure QuasiPeriodic (m : Measure G) (ε : ℝ) (K : AddSubgroup G) (S S₁ S₀ : Set G) : Prop where
  union : S = S₁ ∪ S₀
  nonempty : S₀.Nonempty
  disjoint : (S₁ + (K : Set G)) ∩ S₀ = ∅
  periodic : EpsPeriodic m ε K S₁
  coset : ∃ g : G, S₀ ⊆ g +ᵥ (K : Set G)

/-- The interval `[a, b] + ℤ` of the circle. -/
def circleInterval (a b : ℝ) : Set UnitAddCircle := (fun x : ℝ => (x : UnitAddCircle)) '' Icc a b

/-- The progression `p, p + 1, …, p + l` of common difference one. -/
def progression {N : ℕ} (p : ZMod N) (l : ℕ) : Set (ZMod N) := {x | ∃ j ≤ l, x = p + (j : ℕ)}

/-- Parallel Bohr intervals in the subgroup `K`, as subsets of `G`. -/
def ParallelBohr (m : Measure G) (K : AddSubgroup G) (A B : Set G) : Prop :=
  ∃ τ : K →+ UnitAddCircle, NullMeasurable τ (m.comap ((↑) : K → G)) ∧ Function.Surjective τ ∧
    ∃ a b a' b' : ℝ, (0 < b - a ∧ b - a ≤ 1) ∧ (0 < b' - a' ∧ b' - a' ≤ 1) ∧
      A = (↑) '' (τ ⁻¹' circleInterval a b) ∧ B = (↑) '' (τ ⁻¹' circleInterval a' b')

/-- Parallel `N`-cyclic progressions in the subgroup `K`, as subsets of `G`. -/
def ParallelCyclic (m : Measure G) (K : AddSubgroup G) (N : ℕ) (A B : Set G) : Prop :=
  ∃ τ : K →+ ZMod N, NullMeasurable τ (m.comap ((↑) : K → G)) ∧ Function.Surjective τ ∧
    ∃ (p q : ZMod N) (k l : ℕ),
      A = (↑) '' (τ ⁻¹' progression p k) ∧ B = (↑) '' (τ ⁻¹' progression q l)

end Definitions

/-- **Griesmer, Theorem 1.15** (arXiv:1807.01694), with "exactly one of the conclusions" weakened
to "one of the conclusions". -/
def GriesmerTheorem : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ d : ℕ,
    ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsAddHaarMeasure]
      [IsProbabilityMeasure m] [m.Regular] (A B : Set G),
      NullMeasurableSet A m → NullMeasurableSet B m → ε < m.real A → ε < m.real B →
      innerReal m (A + B) ≤ m.real A + m.real B + δ →
      ∃ K : AddSubgroup G, IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧ K.index ≤ d ∧
        ((EpsPeriodic m ε K (A + B) ∧ m.real (A + B + K) ≤ m.real (A + K) + m.real (B + K)) ∨
        (¬ EpsPeriodic m ε K (A + B) ∧ ∃ A₁ A₀ B₁ B₀ : Set G,
          QuasiPeriodic m ε K A A₁ A₀ ∧ QuasiPeriodic m ε K B B₁ B₀ ∧
          (A₁.Nonempty ∨ B₁.Nonempty) ∧
          innerReal m (A₀ + B₀) ≤ m.real A₀ + m.real B₀ + ε * m.real K) ∨
        (innerReal m (A + B) < (1 - ε) * m.real K ∧ ∃ A' B' : Set G, A' ⊆ K ∧ B' ⊆ K ∧
          m.real A' < m.real A + ε ∧ m.real B' < m.real B + ε ∧
          (∃ a b : G, A ⊆ a +ᵥ A' ∧ B ⊆ b +ᵥ B') ∧
          (ParallelBohr m K A' B' ∨ ∃ N : ℕ, d < N ∧ ParallelCyclic m K N A' B')))

/-! ### Finite cyclic groups -/

section Finite

variable {Q : ℕ} [NeZero Q]

/-- The uniform probability on a finite cyclic group. -/
noncomputable def unif (Q : ℕ) [NeZero Q] : Measure (ZMod Q) := Measure.addHaarMeasure ⊤

instance : (unif Q).IsAddHaarMeasure := by unfold unif; infer_instance
instance : (unif Q).Regular := by unfold unif; infer_instance
instance : IsProbabilityMeasure (unif Q) := ⟨Measure.addHaarMeasure_self⟩

theorem unif_real (S : Set (ZMod Q)) : (unif Q).real S = (S.ncard : ℝ) / Q := by
  classical
  have h1 : ∀ S : Finset (ZMod Q), (unif Q).real S = S.card * (unif Q).real {0} := by
    intro S
    rw [← sum_measureReal_singleton]
    rw [Finset.sum_congr rfl fun x _ => ?_, Finset.sum_const, nsmul_eq_mul]
    have := measure_preimage_add (unif Q) (-x) {0}
    rw [Measure.real, Measure.real, ← this]
    congr 2
    ext y
    simp [eq_comm]
  have h2 := h1 Finset.univ
  rw [Finset.coe_univ, probReal_univ, Finset.card_univ, ZMod.card] at h2
  have hQ : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Q)
  have h3 := h1 S.toFinset
  rw [coe_toFinset, ← ncard_eq_toFinset_card'] at h3
  rw [h3]
  field_simp
  linear_combination (-(S.ncard : ℝ)) * h2

theorem inner_unif (S : Set (ZMod Q)) : innerReal (unif Q) S = (S.ncard : ℝ) / Q := by
  rw [← unif_real, innerReal, Measure.real]
  congr 1
  exact le_antisymm (iSup_le fun C => iSup_le fun h => iSup_le fun _ => measure_mono h)
    (le_iSup_of_le S (le_iSup_of_le le_rfl (le_iSup_of_le S.toFinite.isCompact le_rfl)))

/-- The data of a quasi-periodic decomposition in a finite group. -/
structure FinQuasi (ε : ℝ) (K : AddSubgroup (ZMod Q)) (S S₁ S₀ : Set (ZMod Q)) : Prop where
  union : S = S₁ ∪ S₀
  nonempty : S₀.Nonempty
  disjoint : (S₁ + (K : Set (ZMod Q))) ∩ S₀ = ∅
  periodic : ((S₁ + K).ncard : ℝ) - S₁.ncard ≤ ε * (K : Set (ZMod Q)).ncard
  coset : ∃ g : ZMod Q, S₀ ⊆ g +ᵥ (K : Set (ZMod Q))

theorem infinite_circle : Infinite UnitAddCircle := by
  have : Infinite (Ico (0 : ℝ) (0 + 1)) := (Ico_infinite (by norm_num)).to_subtype
  exact Infinite.of_injective _ (AddCircle.equivIco (1 : ℝ) 0).symm.injective

/-- Griesmer's theorem in the finite cyclic groups, in terms of cardinalities. -/
theorem GriesmerTheorem.finite (h : GriesmerTheorem) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ d : ℕ, ∀ (Q : ℕ) [NeZero Q] (A B : Set (ZMod Q)),
      ε * Q < A.ncard → ε * Q < B.ncard → ((A + B).ncard : ℝ) ≤ A.ncard + B.ncard + δ * Q →
      ∃ K : AddSubgroup (ZMod Q), K.index ≤ d ∧
        ((((A + B + K).ncard : ℝ) - (A + B).ncard ≤ ε * (K : Set (ZMod Q)).ncard) ∨
        (∃ A₁ A₀ B₁ B₀ : Set (ZMod Q), FinQuasi ε K A A₁ A₀ ∧ FinQuasi ε K B B₁ B₀ ∧
          (A₁.Nonempty ∨ B₁.Nonempty) ∧
          ((A₀ + B₀).ncard : ℝ) ≤ A₀.ncard + B₀.ncard + ε * (K : Set (ZMod Q)).ncard) ∨
        (∃ A' B' : Set (ZMod Q), (A'.ncard : ℝ) < A.ncard + ε * Q ∧
          (B'.ncard : ℝ) < B.ncard + ε * Q ∧ (∃ a b : ZMod Q, A ⊆ a +ᵥ A' ∧ B ⊆ b +ᵥ B') ∧
          ∃ N : ℕ, d < N ∧ ∃ τ : K →+ ZMod N, Function.Surjective τ ∧
            ∃ (p q : ZMod N) (k l : ℕ),
              A' = (↑) '' (τ ⁻¹' progression p k) ∧ B' = (↑) '' (τ ⁻¹' progression q l))) := by
  obtain ⟨δ, hδ, d, hd⟩ := h ε hε
  refine ⟨δ, hδ, d, fun Q _ A B hA hB hAB => ?_⟩
  have hQ : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  have per : ∀ (K : AddSubgroup (ZMod Q)) (S : Set (ZMod Q)), EpsPeriodic (unif Q) ε K S →
      ((S + K).ncard : ℝ) - S.ncard ≤ ε * (K : Set (ZMod Q)).ncard := by
    intro K S hS
    rw [EpsPeriodic, inner_unif, unif_real, unif_real, ← sub_div, mul_div_assoc', div_le_div_iff_of_pos_right hQ] at hS
    exact hS
  have quasi : ∀ (K : AddSubgroup (ZMod Q)) (S S₁ S₀ : Set (ZMod Q)),
      QuasiPeriodic (unif Q) ε K S S₁ S₀ → FinQuasi ε K S S₁ S₀ := fun K S S₁ S₀ hS =>
    ⟨hS.union, hS.nonempty, hS.disjoint, per K S₁ hS.periodic, hS.coset⟩
  obtain ⟨K, -, -, hK, h1⟩ := hd (ZMod Q) (unif Q) A B A.toFinite.measurableSet.nullMeasurableSet
    B.toFinite.measurableSet.nullMeasurableSet (by rw [unif_real, lt_div_iff₀ hQ]; exact hA)
    (by rw [unif_real, lt_div_iff₀ hQ]; exact hB) (by
      rw [inner_unif, unif_real, unif_real, ← add_div, div_add' _ _ _ hQ.ne',
        div_le_div_iff_of_pos_right hQ]
      exact hAB)
  refine ⟨K, hK, ?_⟩
  rcases h1 with h1 | ⟨-, A₁, A₀, B₁, B₀, hA', hB', hne, h2⟩ |
    ⟨-, A', B', -, -, hA', hB', hab, h2 | ⟨N, hN, τ, -, hs, p, q, k, l, h3, h4⟩⟩
  · exact .inl (per K _ h1.1)
  · refine .inr (.inl ⟨A₁, A₀, B₁, B₀, quasi K _ _ _ hA', quasi K _ _ _ hB', hne, ?_⟩)
    rw [inner_unif, unif_real, unif_real, unif_real, mul_div_assoc', ← add_div, ← add_div,
      div_le_div_iff_of_pos_right hQ] at h2
    exact h2
  · obtain ⟨τ, -, hs, -⟩ := h2
    have : Finite UnitAddCircle := Finite.of_surjective τ hs
    exact (infinite_circle.not_finite this).elim
  · refine .inr (.inr ⟨A', B', ?_, ?_, hab, N, hN, τ, hs, p, q, k, l, h3, h4⟩)
    · rwa [unif_real, unif_real, div_add' _ _ _ hQ.ne', div_lt_div_iff_of_pos_right hQ] at hA'
    · rwa [unif_real, unif_real, div_add' _ _ _ hQ.ne', div_lt_div_iff_of_pos_right hQ] at hB'

end Finite

end AckelsbergRichterStability
