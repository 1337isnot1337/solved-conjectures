import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Cast

/-!
# Two self-contained ingredients of the separation proof (proof.md)

* `small_solution` — **Estimate 1** (small solutions, the basic Siegel lemma): `r ≤ (1-η)N`
  homogeneous integer equations in `N` unknowns with entries at most `e^h` have a nonzero
  integer solution with all entries at most `exp((h + log 2N)/η)`.  Derived from Mathlib's
  `Int.Matrix.exists_ne_zero_int_vec_norm_le`.
* Section 3, **choice of subspaces**: for linear maps `C_λ : V → W` the excess
  `f(U) = ∑ dim U_λ - ρ dim ∑ C_λ U_λ` is supermodular (`excess_supermodular`); a maximizer
  of the dimension ratio with largest total dimension exists and is unique
  (`exists_unique_ratio_maximizer`); the maximal ratio lies between
  `#λ · dim V / dim W` and `#λ` (`ratio_max_bounds`), and for the note's dimensions
  `D/30 ≤ (D+1) s / r` (`shift_ratio_lower`).
-/

namespace Erdos288HarmonicIntervals

open Matrix Finset Module

attribute [local instance] Matrix.seminormedAddCommGroup

/-- **Estimate 1 (small solutions).** Let `A` be an `r × N` integer matrix with entries of
absolute value at most `e^h` (`h ≥ 0`), and `r ≤ (1-η) N` with `0 < η ≤ 1`, `N ≥ 1`.
Then `A t = 0` has a nonzero integer solution with `|t_j| ≤ exp((h + log (2N))/η)`. -/
theorem small_solution {r N : ℕ} (A : Matrix (Fin r) (Fin N) ℤ) {h η : ℝ} (hh : 0 ≤ h)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ Real.exp h) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hr : (r : ℝ) ≤ (1 - η) * N) (hN : 1 ≤ N) :
    ∃ t : Fin N → ℤ, t ≠ 0 ∧ A *ᵥ t = 0 ∧
      ∀ j, |(t j : ℝ)| ≤ Real.exp ((h + Real.log (2 * N)) / η) := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2N : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hexp1 : 1 ≤ Real.exp ((h + Real.log (2 * N)) / η) :=
    Real.one_le_exp (div_nonneg (by linarith) hη0.le)
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · refine ⟨fun _ => 1, fun h0 => by simpa using congrFun h0 ⟨0, hN⟩, ?_, fun j => by
    rw [Int.cast_one, abs_one]; exact hexp1⟩
    funext i; exact i.elim0
  have hrN : r < N := by
    have : (r : ℝ) < N := by nlinarith
    exact_mod_cast this
  obtain ⟨t, ht0, hAt, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by simpa using hrN) (by simpa using hr0)
  simp only [Fintype.card_fin] at hnorm
  refine ⟨t, ht0, hAt, fun j => ?_⟩
  have hnA : ‖A‖ ≤ Real.exp h := by
    rw [Matrix.norm_le_iff (Real.exp_pos h).le]
    intro i j; rw [Int.norm_eq_abs]; exact hA i j
  have hmax : max 1 ‖A‖ ≤ Real.exp h := max_le (Real.one_le_exp hh) hnA
  have hX1 : 1 ≤ (N : ℝ) * max 1 ‖A‖ := by nlinarith [le_max_left (1 : ℝ) ‖A‖]
  have hNr : (0 : ℝ) < N - r := by
    have : (r : ℝ) < N := by exact_mod_cast hrN
    linarith
  have hexp_le : (r : ℝ) / (N - r) ≤ (1 - η) / η := by
    rw [div_le_div_iff₀ hNr hη0]
    nlinarith
  have htj : |(t j : ℝ)| ≤ ‖t‖ := by
    rw [← Int.norm_eq_abs]; exact norm_le_pi_norm t j
  have hNpos : (0 : ℝ) < N := by linarith
  calc |(t j : ℝ)| ≤ ‖t‖ := htj
    _ ≤ ((N : ℝ) * max 1 ‖A‖) ^ ((r : ℝ) / (N - r)) := hnorm
    _ ≤ ((N : ℝ) * max 1 ‖A‖) ^ ((1 - η) / η) := Real.rpow_le_rpow_of_exponent_le hX1 hexp_le
    _ ≤ ((N : ℝ) * Real.exp h) ^ ((1 - η) / η) := by
        gcongr
    _ = Real.exp ((1 - η) / η * (Real.log N + h)) := by
        rw [Real.rpow_def_of_pos (by positivity), Real.log_mul hNpos.ne' (Real.exp_pos h).ne',
          Real.log_exp, mul_comm]
    _ ≤ Real.exp ((h + Real.log (2 * N)) / η) := by
        apply Real.exp_le_exp.2
        have hl : Real.log N ≤ Real.log (2 * N) := Real.log_le_log hNpos (by linarith)
        have hlN : 0 ≤ Real.log N := Real.log_nonneg hNR
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hη0]
        nlinarith

/-! ### Section 3: subspace tuples with a controlled dimension ratio -/

section subspaces

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype ι]

/-- Total dimension `∑_λ dim U_λ` of a tuple of subspaces. -/
noncomputable def tupleTot (U : ι → Submodule K V) : ℕ := ∑ l, finrank K (U l)

/-- The image sum `∑_λ C_λ U_λ`. -/
def tupleImg (C : ι → V →ₗ[K] W) (U : ι → Submodule K V) : Submodule K W :=
  ⨆ l, (U l).map (C l)

/-- The excess `f(U) = ∑ dim U_λ - ρ dim ∑ C_λ U_λ`. -/
noncomputable def excess (C : ι → V →ₗ[K] W) (ρ : ℝ) (U : ι → Submodule K V) : ℝ :=
  tupleTot U - ρ * finrank K (tupleImg C U)

omit [FiniteDimensional K V] [FiniteDimensional K W] [Fintype ι] in
theorem tupleImg_sup (C : ι → V →ₗ[K] W) (U U' : ι → Submodule K V) :
    tupleImg C (U ⊔ U') = tupleImg C U ⊔ tupleImg C U' := by
  simp only [tupleImg, Pi.sup_apply, Submodule.map_sup, iSup_sup_eq]

omit [FiniteDimensional K V] [FiniteDimensional K W] [Fintype ι] in
theorem tupleImg_inf_le (C : ι → V →ₗ[K] W) (U U' : ι → Submodule K V) :
    tupleImg C (U ⊓ U') ≤ tupleImg C U ⊓ tupleImg C U' := by
  simp only [tupleImg, Pi.inf_apply]
  exact le_inf (iSup_mono fun l => Submodule.map_mono inf_le_left)
    (iSup_mono fun l => Submodule.map_mono inf_le_right)

theorem tupleTot_sup_add_inf (U U' : ι → Submodule K V) :
    tupleTot (U ⊔ U') + tupleTot (U ⊓ U') = tupleTot U + tupleTot U' := by
  simp only [tupleTot, Pi.sup_apply, Pi.inf_apply, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => Submodule.finrank_sup_add_finrank_inf_eq _ _

/-- **Supermodularity** (Section 3): `f(U + V) + f(U ∩ V) ≥ f(U) + f(V)` for `ρ ≥ 0`. -/
theorem excess_supermodular (C : ι → V →ₗ[K] W) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (U U' : ι → Submodule K V) :
    excess C ρ U + excess C ρ U' ≤ excess C ρ (U ⊔ U') + excess C ρ (U ⊓ U') := by
  have h1 := tupleTot_sup_add_inf U U'
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (tupleImg C U) (tupleImg C U')
  have h3 := Submodule.finrank_mono (tupleImg_inf_le C U U')
  rw [← tupleImg_sup] at h2
  have h1' : ((tupleTot (U ⊔ U') : ℕ) : ℝ) + tupleTot (U ⊓ U') = tupleTot U + tupleTot U' := by
    exact_mod_cast h1
  have h2' : ((finrank K (tupleImg C (U ⊔ U')) : ℕ) : ℝ) +
      finrank K ↥(tupleImg C U ⊓ tupleImg C U') =
      finrank K (tupleImg C U) + finrank K (tupleImg C U') := by exact_mod_cast h2
  have h3' : ((finrank K (tupleImg C (U ⊓ U')) : ℕ) : ℝ) ≤
      finrank K ↥(tupleImg C U ⊓ tupleImg C U') := by exact_mod_cast h3
  simp only [excess]
  nlinarith

/-- **Uniqueness** (Section 3): if `f ≤ 0` everywhere, the tuples with `f = 0` of largest total
dimension coincide. -/
theorem maximizer_unique (C : ι → V →ₗ[K] W) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hle : ∀ U, excess C ρ U ≤ 0) {U U' : ι → Submodule K V}
    (hU : excess C ρ U = 0) (hU' : excess C ρ U' = 0)
    (hmax : ∀ X, excess C ρ X = 0 → tupleTot X ≤ tupleTot U)
    (hmax' : ∀ X, excess C ρ X = 0 → tupleTot X ≤ tupleTot U') : U = U' := by
  have hsup : excess C ρ (U ⊔ U') = 0 := by
    have := excess_supermodular C hρ U U'
    have := hle (U ⊔ U'); have := hle (U ⊓ U')
    linarith
  -- a tuple below `X` with the same total dimension equals `X`
  have key : ∀ X Y : ι → Submodule K V, X ≤ Y → tupleTot Y ≤ tupleTot X → X = Y := by
    intro X Y hXY hle'
    have hmono : ∀ l, finrank K (X l) ≤ finrank K (Y l) := fun l => Submodule.finrank_mono (hXY l)
    have heq : ∀ l ∈ (univ : Finset ι), finrank K (X l) = finrank K (Y l) := by
      have hs : ∑ l, finrank K (X l) = ∑ l, finrank K (Y l) :=
        le_antisymm (sum_le_sum fun l _ => hmono l) hle'
      exact (sum_eq_sum_iff_of_le fun l _ => hmono l).1 hs
    funext l
    exact Submodule.eq_of_le_of_finrank_eq (hXY l) (heq l (mem_univ l))
  have e1 := key U (U ⊔ U') le_sup_left (hmax _ hsup)
  have e2 := key U' (U ⊔ U') le_sup_right (hmax' _ hsup)
  exact e1.trans e2.symm

variable (C : ι → V →ₗ[K] W)

/-- The dimension ratio `∑ dim U_λ / dim ∑ C_λ U_λ`. -/
noncomputable def dimRatio (U : ι → Submodule K V) : ℝ :=
  (tupleTot U : ℝ) / finrank K (tupleImg C U)

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem tupleImg_ne_bot {C : ι → V →ₗ[K] W} (hC : ∀ l, Function.Injective (C l))
    {U : ι → Submodule K V} (hU : U ≠ ⊥) : tupleImg C U ≠ ⊥ := by
  obtain ⟨l, hl⟩ : ∃ l, U l ≠ ⊥ := by
    by_contra h; push Not at h; exact hU (funext h)
  intro hbot
  have : (U l).map (C l) ≤ tupleImg C U := le_iSup (fun l => (U l).map (C l)) l
  rw [hbot, le_bot_iff, ← Submodule.map_bot (C l)] at this
  exact hl (Submodule.map_injective_of_injective (hC l) this)

omit [FiniteDimensional K V] in
theorem finrank_tupleImg_pos {C : ι → V →ₗ[K] W} (hC : ∀ l, Function.Injective (C l))
    {U : ι → Submodule K V} (hU : U ≠ ⊥) : 0 < finrank K (tupleImg C U) :=
  Nat.pos_of_ne_zero fun h => tupleImg_ne_bot hC hU (Submodule.finrank_eq_zero.1 h)

theorem tupleTot_le (U : ι → Submodule K V) : tupleTot U ≤ Fintype.card ι * finrank K V := by
  calc tupleTot U ≤ ∑ _l : ι, finrank K V := sum_le_sum fun l _ => Submodule.finrank_le _
    _ = _ := by simp

omit [FiniteDimensional K V] in
theorem excess_bot (ρ : ℝ) : excess C ρ (⊥ : ι → Submodule K V) = 0 := by
  have h1 : tupleTot (⊥ : ι → Submodule K V) = 0 := by simp [tupleTot]
  have h2 : tupleImg C (⊥ : ι → Submodule K V) = ⊥ := by simp [tupleImg]
  simp [excess, h1, h2]

/-- **Existence and uniqueness of the chosen tuple** (Section 3).  If all `C_λ` are
injective and `V ≠ 0`, the ratio `∑ dim U_λ / dim ∑ C_λ U_λ` over nonzero tuples attains a
maximum `ρ`, and among the maximizing tuples there is exactly one of largest total
dimension. -/
theorem exists_unique_ratio_maximizer [Nonempty ι] [Nontrivial V]
    (hC : ∀ l, Function.Injective (C l)) :
    ∃ ρ : ℝ, (∃ U : ι → Submodule K V, U ≠ ⊥ ∧ dimRatio C U = ρ) ∧
      (∀ U : ι → Submodule K V, U ≠ ⊥ → dimRatio C U ≤ ρ) ∧
      ∃! U : ι → Submodule K V, U ≠ ⊥ ∧ dimRatio C U = ρ ∧
        ∀ U' : ι → Submodule K V, U' ≠ ⊥ → dimRatio C U' = ρ → tupleTot U' ≤ tupleTot U := by
  classical
  -- the finitely many attained pairs `(total, image dimension)`
  set T : Set (ℕ × ℕ) := {p | ∃ U : ι → Submodule K V, U ≠ ⊥ ∧
    p = (tupleTot U, finrank K (tupleImg C U))}
  have hTfin : T.Finite := by
    refine (Set.finite_Iic (Fintype.card ι * finrank K V, finrank K W)).subset ?_
    rintro p ⟨U, _, rfl⟩
    exact ⟨tupleTot_le U, Submodule.finrank_le _⟩
  have hTne : T.Nonempty := ⟨_, ⊤, by simp, rfl⟩
  obtain ⟨p₀, ⟨U₀, hU₀, rfl⟩, hp₀⟩ :=
    Set.exists_max_image T (fun p : ℕ × ℕ => (p.1 : ℝ) / p.2) hTfin hTne
  set ρ := dimRatio C U₀ with hρ
  have hratio_le : ∀ U : ι → Submodule K V, U ≠ ⊥ → dimRatio C U ≤ ρ := fun U hU =>
    hp₀ _ ⟨U, hU, rfl⟩
  have hρ0 : 0 ≤ ρ := div_nonneg (by positivity) (by positivity)
  have hexc_le : ∀ U, excess C ρ U ≤ 0 := by
    intro U
    by_cases hU : U = ⊥
    · rw [hU, excess_bot]
    · have hpos : (0 : ℝ) < finrank K (tupleImg C U) := by
        exact_mod_cast finrank_tupleImg_pos hC hU
      have := hratio_le U hU
      rw [dimRatio, div_le_iff₀ hpos] at this
      simp only [excess]; linarith
  have hexc_eq : ∀ U, U ≠ ⊥ → (excess C ρ U = 0 ↔ dimRatio C U = ρ) := by
    intro U hU
    have hpos : (0 : ℝ) < finrank K (tupleImg C U) := by exact_mod_cast finrank_tupleImg_pos hC hU
    simp only [excess, dimRatio]
    constructor
    · intro h; rw [div_eq_iff hpos.ne']; linarith
    · intro h; rw [div_eq_iff hpos.ne'] at h; linarith
  -- among maximizers, one of largest total dimension
  set S : Set ℕ := {n | ∃ U : ι → Submodule K V, U ≠ ⊥ ∧ dimRatio C U = ρ ∧ n = tupleTot U}
  have hSfin : S.Finite := (Set.finite_Iic (Fintype.card ι * finrank K V)).subset
    (by rintro n ⟨U, _, _, rfl⟩; exact tupleTot_le U)
  obtain ⟨n₁, ⟨U₁, hU₁, hr₁, rfl⟩, hn₁⟩ :=
    Set.exists_max_image S id hSfin ⟨_, U₀, hU₀, rfl, rfl⟩
  refine ⟨ρ, ⟨U₀, hU₀, rfl⟩, hratio_le, U₁, ⟨hU₁, hr₁, fun U' hU' hr' => hn₁ _ ⟨U', hU', hr', rfl⟩⟩,
    ?_⟩
  rintro U₂ ⟨hU₂, hr₂, hmax₂⟩
  have hmaxX : ∀ (Y : ι → Submodule K V),
      (∀ U', U' ≠ ⊥ → dimRatio C U' = ρ → tupleTot U' ≤ tupleTot Y) →
      ∀ X, excess C ρ X = 0 → tupleTot X ≤ tupleTot Y := by
    intro Y hY X hX
    by_cases hXb : X = ⊥
    · rw [hXb]; simp [tupleTot]
    · exact hY X hXb ((hexc_eq X hXb).1 hX)
  exact maximizer_unique C hρ0 hexc_le ((hexc_eq U₂ hU₂).2 hr₂) ((hexc_eq U₁ hU₁).2 hr₁)
    (hmaxX U₂ hmax₂) (hmaxX U₁ fun U' hU' hr' => hn₁ _ ⟨U', hU', hr', rfl⟩)

omit [FiniteDimensional K V] in
/-- **Bounds for the ratio** (Section 4): with injective `C_λ`, every nonzero tuple has ratio at
most `#λ`, and the full tuple has ratio at least `#λ · dim V / dim W`. -/
theorem ratio_max_bounds (hC : ∀ l, Function.Injective (C l)) :
    (∀ U : ι → Submodule K V, U ≠ ⊥ → dimRatio C U ≤ Fintype.card ι) ∧
      ((Fintype.card ι : ℝ) * finrank K V / finrank K W ≤
        dimRatio C (⊤ : ι → Submodule K V)) := by
  constructor
  · intro U hU
    have hpos : (0 : ℝ) < finrank K (tupleImg C U) := by exact_mod_cast finrank_tupleImg_pos hC hU
    rw [dimRatio, div_le_iff₀ hpos]
    have : tupleTot U ≤ Fintype.card ι * finrank K (tupleImg C U) := by
      calc tupleTot U = ∑ l, finrank K ((U l).map (C l)) := by
            simp only [tupleTot]
            exact sum_congr rfl fun l _ =>
              (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (hC l) _))
        _ ≤ ∑ _l : ι, finrank K (tupleImg C U) := sum_le_sum fun l _ =>
            Submodule.finrank_mono (le_iSup (fun l => (U l).map (C l)) l)
        _ = _ := by simp
    exact_mod_cast this
  · have htot : tupleTot (⊤ : ι → Submodule K V) = Fintype.card ι * finrank K V := by
      simp [tupleTot]
    rw [dimRatio, htot]
    rcases Nat.eq_zero_or_pos (finrank K (tupleImg C (⊤ : ι → Submodule K V))) with h | h
    · rcases isEmpty_or_nonempty ι with hι | hι
      · simp [Fintype.card_eq_zero]
      · rcases Nat.eq_zero_or_pos (finrank K V) with hV | hV
        · simp [hV]
        · exfalso
          have : Nontrivial V := Module.nontrivial_of_finrank_pos hV
          have := finrank_tupleImg_pos hC (U := (⊤ : ι → Submodule K V)) (by
            intro h0
            have := congrFun h0 (Classical.arbitrary ι)
            exact top_ne_bot this)
          omega
    · push_cast
      apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h)
      exact_mod_cast Submodule.finrank_le _

end subspaces

/-- The numerical lower bound of Section 4: with `s = (D+2 choose 2)` monomials and
`r = (2D+1)(4D+1)` target coordinates, `D/30 ≤ (D+1) s / r`. -/
theorem shift_ratio_lower (D : ℕ) :
    (D : ℝ) / 30 ≤ ((D + 1) * (D + 2).choose 2 : ℕ) / ((2 * D + 1) * (4 * D + 1) : ℕ) := by
  have hc : ((D + 2).choose 2 : ℝ) = (D + 2) * (D + 1) / 2 := by
    rw [Nat.cast_choose_two ℝ]; push_cast; ring
  push_cast
  rw [hc, div_le_div_iff₀ (by norm_num) (by positivity)]
  have hD : (0 : ℝ) ≤ D := by positivity
  nlinarith [sq_nonneg (D : ℝ), mul_nonneg hD (sq_nonneg (D : ℝ))]

end Erdos288HarmonicIntervals
