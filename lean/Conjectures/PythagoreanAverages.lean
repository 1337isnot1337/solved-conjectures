import Conjectures.PythagoreanAverages.Bernoulli
import Conjectures.PythagoreanAverages.FinitelyGenerated
import Conjectures.PythagoreanAverages.LocalBound
import Conjectures.PythagoreanAverages.MovingBox

/-!
# Pythagorean averages for multiplicative actions

Let `T` be an action of the positive integers under multiplication by invertible maps preserving
a probability measure `μ`.  This module states the main results in explicit form.

* `first_row_vanishing`, `second_row_vanishing`: for a finitely generated action the averages of
  `∫ T_{mn} F · T_{m²-n²} G · T_{m²+n²} H` and `∫ T_{mn} F · T_{m²-n²} G · T_{m²-4n²} H` tend to
  zero if the projection of a function in an admissible position on the pretentious factor
  vanishes.
* `norm_vanishing`: the norm form, under condition (C) on the two functions.
* `norm_convergence`: convergence in `L²` for arbitrary bounded functions and finitely generated
  actions.
* `recurrence_limit`, `recurrence_limsup`: positivity of the limit for finitely generated
  actions, and of the upper limit under condition (C).

The lemma on prime counts is `prime_count_bound`, the estimate on moving boxes is
`moving_box_decay`, and the Bernoulli example is in `PythagoreanAverages.Bernoulli`.

Two published theorems are hypotheses of the results that use them: `FKMTheorem`
(Frantzikinakis–Klurman–Moreira, Theorem 3.1) and `FMTheorem` (Frantzikinakis–Mountakis,
Theorem 4.1).
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- **The first row.**  For a finitely generated action and bounded `F, G, H`, the averages over
`1 ≤ n < m ≤ N` of `∫ T_{mn} F · T_{m²-n²} G · T_{m²+n²} H dμ` tend to zero if the conditional
expectation of `F` or of `G` on the pretentious factor vanishes. -/
theorem first_row_vanishing (hFKM : FKMTheorem) {A : MultAction μ} (hA : A.IsFinitelyGenerated)
    {F G H : X → ℂ} (hF : MemLp F ∞ μ) (hG : MemLp G ∞ μ) (hH : MemLp H ∞ μ)
    (h : μ[F | A.pretFactor] =ᵐ[μ] 0 ∨ μ[G | A.pretFactor] =ᵐ[μ] 0) :
    Tendsto (fun N : ℕ => ((tri 1 N).card : ℂ)⁻¹ * ∑ z ∈ tri 1 N,
      ∫ x, F (A.T (z.1 * z.2).toPNat' x) * G (A.T (z.1 ^ 2 - z.2 ^ 2).toPNat' x) *
        H (A.T (z.1 ^ 2 + z.2 ^ 2).toPNat' x) ∂μ) atTop (𝓝 0) := by
  have hall : ∀ k, MemLp ((![F, G, H] : Fin 3 → X → ℂ) k) ∞ μ := fun k => by
    fin_cases k <;> assumption
  have key : Tendsto (fun N => A.tripleAvg rowOne 1 N ![F, G, H]) atTop (𝓝 0) := by
    rcases h with h | h
    · exact hA.tendsto_tripleAvg hFKM hall .first (i := 0) (by decide)
        ((A.isAperiodic_iff hFKM hF).mpr h)
    · exact hA.tendsto_tripleAvg hFKM hall .first (i := 1) (by decide)
        ((A.isAperiodic_iff hFKM hG).mpr h)
  refine key.congr fun N => ?_
  simp only [MultAction.tripleAvg, Fin.prod_univ_three]
  rfl

/-- **The second row.**  For a finitely generated action and bounded `F, G, H`, the averages over
`1 ≤ 2n < m ≤ N` of `∫ T_{mn} F · T_{m²-n²} G · T_{m²-4n²} H dμ` tend to zero if the conditional
expectation of any one of the functions on the pretentious factor vanishes. -/
theorem second_row_vanishing (hFKM : FKMTheorem) {A : MultAction μ} (hA : A.IsFinitelyGenerated)
    {F G H : X → ℂ} (hF : MemLp F ∞ μ) (hG : MemLp G ∞ μ) (hH : MemLp H ∞ μ)
    (h : μ[F | A.pretFactor] =ᵐ[μ] 0 ∨ μ[G | A.pretFactor] =ᵐ[μ] 0 ∨
      μ[H | A.pretFactor] =ᵐ[μ] 0) :
    Tendsto (fun N : ℕ => ((tri 2 N).card : ℂ)⁻¹ * ∑ z ∈ tri 2 N,
      ∫ x, F (A.T (z.1 * z.2).toPNat' x) * G (A.T (z.1 ^ 2 - z.2 ^ 2).toPNat' x) *
        H (A.T (z.1 ^ 2 - 4 * z.2 ^ 2).toPNat' x) ∂μ) atTop (𝓝 0) := by
  have hall : ∀ k, MemLp ((![F, G, H] : Fin 3 → X → ℂ) k) ∞ μ := fun k => by
    fin_cases k <;> assumption
  have hrow : IsRow rowTwo 2 := IsRow.second 1
  have key : Tendsto (fun N => A.tripleAvg rowTwo 2 N ![F, G, H]) atTop (𝓝 0) := by
    rcases h with h | h | h
    · exact hA.tendsto_tripleAvg hFKM hall hrow (i := 0) (by decide)
        ((A.isAperiodic_iff hFKM hF).mpr h)
    · exact hA.tendsto_tripleAvg hFKM hall hrow (i := 1) (by decide)
        ((A.isAperiodic_iff hFKM hG).mpr h)
    · exact hA.tendsto_tripleAvg hFKM hall hrow (i := 2) (by decide)
        ((A.isAperiodic_iff hFKM hH).mpr h)
  refine key.congr fun N => ?_
  simp only [MultAction.tripleAvg, Fin.prod_univ_three]
  rfl

/-- **Vanishing of the norm under condition (C).**  For either row, and any permutation of the
second row, if bounded `F, G` satisfy condition (C) and one of them has vanishing conditional
expectation on the pretentious factor, then `𝔼 (T_{P₁/P₃} F) (T_{P₂/P₃} G)` tends to zero in
`L²`. -/
theorem norm_vanishing (hFKM : FKMTheorem) (A : MultAction μ) {F G : X → ℂ} (hF : MemLp F ∞ μ)
    (hG : MemLp G ∞ μ) (hFC : A.ConditionC F) (hGC : A.ConditionC G) {q : Fin 3 → Quad} {c : ℕ}
    (hq : IsRow q c) (h : μ[F | A.pretFactor] =ᵐ[μ] 0 ∨ μ[G | A.pretFactor] =ᵐ[μ] 0) :
    Tendsto (fun N => eLpNorm (A.avg q c N F G) 2 μ) atTop (𝓝 0) :=
  A.tendsto_norm_avg hFKM hF hG hFC hGC hq
    (h.imp (A.isAperiodic_iff hFKM hF).mpr (A.isAperiodic_iff hFKM hG).mpr)

/-- **Norm convergence.**  For a finitely generated action, arbitrary bounded `F, G` and either
row, the averages `𝔼 (T_{P₁/P₃} F) (T_{P₂/P₃} G)` converge in `L²`. -/
theorem norm_convergence (hFKM : FKMTheorem) {A : MultAction μ} (hA : A.IsFinitelyGenerated)
    {F G : X → ℂ} (hF : MemLp F ∞ μ) (hG : MemLp G ∞ μ) {q : Fin 3 → Quad} {c : ℕ}
    (hq : IsRow q c) : ∃ L : X → ℂ, MemLp L 2 μ ∧
      Tendsto (fun N => eLpNorm (fun x => A.avg q c N F G x - L x) 2 μ) atTop (𝓝 0) :=
  hA.exists_lim_avg hFKM hF hG hq

/-- **Recurrence for finitely generated actions.**  If `μ(E) > 0`, the averages over
`1 ≤ n < m ≤ N` of `μ(T_{2mn}⁻¹ E ∩ T_{m²-n²}⁻¹ E ∩ T_{m²+n²}⁻¹ E)` converge to a positive
limit. -/
theorem recurrence_limit (hFKM : FKMTheorem) (hFM : FMTheorem.{u_1}) {A : MultAction μ}
    (hA : A.IsFinitelyGenerated) {E : Set X} (hE : MeasurableSet E) (hpos : 0 < μ E) :
    ∃ l : ℝ, 0 < l ∧ Tendsto (fun N : ℕ => ((tri 1 N).card : ℝ)⁻¹ * ∑ z ∈ tri 1 N,
      μ.real (A.T (2 * z.1 * z.2).toPNat' ⁻¹' E ∩ A.T (z.1 ^ 2 - z.2 ^ 2).toPNat' ⁻¹' E ∩
        A.T (z.1 ^ 2 + z.2 ^ 2).toPNat' ⁻¹' E)) atTop (𝓝 l) :=
  hA.exists_pos_lim_pythAvg hFKM hFM hE hpos

/-- **Recurrence under condition (C).**  If `μ(E) > 0` and the indicator of `E` satisfies
condition (C), the same averages have a positive upper limit. -/
theorem recurrence_limsup (hFKM : FKMTheorem) (hFM : FMTheorem.{u_1}) (A : MultAction μ)
    {E : Set X} (hE : MeasurableSet E) (hC : A.ConditionC (E.indicator fun _ => 1))
    (hpos : 0 < μ E) :
    0 < limsup (fun N : ℕ => ((tri 1 N).card : ℝ)⁻¹ * ∑ z ∈ tri 1 N,
      μ.real (A.T (2 * z.1 * z.2).toPNat' ⁻¹' E ∩ A.T (z.1 ^ 2 - z.2 ^ 2).toPNat' ⁻¹' E ∩
        A.T (z.1 ^ 2 + z.2 ^ 2).toPNat' ⁻¹' E)) atTop :=
  A.limsup_pythAvg_pos hFKM hFM hE hC hpos

end PythagoreanAverages

end

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

open scoped Classical in
/-- **Integer centers suffice in condition (C).**  The rational centers may be replaced by
positive integers, each of which is `1` or a prime of the interval `(Y, Y²]`. -/
theorem MultAction.conditionC_iff_integer_centers (A : MultAction μ) {f : X → ℂ}
    (hf : MemLp f 2 μ) : A.ConditionC f ↔
      ∀ τ : ℝ, 0 < τ → ∃ (K : ℕ) (X₀ : ℝ), ∀ Y : ℝ, X₀ ≤ Y → ∃ Q : Fin K → ℕ+,
        (∀ j, Q j = 1 ∨ ((Q j : ℕ).Prime ∧ Y < ((Q j : ℕ) : ℝ) ∧ ((Q j : ℕ) : ℝ) ≤ Y ^ 2)) ∧
        ∑ p ∈ (Nat.primesLE ⌊Y ^ 2⌋₊).filter fun p : ℕ => Y < p ∧ ∀ j, ENNReal.ofReal τ <
          eLpNorm (fun x => f (A.T p.toPNat' x) - f (A.T (Q j) x)) 2 μ, 1 / (p : ℝ) ≤ τ := by
  constructor
  · intro h τ hτ
    obtain ⟨K, X₀, hK⟩ := h (τ / 2) (by positivity)
    refine ⟨K, X₀, fun Y hY => ?_⟩
    obtain ⟨Q, hQ⟩ := hK Y hY
    let P : Fin K → ℕ → Prop := fun j p => p ∈ Nat.primesLE ⌊Y ^ 2⌋₊ ∧ Y < p ∧
      eLpNorm (fun x => f (A.T p.toPNat' x) - f (A.rat (Q j) x)) 2 μ ≤ ENNReal.ofReal (τ / 2)
    refine ⟨fun j => if hj : ∃ p, P j p then hj.choose.toPNat' else 1, fun j => ?_, ?_⟩
    · by_cases hj : ∃ p, P j p
      · right
        beta_reduce
        rw [dite_eq_left hj]
        obtain ⟨h1, h2, -⟩ := hj.choose_spec
        obtain ⟨h3, h4⟩ := Nat.mem_primesLE.mp h1
        rw [Nat.toPNat'_coe, ite_eq_left h4.pos]
        exact ⟨h4, h2, (Nat.le_floor_iff (by positivity)).mp h3⟩
      · left; exact dite_eq_right hj
    · refine (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => by positivity).trans
        (hQ.trans (by linarith))
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨h1, h2, fun j => ?_⟩
      by_contra hle
      have hj : ∃ p, P j p := ⟨p, h1, h2, not_lt.mp hle⟩
      have h4 := h3 j
      beta_reduce at h4
      rw [dite_eq_left hj] at h4
      have h5 := hj.choose_spec.2.2
      have h6 := not_lt.mp hle
      rw [T_eq_rat, ← A.norm_op_sub hf, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5 h6
      rw [T_eq_rat, T_eq_rat, ← A.norm_op_sub hf,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg hτ.le] at h4
      have h7 := norm_sub_le_norm_sub_add_norm_sub (A.rep.op (pr p) (hf.toLp f))
        (A.rep.op (Q j) (hf.toLp f)) (A.rep.op (pr hj.choose) (hf.toLp f))
      rw [norm_sub_rev (A.rep.op (Q j) (hf.toLp f))] at h7
      linarith
  · intro h τ hτ
    obtain ⟨K, X₀, hK⟩ := h τ hτ
    refine ⟨K, X₀, fun Y hY => ?_⟩
    obtain ⟨Q, -, hQ⟩ := hK Y hY
    exact ⟨fun j => pr (Q j), by simpa only [A.rat_pr] using hQ⟩

/-- **A Pythagorean triple with a positive intersection.**  In a finitely generated action every
set of positive measure returns along some Pythagorean triple. -/
theorem exists_pythagorean_triple [IsProbabilityMeasure μ] (hFKM : FKMTheorem)
    (hFM : FMTheorem.{u_1}) {A : MultAction μ} (hA : A.IsFinitelyGenerated) {E : Set X}
    (hE : MeasurableSet E) (hpos : 0 < μ E) :
    ∃ x y z : ℕ+, x ^ 2 + y ^ 2 = z ^ 2 ∧ 0 < μ (A.T x ⁻¹' E ∩ A.T y ⁻¹' E ∩ A.T z ⁻¹' E) := by
  obtain ⟨l, hl, hlim⟩ := recurrence_limit hFKM hFM hA hE hpos
  obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds hl)).exists
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ tri 1 N, 0 < μ.real (A.T (2 * w.1 * w.2).toPNat' ⁻¹' E ∩
      A.T (w.1 ^ 2 - w.2 ^ 2).toPNat' ⁻¹' E ∩ A.T (w.1 ^ 2 + w.2 ^ 2).toPNat' ⁻¹' E) := by
    by_contra! h
    exact absurd hN (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sum_nonpos h)))
  obtain ⟨⟨⟨h1, -⟩, h2, -⟩, h3⟩ := mem_tri.mp hw
  rw [one_mul] at h3
  have h4 : w.2 ^ 2 < w.1 ^ 2 := Nat.pow_lt_pow_left h3 two_ne_zero
  refine ⟨_, _, _, ?_, (ENNReal.toReal_pos_iff.mp hw0).1⟩
  refine PNat.eq ?_
  rw [PNat.add_coe, PNat.pow_coe, PNat.pow_coe, PNat.pow_coe, Nat.toPNat'_coe, Nat.toPNat'_coe,
    Nat.toPNat'_coe, ite_eq_left (by positivity), ite_eq_left (Nat.sub_pos_of_lt h4),
    ite_eq_left (by positivity)]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h4
  have h5 : w.1 ^ 2 - w.2 ^ 2 = d + 1 := by omega
  rw [h5]
  have h6 : (2 * w.1 * w.2) ^ 2 = 4 * w.1 ^ 2 * w.2 ^ 2 := by ring
  rw [h6, hd]; ring

end PythagoreanAverages
