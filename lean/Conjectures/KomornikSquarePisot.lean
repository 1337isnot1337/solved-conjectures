import Mathlib.Tactic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Gaps of `X_m(β) + λ X_m(β)` for a Pisot number `β`

`X_m(β)` is the set of finite sums `∑ dᵢ βⁱ` with digits `dᵢ ∈ {0, …, m}`.
For a Pisot number `β ≤ m + 1` and `λ > 0` the gaps of `X_m(β) + λ X_m(β)` tend to zero
if `λ ∉ ℚ(β)`, and distinct points are uniformly separated if `λ ∈ ℚ(β)`.

The corollary for the gaps of `X_m(q)`, `1 < q ≤ √(m + 1)`, is proved with the published theorem
of Feng (the case `q²` not Pisot, `q < √(m + 1)`) as an explicit hypothesis. The cases with
`q²` Pisot do not use that hypothesis.

Written proof: `results/komornik-upper-gaps/square-pisot.md`.
-/

namespace KomornikSquarePisot

open Filter Topology Set Polynomial MeasureTheory
open scoped Pointwise

/-! ## Statements -/

/-- A Pisot number: a real algebraic integer greater than one whose other conjugates all have
modulus less than one. -/
def IsPisot (β : ℝ) : Prop :=
  IsIntegral ℤ β ∧ 1 < β ∧
    ∀ z : ℂ, aeval z (minpoly ℚ β) = 0 → z ≠ (β : ℂ) → ‖z‖ < 1

/-- `X_m(q)`: all finite sums of powers of `q` with digits from `0` to `m`. -/
def digitSums (m : ℕ) (q : ℝ) : Set ℝ :=
  {x | ∃ n : ℕ, ∃ d : ℕ → ℕ, (∀ i, d i ≤ m) ∧ x = ∑ i ∈ Finset.range n, (d i : ℝ) * q ^ i}

/-- The set `X_m(β) + lam X_m(β)`. -/
def sumSpectrum (m : ℕ) (β lam : ℝ) : Set ℝ :=
  {y | ∃ a ∈ digitSums m β, ∃ b ∈ digitSums m β, y = a + lam * b}

/-- Every large real number is close to a point of `S`. -/
def GapsTendToZero (S : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℝ, ∀ y ≥ N, ∃ s ∈ S, |s - y| < ε

/-- Distinct points of `S` are at distance at least a fixed positive constant. -/
def UniformlySeparated (S : Set ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|

/-! ## Elementary facts on digit sums -/

lemma zero_mem_digitSums (m : ℕ) (q : ℝ) : (0 : ℝ) ∈ digitSums m q :=
  ⟨0, fun _ => 0, fun _ => Nat.zero_le _, by simp⟩

lemma digitSums_nonneg {m : ℕ} {q x : ℝ} (hq : 0 ≤ q) (hx : x ∈ digitSums m q) : 0 ≤ x := by
  obtain ⟨n, d, _, rfl⟩ := hx
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)

/-- The low digit sums `P_k`. -/
def lowSums (m : ℕ) (q : ℝ) (k : ℕ) : Set ℝ :=
  {x | ∃ d : ℕ → ℕ, (∀ i, d i ≤ m) ∧ x = ∑ i ∈ Finset.range k, (d i : ℝ) * q ^ i}

lemma lowSums_subset (m : ℕ) (q : ℝ) (k : ℕ) : lowSums m q k ⊆ digitSums m q :=
  fun _ ⟨d, hd, h⟩ => ⟨k, d, hd, h⟩

lemma lowSums_finite (m : ℕ) (q : ℝ) (k : ℕ) : (lowSums m q k).Finite := by
  refine Set.Finite.subset (Set.finite_range
    (fun e : Fin k → Fin (m + 1) => ∑ i : Fin k, ((e i : ℕ) : ℝ) * q ^ (i : ℕ))) ?_
  rintro x ⟨d, hd, rfl⟩
  refine ⟨fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩, ?_⟩
  exact Fin.sum_univ_eq_sum_range (fun i => (d i : ℝ) * q ^ i) k

/-- There are only finitely many digit sums below any bound. -/
lemma finite_digitSums_le {m : ℕ} {q : ℝ} (hq : 1 < q) (T : ℝ) :
    (digitSums m q ∩ Iic T).Finite := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt T hq
  refine (lowSums_finite m q k).subset ?_
  rintro x ⟨⟨n, d, hd, rfl⟩, hx⟩
  let e : ℕ → ℕ := fun i => if i < n then d i else 0
  have he : ∀ i, e i ≤ m := fun i => by
    dsimp only [e]; split <;> [exact hd _; exact Nat.zero_le _]
  have hzero : ∀ i, k ≤ i → e i = 0 := by
    intro i hi
    by_contra h
    have hin : i < n := by
      by_contra hh
      exact h (by simp [e, hh])
    have h1 : 1 ≤ (d i : ℝ) := by
      have : e i = d i := by simp [e, hin]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (this ▸ h)
    have h2 : q ^ i ≤ ∑ t ∈ Finset.range n, (d t : ℝ) * q ^ t := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun t => (d t : ℝ) * q ^ t)
        (fun t _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
        (Finset.mem_range.2 hin))
      exact le_mul_of_one_le_left (pow_nonneg (by linarith) _) h1
    have h3 : q ^ k ≤ q ^ i := pow_le_pow_right₀ hq.le hi
    exact absurd (h3.trans (h2.trans hx)) (not_le.2 hk)
  refine ⟨e, he, ?_⟩
  have h1 : ∑ i ∈ Finset.range n, (d i : ℝ) * q ^ i
      = ∑ i ∈ Finset.range (n + k), (e i : ℝ) * q ^ i := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_right n k))]
    · exact Finset.sum_congr rfl fun i hi => by simp [e, Finset.mem_range.1 hi]
    · intro i _ hi
      simp [e, Finset.mem_range.not.1 hi]
  rw [h1]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_left k n)) ?_).symm
  intro i _ hi
  rw [hzero i (not_lt.1 (Finset.mem_range.not.1 hi))]
  simp

lemma isClosed_digitSums {m : ℕ} {q : ℝ} (hq : 1 < q) : IsClosed (digitSums m q) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have h1 : x ∈ closure (digitSums m q ∩ Iic (x + 1)) := by
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := mem_closure_iff_nhds.1 hx _
      (inter_mem hV (Iic_mem_nhds (lt_add_one x)))
    exact ⟨y, hy1, hy3, hy2⟩
  rw [(finite_digitSums_le hq _).isClosed.closure_eq] at h1
  exact h1.1

/-- The high/low decomposition `X = P_k + q^k X`, the inclusion `⊇`. -/
lemma low_add_high {m : ℕ} {q p a : ℝ} {k : ℕ} (hp : p ∈ lowSums m q k)
    (ha : a ∈ digitSums m q) : p + q ^ k * a ∈ digitSums m q := by
  obtain ⟨d, hd, rfl⟩ := hp
  obtain ⟨n, e, he, rfl⟩ := ha
  refine ⟨k + n, fun i => if i < k then d i else e (i - k), fun i => ?_, ?_⟩
  · dsimp only; split <;> [exact hd _; exact he _]
  · rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.1 hi]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [pow_add]; ring

/-- The high/low decomposition `X = P_k + q^k X`, the inclusion `⊆`. -/
lemma exists_low_high {m : ℕ} {q x : ℝ} (k : ℕ) (hx : x ∈ digitSums m q) :
    ∃ p ∈ lowSums m q k, ∃ a ∈ digitSums m q, x = p + q ^ k * a := by
  obtain ⟨n, d, hd, rfl⟩ := hx
  let e : ℕ → ℕ := fun i => if i < n then d i else 0
  have he : ∀ i, e i ≤ m := fun i => by
    dsimp only [e]; split <;> [exact hd _; exact Nat.zero_le _]
  refine ⟨_, ⟨e, he, rfl⟩, _, ⟨n, fun i => e (k + i), fun i => he _, rfl⟩, ?_⟩
  have h1 : ∑ i ∈ Finset.range n, (d i : ℝ) * q ^ i
      = ∑ i ∈ Finset.range (k + n), (e i : ℝ) * q ^ i := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_left n k))]
    · exact Finset.sum_congr rfl fun i hi => by simp [e, Finset.mem_range.1 hi]
    · intro i _ hi
      simp [e, Finset.mem_range.not.1 hi]
  rw [h1, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add]; ring

/-- The sets `P_k` have gaps at most one when `1 < q ≤ m + 1`. -/
lemma lowSums_gap {m : ℕ} {q : ℝ} (hq : 1 < q) (hqm : q ≤ m + 1) (k : ℕ) :
    ∀ y : ℝ, 0 ≤ y → y ≤ m / (q - 1) * (q ^ k - 1) →
      ∃ p ∈ lowSums m q k, p ≤ y ∧ y ≤ p + 1 := by
  set R : ℝ := m / (q - 1) with hR
  have hq1 : 0 < q - 1 := by linarith
  have hR1 : 1 ≤ R := by rw [hR, le_div_iff₀ hq1]; linarith
  have hRm : R * (q - 1) = m := by rw [hR]; field_simp
  induction k with
  | zero =>
    intro y hy hy'
    refine ⟨0, ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩, hy, ?_⟩
    simp at hy'; linarith
  | succ k ih =>
    intro y hy hy'
    have hqk : (1 : ℝ) ≤ q ^ k := one_le_pow₀ hq.le
    have hqk0 : (0 : ℝ) < q ^ k := by linarith
    set j : ℕ := min m ⌊y / q ^ k⌋₊ with hj
    set y' : ℝ := y - j * q ^ k with hy'def
    have hjle : (j : ℝ) ≤ y / q ^ k :=
      le_trans (Nat.cast_le.2 (min_le_right _ _)) (Nat.floor_le (div_nonneg hy hqk0.le))
    have hy0 : 0 ≤ y' := by
      rw [le_div_iff₀ hqk0] at hjle
      linarith
    have hstep : ∃ p ∈ lowSums m q k, p ≤ y' ∧ y' ≤ p + 1 := by
      by_cases hc : y' ≤ R * (q ^ k - 1)
      · exact ih y' hy0 hc
      · rw [not_le] at hc
        -- `y'` lies between the top of this copy and the start of the next one
        have hlt : y' < q ^ k := by
          rcases lt_or_ge ⌊y / q ^ k⌋₊ m with h | h
          · have hj' : j = ⌊y / q ^ k⌋₊ := min_eq_right h.le
            have := Nat.lt_floor_add_one (y / q ^ k)
            rw [← hj', div_lt_iff₀ hqk0] at this
            linarith
          · have hj' : j = m := min_eq_left h
            exfalso
            have h2 : R * (q ^ (k + 1) - 1) = R * (q ^ k - 1) + m * q ^ k := by
              rw [← hRm, pow_succ]; ring
            rw [h2] at hy'
            have : y' ≤ R * (q ^ k - 1) := by rw [hy'def, hj']; linarith
            linarith
        have htop : q ^ k - 1 ≤ R * (q ^ k - 1) := by
          have := mul_le_mul_of_nonneg_right hR1 (show 0 ≤ q ^ k - 1 by linarith)
          linarith
        have htopmem : R * (q ^ k - 1) = ∑ i ∈ Finset.range k, (m : ℝ) * q ^ i := by
          rw [← Finset.mul_sum, geom_sum_eq hq.ne', ← hRm]
          field_simp
        exact ⟨_, ⟨fun _ => m, fun _ => le_rfl, htopmem⟩, hc.le, by linarith⟩
    obtain ⟨p, ⟨d, hd, rfl⟩, h1, h2⟩ := hstep
    refine ⟨∑ i ∈ Finset.range (k + 1), ((Function.update d k j) i : ℝ) * q ^ i,
      ⟨Function.update d k j, fun i => ?_, rfl⟩, ?_⟩
    · rcases eq_or_ne i k with h | h
      · subst h; simp [hj]
      · rw [Function.update_of_ne h]; exact hd _
    · have : ∑ i ∈ Finset.range (k + 1), ((Function.update d k j) i : ℝ) * q ^ i
          = ∑ i ∈ Finset.range k, (d i : ℝ) * q ^ i + j * q ^ k := by
        rw [Finset.sum_range_succ, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
      rw [this]
      constructor <;> linarith

/-! ## Conjugate coordinates

`ℤ[β]` is described by coefficient vectors in `ℤ^d`, `d` the degree of `β`, on the basis
`1, β, …, β^(d-1)`. The vector `weight β ∈ ℝ^d` has value `1` at `β` and value `0` at every
other conjugate: it plays the role of the distinguished basis vector of the conjugate
coordinates. -/

/-- The degree of `β`. -/
noncomputable def deg (β : ℝ) : ℕ := (minpoly ℚ β).natDegree

/-- The complex conjugates of `β`. -/
noncomputable def conjs (β : ℝ) : Finset ℂ :=
  ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.toFinset

/-- The value at `z` of the coefficient vector `v`. -/
noncomputable def ev {d : ℕ} (z : ℂ) (v : Fin d → ℝ) : ℂ := ∑ i, (v i : ℂ) * z ^ (i : ℕ)

/-- `minpoly / (X - β)`. -/
noncomputable def cofactor (β : ℝ) : ℝ[X] :=
  ((minpoly ℚ β).map (algebraMap ℚ ℝ)) /ₘ (X - C β)

/-- The coefficient vector of the Lagrange basis polynomial at `β`. -/
noncomputable def weight (β : ℝ) : Fin (deg β) → ℝ :=
  fun i => (cofactor β).coeff i / (cofactor β).eval β

section Algebra

variable {β : ℝ} (hβ : IsPisot β)
include hβ

lemma isIntegralQ : IsIntegral ℚ β := hβ.1.tower_top

lemma monicQ : (minpoly ℚ β).Monic := minpoly.monic (isIntegralQ hβ)

lemma deg_pos : 0 < deg β := minpoly.natDegree_pos (isIntegralQ hβ)

lemma mem_conjs {z : ℂ} : z ∈ conjs β ↔ aeval z (minpoly ℚ β) = 0 := by
  have h0 : (minpoly ℚ β).map (algebraMap ℚ ℂ) ≠ 0 := ((monicQ hβ).map _).ne_zero
  rw [conjs, Multiset.mem_toFinset, mem_roots h0, IsRoot.def, eval_map, aeval_def]

lemma card_conjs : (conjs β).card = deg β := by
  have hsep : ((minpoly ℚ β).map (algebraMap ℚ ℂ)).Separable :=
    (minpoly.irreducible (isIntegralQ hβ)).separable.map
  rw [conjs, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  rfl

lemma self_mem_conjs : (β : ℂ) ∈ conjs β := by
  rw [mem_conjs hβ]
  have := aeval_algebraMap_apply ℂ β (minpoly ℚ β)
  rw [minpoly.aeval, map_zero] at this
  exact this

lemma norm_lt_one {z : ℂ} (hz : z ∈ conjs β) (hne : z ≠ (β : ℂ)) : ‖z‖ < 1 :=
  hβ.2.2 z ((mem_conjs hβ).1 hz) hne

lemma exists_vandermonde : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : Fin (deg β) → ℝ, ∀ B : ℝ, 0 ≤ B →
    (∀ z ∈ conjs β, ‖ev z v‖ ≤ B) → ∀ i, |v i| ≤ K * B := by
  let L : (Fin (deg β) → ℝ) →ₗ[ℝ] (conjs β → ℂ) :=
    { toFun := fun v z => ev (z : ℂ) v
      map_add' := fun u v => by
        funext z
        simp [ev, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext z
        simp [ev, Finset.mul_sum, mul_assoc] }
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    let p : ℂ[X] := ∑ i : Fin (deg β), C (v i : ℂ) * X ^ (i : ℕ)
    have hp : p = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (conjs β) ?_ fun z hz => ?_
      · rw [card_conjs hβ]
        exact degree_sum_fin_lt fun i => (v i : ℂ)
      · have := congrFun hv ⟨z, hz⟩
        simpa [p, L, ev, eval_finsetSum] using this
    funext i
    have := congrArg (fun q : ℂ[X] => q.coeff i) hp
    simpa [p, finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this
  obtain ⟨K, _, hK⟩ := L.exists_antilipschitzWith hL
  refine ⟨K, K.2, fun v B hB h i => ?_⟩
  have h1 : ‖v‖ ≤ K * ‖L v‖ := by
    have := hK.le_mul_dist v 0
    simpa using this
  have h2 : ‖L v‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).2 fun z => h z z.2
  calc |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
    _ ≤ K * B := h1.trans (mul_le_mul_of_nonneg_left h2 K.2)

omit hβ in
lemma map_eq_mul_cofactor :
    (X - C β) * cofactor β = (minpoly ℚ β).map (algebraMap ℚ ℝ) := by
  rw [cofactor, mul_divByMonic_eq_iff_isRoot, IsRoot.def, eval_map, ← aeval_def, minpoly.aeval]

lemma cofactor_eval_ne : (cofactor β).eval β ≠ 0 := by
  have hsep : ((minpoly ℚ β).map (algebraMap ℚ ℝ)).Separable :=
    (minpoly.irreducible (isIntegralQ hβ)).separable.map
  have h := hsep.eval₂_derivative_ne_zero (RingHom.id ℝ) (x := β) (by
    rw [eval₂_id, eval_map, ← aeval_def, minpoly.aeval])
  rw [← map_eq_mul_cofactor] at h
  simpa [derivative_mul] using h

lemma natDegree_cofactor_lt : (cofactor β).natDegree < deg β := by
  have := deg_pos hβ
  have h : (cofactor β).natDegree = deg β - 1 := by
    rw [cofactor, natDegree_divByMonic _ (monic_X_sub_C β), natDegree_map, natDegree_X_sub_C]
    rfl
  omega

lemma sum_weight : ∑ i, weight β i * β ^ (i : ℕ) = 1 := by
  have h : (cofactor β).eval β = ∑ i : Fin (deg β), (cofactor β).coeff i * β ^ (i : ℕ) := by
    rw [eval_eq_sum_range' (natDegree_cofactor_lt hβ), Fin.sum_univ_eq_sum_range
      (fun i => (cofactor β).coeff i * β ^ i)]
  simp only [weight, div_mul_eq_mul_div]
  rw [← Finset.sum_div, ← h, div_self (cofactor_eval_ne hβ)]

lemma ev_self_weight : ev (β : ℂ) (weight β) = 1 := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_weight hβ)
  simpa [ev] using h

lemma ev_weight {z : ℂ} (hz : z ∈ conjs β) (hne : z ≠ (β : ℂ)) : ev z (weight β) = 0 := by
  have h0 : (z - β) * ((cofactor β).map (algebraMap ℝ ℂ)).eval z = 0 := by
    have h := congrArg (fun p : ℝ[X] => (p.map (algebraMap ℝ ℂ)).eval z)
      (map_eq_mul_cofactor (β := β))
    have h2 : (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, eval_mul, eval_sub,
      eval_X, eval_C, Polynomial.map_map, h2] at h
    rw [eval_map (algebraMap ℚ ℂ), ← aeval_def, (mem_conjs hβ).1 hz] at h
    exact h
  have h1 := (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)
  rw [eval_map, eval₂_eq_sum_range' _ (natDegree_cofactor_lt hβ),
    ← Fin.sum_univ_eq_sum_range (fun i => algebraMap ℝ ℂ ((cofactor β).coeff i) * z ^ i)] at h1
  have h3 : ev z (weight β) = (∑ i : Fin (deg β),
      algebraMap ℝ ℂ ((cofactor β).coeff i) * z ^ (i : ℕ)) / (((cofactor β).eval β : ℝ) : ℂ) := by
    rw [ev, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [weight, Complex.coe_algebraMap, Complex.ofReal_div]
    ring
  rw [h3, h1, zero_div]

/-- The entries of `weight β` are linearly independent over `ℚ`. -/
lemma weight_independent (n : Fin (deg β) → ℤ) (h : ∑ i, (n i : ℝ) * weight β i = 0) :
    n = 0 := by
  set f := minpoly ℚ β with hf
  have hg : ∑ i : Fin (deg β), (n i : ℝ) * (cofactor β).coeff i = 0 := by
    have : ∑ i, (n i : ℝ) * weight β i
        = (∑ i : Fin (deg β), (n i : ℝ) * (cofactor β).coeff i) / (cofactor β).eval β := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [weight, mul_div_assoc]
    rw [this, div_eq_zero_iff] at h
    exact h.resolve_right (cofactor_eval_ne hβ)
  let H : ℚ[X] := ∑ i : Fin (deg β),
    C (n i : ℚ) * ∑ k ∈ Finset.Icc ((i : ℕ) + 1) (deg β), C (f.coeff k) * X ^ (k - ((i : ℕ) + 1))
  have hH : aeval β H = 0 := by
    rw [← hg]
    simp only [H, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cofactor, coeff_divByMonic_X_sub_C, natDegree_map]
    simp only [coeff_map, map_intCast]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdeg : H.degree < f.degree := by
    rw [degree_eq_natDegree (monicQ hβ).ne_zero]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => ?_)
    refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := deg β - 1) ?_) ?_
    · refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
      refine (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := (Finset.mem_Icc.1 hk).2
      omega
    · have := deg_pos hβ
      exact_mod_cast (show deg β - 1 < f.natDegree by unfold deg at this ⊢; rw [hf]; omega)
  have hH0 : H = 0 := by
    by_contra hne
    exact absurd (minpoly.degree_le_of_ne_zero ℚ β hne hH) (not_le.2 hdeg)
  by_contra hn
  obtain ⟨i1, hi1⟩ := Function.ne_iff.1 hn
  classical
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun i => n i ≠ 0) (fun i => (i : ℕ)) ⟨i1, by simpa using hi1⟩
  have hi0' : n i0 ≠ 0 := (Finset.mem_filter.1 hi0).2
  have hc := congrArg (fun q : ℚ[X] => q.coeff (deg β - 1 - (i0 : ℕ))) hH0
  simp only [H, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i0] at hc
  · have h0 := i0.isLt
    rw [Finset.sum_eq_single (deg β)] at hc
    · have hlead : f.coeff (deg β) = 1 := (monicQ hβ).coeff_natDegree
      rw [ite_eq_left (by omega), hlead] at hc
      exact hi0' (by simpa using hc)
    · intro k hk hne
      have := Finset.mem_Icc.1 hk
      rw [ite_eq_right (by omega), mul_zero]
    · intro habs
      exact absurd (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) habs
  · intro i _ hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : (i : ℕ) ≠ i0) with hlt | hgt
    · have : n i = 0 := by
        by_contra hni
        exact absurd (hmin i (by simpa using hni)) (not_le.2 hlt)
      simp [this]
    · rw [Finset.sum_eq_zero, mul_zero]
      intro k hk
      have := Finset.mem_Icc.1 hk
      have := i.isLt
      rw [ite_eq_right (by omega), mul_zero]
  · simp

omit hβ in
lemma weight_mem (i : Fin (deg β)) : weight β i ∈ IntermediateField.adjoin ℚ {β} := by
  have hβK : β ∈ IntermediateField.adjoin ℚ {β} :=
    IntermediateField.mem_adjoin_simple_self ℚ β
  have hco : ∀ k, (cofactor β).coeff k ∈ IntermediateField.adjoin ℚ {β} := fun k => by
    rw [cofactor, coeff_divByMonic_X_sub_C]
    refine sum_mem fun j _ => mul_mem (pow_mem hβK _) ?_
    rw [coeff_map]
    exact IntermediateField.algebraMap_mem _ _
  refine div_mem (hco _) ?_
  rw [eval_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hco _) (pow_mem hβK _)

/-- Every integer polynomial has integer coordinates on the basis `1, …, β^(d-1)`, valid at
all conjugates. -/
lemma exists_coords (A : ℤ[X]) :
    ∃ c : Fin (deg β) → ℤ, ∀ z ∈ conjs β, ev z (fun i => (c i : ℝ)) = aeval z A := by
  set F := minpoly ℤ β with hF
  have hFm : F.Monic := minpoly.monic hβ.1
  have hmap : minpoly ℚ β = F.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.1
  have hdeg : F.natDegree = deg β := by
    rw [deg, hmap, hFm.natDegree_map]
  refine ⟨fun i => (A %ₘ F).coeff i, fun z hz => ?_⟩
  have hFz : aeval z F = 0 := by
    have := (mem_conjs hβ).1 hz
    rwa [hmap, aeval_map_algebraMap] at this
  have h1 : aeval z (A %ₘ F) = aeval z A := by
    conv_rhs => rw [← modByMonic_add_div A F]
    rw [map_add, map_mul, hFz, zero_mul, add_zero]
  have hlt : (A %ₘ F).natDegree < deg β := by
    rw [← hdeg]
    refine natDegree_modByMonic_lt A hFm fun h => ?_
    have := deg_pos hβ
    rw [← hdeg, h, natDegree_one] at this
    exact lt_irrefl 0 this
  rw [← h1, aeval_eq_sum_range' hlt,
    ← Fin.sum_univ_eq_sum_range (fun i => (A %ₘ F).coeff i • z ^ i)]
  simp [ev]

omit hβ in
/-- The real value of integer coordinates, from the equality at the distinguished place. -/
lemma sum_of_ev {c : Fin (deg β) → ℤ} {A : ℤ[X]}
    (h : ev (β : ℂ) (fun i => (c i : ℝ)) = aeval (β : ℂ) A) :
    ∑ i, (c i : ℝ) * β ^ (i : ℕ) = aeval β A := by
  have h2 : aeval (β : ℂ) A = ((aeval β A : ℝ) : ℂ) := aeval_algebraMap_apply ℂ β A
  rw [h2, ev] at h
  exact_mod_cast h

end Algebra

/-- The integer polynomial with the digits `d`. -/
noncomputable def digitPoly (n : ℕ) (d : ℕ → ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range n, C (d i : ℤ) * X ^ i

lemma aeval_digitPoly {S : Type*} [CommRing S] (n : ℕ) (d : ℕ → ℕ) (z : S) :
    aeval z (digitPoly n d) = ∑ i ∈ Finset.range n, (d i : S) * z ^ i := by
  simp [digitPoly, map_sum]

lemma norm_digitPoly_le {m n : ℕ} {d : ℕ → ℕ} (hd : ∀ i, d i ≤ m) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖aeval z (digitPoly n d)‖ ≤ m / (1 - ‖z‖) := by
  rw [aeval_digitPoly]
  have hs : Summable fun i => ‖z‖ ^ i := summable_geometric_of_lt_one (norm_nonneg _) hz
  calc ‖∑ i ∈ Finset.range n, (d i : ℂ) * z ^ i‖
      ≤ ∑ i ∈ Finset.range n, (m : ℝ) * ‖z‖ ^ i := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hd i)) (by positivity)
    _ ≤ m * (1 - ‖z‖)⁻¹ := by
        rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one (norm_nonneg _) hz]
        exact mul_le_mul_of_nonneg_left
          (hs.sum_le_tsum _ fun i _ => by positivity) (Nat.cast_nonneg _)
    _ = m / (1 - ‖z‖) := by rw [div_eq_mul_inv]

/-- A bound for the digit sums at all conjugates other than `β`. -/
noncomputable def conjBound (m : ℕ) (β : ℝ) : ℝ :=
  ∑ z ∈ (conjs β).erase (β : ℂ), (m : ℝ) / (1 - ‖z‖)

section Bounds

variable {β : ℝ} (hβ : IsPisot β) (m : ℕ)
include hβ

lemma conjBound_term {z : ℂ} (hz : z ∈ (conjs β).erase (β : ℂ)) : 0 ≤ (m : ℝ) / (1 - ‖z‖) := by
  have h := Finset.mem_erase.1 hz
  have := norm_lt_one hβ h.2 h.1
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

lemma conjBound_nonneg : 0 ≤ conjBound m β :=
  Finset.sum_nonneg fun _ hz => conjBound_term hβ m hz

lemma norm_digitPoly_conj {n : ℕ} {d : ℕ → ℕ} (hd : ∀ i, d i ≤ m) {z : ℂ}
    (hz : z ∈ conjs β) (hne : z ≠ (β : ℂ)) :
    ‖aeval z (digitPoly n d)‖ ≤ conjBound m β := by
  refine (norm_digitPoly_le hd (norm_lt_one hβ hz hne)).trans ?_
  exact Finset.single_le_sum (f := fun z => (m : ℝ) / (1 - ‖z‖))
    (fun _ h => conjBound_term hβ m h) (Finset.mem_erase.2 ⟨hne, hz⟩)

/-- Coordinates of a digit sum `a` differ boundedly from `t • weight β`, in terms of `|a - t|`. -/
lemma exists_high_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ a ∈ digitSums m β, ∃ c : Fin (deg β) → ℤ,
    a = ∑ i, (c i : ℝ) * β ^ (i : ℕ) ∧
      ∀ t : ℝ, ∀ i, |(c i : ℝ) - t * weight β i| ≤ K * (|a - t| + conjBound m β) := by
  obtain ⟨K, hK0, hK⟩ := exists_vandermonde hβ
  refine ⟨K, hK0, fun a ha => ?_⟩
  obtain ⟨n, d, hd, rfl⟩ := ha
  obtain ⟨c, hc⟩ := exists_coords hβ (digitPoly n d)
  have hself := sum_of_ev (hc _ (self_mem_conjs hβ))
  rw [aeval_digitPoly] at hself
  refine ⟨c, hself.symm, fun t i => ?_⟩
  have hQ := conjBound_nonneg hβ m
  refine hK (fun i => (c i : ℝ) - t * weight β i) _ (add_nonneg (abs_nonneg _) hQ)
    (fun z hz => ?_) i
  have hlin : ev z (fun i => (c i : ℝ) - t * weight β i)
      = ev z (fun i => (c i : ℝ)) - t * ev z (weight β) := by
    simp only [ev, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [hlin, hc z hz]
  by_cases hne : z = (β : ℂ)
  · subst hne
    rw [ev_self_weight hβ, mul_one, aeval_digitPoly]
    have : (∑ i ∈ Finset.range n, (d i : ℂ) * (β : ℂ) ^ i) - t
        = (((∑ i ∈ Finset.range n, (d i : ℝ) * β ^ i) - t : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    linarith
  · rw [ev_weight hβ hz hne, mul_zero, sub_zero]
    exact (norm_digitPoly_conj hβ m hd hz hne).trans (le_add_of_nonneg_left (abs_nonneg _))

end Bounds

/-! ## The character form of Kronecker's theorem -/

section Kronecker

variable {ι : Type*} [Fintype ι]

/-- The one-parameter subgroup `t ↦ t α` of the torus. -/
noncomputable def line (α : ι → ℝ) : ℝ →+ UnitAddTorus ι where
  toFun t i := ((t * α i : ℝ) : UnitAddCircle)
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp [add_mul]

omit [Fintype ι] in
lemma continuous_line (α : ι → ℝ) : Continuous (line α) :=
  continuous_pi fun _ => (AddCircle.continuous_mk' 1).comp (continuous_mul_const _)

lemma mFourier_add_point (n : ι → ℤ) (x y : UnitAddTorus ι) :
    UnitAddTorus.mFourier n (x + y)
      = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [fourier_apply, smul_add, AddCircle.toCircle_add]

lemma mFourier_line (n : ι → ℤ) (α : ι → ℝ) (t : ℝ) :
    UnitAddTorus.mFourier n (line α t)
      = Complex.exp (2 * Real.pi * Complex.I * ((t * ∑ i, (n i : ℝ) * α i : ℝ) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, line, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The closure of the line, as a subgroup. -/
noncomputable def lineClosure (α : ι → ℝ) : AddSubgroup (UnitAddTorus ι) :=
  (line α).range.topologicalClosure

omit [Fintype ι] in
lemma coe_lineClosure (α : ι → ℝ) :
    (lineClosure α : Set (UnitAddTorus ι)) = closure (range (line α)) := by
  rw [lineClosure, AddSubgroup.topologicalClosure_coe, AddMonoidHom.coe_range]

instance (α : ι → ℝ) : CompactSpace (lineClosure α) :=
  isCompact_iff_compactSpace.1
    (AddSubgroup.isClosed_topologicalClosure (line α).range).isCompact

noncomputable instance (α : ι → ℝ) : MeasurableSpace (lineClosure α) := borel _

instance (α : ι → ℝ) : BorelSpace (lineClosure α) := ⟨rfl⟩

/-- The Haar probability measure on the closure of the line. -/
noncomputable def lineHaar (α : ι → ℝ) : Measure (lineClosure α) :=
  Measure.addHaarMeasure ⊤

instance (α : ι → ℝ) : IsProbabilityMeasure (lineHaar α) :=
  ⟨by
    have h := Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts
      (lineClosure α)))
    simpa [lineHaar] using h⟩

instance (α : ι → ℝ) : (lineHaar α).IsAddHaarMeasure := by
  unfold lineHaar; infer_instance

lemma integral_character (α : ι → ℝ) (n : ι → ℤ) :
    ∫ h : lineClosure α, UnitAddTorus.mFourier n (h : UnitAddTorus ι) ∂(lineHaar α)
      = if ∑ i, (n i : ℝ) * α i = 0 then 1 else 0 := by
  split_ifs with hn
  · have h1 : ∀ x ∈ closure (range (line α)), UnitAddTorus.mFourier n x = 1 := by
      intro x hx
      refine closure_minimal (t := {x | UnitAddTorus.mFourier n x = 1}) ?_
        (isClosed_eq (map_continuous _) continuous_const) hx
      rintro _ ⟨t, rfl⟩
      simp [mFourier_line, hn]
    have h2 : ∀ h : lineClosure α, UnitAddTorus.mFourier n (h : UnitAddTorus ι) = 1 :=
      fun h => h1 _ (by rw [← coe_lineClosure]; exact h.2)
    simp [h2]
  · set f := ∑ i, (n i : ℝ) * α i with hf
    have hmem : line α (1 / (2 * f)) ∈ lineClosure α :=
      (line α).range.le_topologicalClosure ⟨_, rfl⟩
    have hval : UnitAddTorus.mFourier n (line α (1 / (2 * f))) = -1 := by
      rw [mFourier_line, ← hf, ← Complex.exp_pi_mul_I]
      congr 1
      have : (f : ℂ) ≠ 0 := by exact_mod_cast hn
      push_cast
      field_simp
    have h := integral_add_left_eq_self (μ := lineHaar α)
      (fun h : lineClosure α => UnitAddTorus.mFourier n (h : UnitAddTorus ι))
      ⟨_, hmem⟩
    simp only [AddSubgroup.coe_add, mFourier_add_point, hval, neg_one_mul, integral_neg] at h
    have := CharZero.neg_eq_self_iff.1 h
    exact this

/-- Two probability measures on a torus with the same Fourier coefficients agree on continuous
functions. -/
lemma integral_eq_of_character (ν₁ ν₂ : Measure (UnitAddTorus ι)) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂]
    (h : ∀ n, ∫ x, UnitAddTorus.mFourier n x ∂ν₁ = ∫ x, UnitAddTorus.mFourier n x ∂ν₂)
    (f : C(UnitAddTorus ι, ℂ)) : ∫ x, f x ∂ν₁ = ∫ x, f x ∂ν₂ := by
  have hint : ∀ (ν : Measure (UnitAddTorus ι)) [IsFiniteMeasure ν]
      (g : C(UnitAddTorus ι, ℂ)), Integrable g ν := fun ν _ g =>
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont : ∀ (ν : Measure (UnitAddTorus ι)) [IsFiniteMeasure ν],
      Continuous fun g : C(UnitAddTorus ι, ℂ) => ∫ x, g x ∂ν := by
    intro ν _
    have : (fun g : C(UnitAddTorus ι, ℂ) => ∫ x, g x ∂ν)
        = fun g => ∫ x, (ContinuousMap.toLp (E := ℂ) 1 ν ℂ g) x ∂ν := by
      funext g
      exact integral_congr_ae (ContinuousMap.coeFn_toLp ν g).symm
    rw [this]
    exact continuous_integral.comp (ContinuousMap.toLp (E := ℂ) 1 ν ℂ).continuous
  have hsub : (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := ι)))
      : Set C(UnitAddTorus ι, ℂ)) ⊆ {g | ∫ x, g x ∂ν₁ = ∫ x, g x ∂ν₂} := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, rfl⟩ := hg
      exact h n
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [mem_ofPred_eq, ContinuousMap.add_apply] at ha hb ⊢
      rw [integral_add (hint ν₁ a) (hint ν₁ b), integral_add (hint ν₂ a) (hint ν₂ b), ha, hb]
    | smul c a _ ha =>
      simp only [mem_ofPred_eq, ContinuousMap.smul_apply] at ha ⊢
      rw [integral_smul, integral_smul, ha]
  have hcl := closure_minimal hsub (isClosed_eq (hcont ν₁) (hcont ν₂))
  have htop : f ∈ (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := ι)))
      ).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; exact Submodule.mem_top
  exact hcl htop

/-- If no nontrivial resonance links the frequencies `α` and `μ α`, the closure of the joint
line is the product of the closures. -/
lemma joint_line (α : ι → ℝ) (μ : ℝ)
    (hres : ∀ n m : ι → ℤ, ∑ i, (n i : ℝ) * α i + μ * ∑ i, (m i : ℝ) * α i = 0 →
      ∑ i, (n i : ℝ) * α i = 0 ∧ ∑ i, (m i : ℝ) * α i = 0)
    (s₁ s₂ : ℝ) :
    Sum.elim (line α s₁) (line α s₂)
      ∈ closure (range (line (Sum.elim α fun i => μ * α i))) := by
  set β' : ι ⊕ ι → ℝ := Sum.elim α fun i => μ * α i with hβ'
  let glue : lineClosure α × lineClosure α → UnitAddTorus (ι ⊕ ι) :=
    fun p => Sum.elim (p.1 : UnitAddTorus ι) (p.2 : UnitAddTorus ι)
  have hglue : Continuous glue := by
    refine continuous_pi fun i => ?_
    rcases i with i | i
    · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  set ν₁ := Measure.map (fun h : lineClosure β' => (h : UnitAddTorus (ι ⊕ ι))) (lineHaar β')
    with hν₁
  set ν₂ := Measure.map glue ((lineHaar α).prod (lineHaar α)) with hν₂
  have hval : Measurable (fun h : lineClosure β' => (h : UnitAddTorus (ι ⊕ ι))) :=
    continuous_subtype_val.measurable
  have hgm : Measurable glue := hglue.measurable
  have i1 : IsFiniteMeasure ν₁ := by rw [hν₁]; infer_instance
  have i2 : IsFiniteMeasure ν₂ := by rw [hν₂]; infer_instance
  have hchar : ∀ n, ∫ x, UnitAddTorus.mFourier n x ∂ν₁ = ∫ x, UnitAddTorus.mFourier n x ∂ν₂ := by
    intro n
    have hm := (map_continuous (UnitAddTorus.mFourier n)).aestronglyMeasurable (μ := ν₁)
    have hm2 := (map_continuous (UnitAddTorus.mFourier n)).aestronglyMeasurable (μ := ν₂)
    rw [hν₁, integral_map hval.aemeasurable (hν₁ ▸ hm), hν₂,
      integral_map hgm.aemeasurable (hν₂ ▸ hm2), integral_character]
    have hsplit : ∀ p : lineClosure α × lineClosure α, UnitAddTorus.mFourier n (glue p)
        = UnitAddTorus.mFourier (n ∘ Sum.inl) (p.1 : UnitAddTorus ι)
          * UnitAddTorus.mFourier (n ∘ Sum.inr) (p.2 : UnitAddTorus ι) := by
      intro p
      simp [UnitAddTorus.mFourier, glue, Fintype.prod_sum_type]
    simp only [hsplit]
    rw [integral_prod_mul
      (fun a : lineClosure α => UnitAddTorus.mFourier (n ∘ Sum.inl) (a : UnitAddTorus ι))
      (fun a : lineClosure α => UnitAddTorus.mFourier (n ∘ Sum.inr) (a : UnitAddTorus ι)),
      integral_character, integral_character]
    have hsum : ∑ i, (n i : ℝ) * β' i = ∑ i, ((n ∘ Sum.inl) i : ℝ) * α i
        + μ * ∑ i, ((n ∘ Sum.inr) i : ℝ) * α i := by
      rw [Fintype.sum_sum_type, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by simp [hβ']; ring
    by_cases h0 : ∑ i, (n i : ℝ) * β' i = 0
    · obtain ⟨ha, hb⟩ := hres _ _ (hsum ▸ h0)
      rw [ite_eq_left h0, ite_eq_left ha, ite_eq_left hb, one_mul]
    · rw [ite_eq_right h0]
      by_cases ha : ∑ i, ((n ∘ Sum.inl) i : ℝ) * α i = 0
      · have hb : ∑ i, ((n ∘ Sum.inr) i : ℝ) * α i ≠ 0 := fun hb =>
          h0 (by rw [hsum, ha, hb, mul_zero, add_zero])
        rw [ite_eq_right hb, mul_zero]
      · rw [ite_eq_right ha, zero_mul]
  by_contra hp
  set p := Sum.elim (line α s₁) (line α s₂) with hpdef
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed
    (s := closure (range (line β'))) (t := {p}) isClosed_closure isClosed_singleton
    (disjoint_singleton_right.2 hp)
  have heq := integral_eq_of_character ν₁ ν₂ hchar
    ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hgm1 : AEStronglyMeasurable (fun x => (g x : ℂ)) ν₁ :=
    (Complex.continuous_ofReal.comp g.continuous).aestronglyMeasurable
  have hgm2 : AEStronglyMeasurable (fun x => (g x : ℂ)) ν₂ :=
    (Complex.continuous_ofReal.comp g.continuous).aestronglyMeasurable
  simp only [ContinuousMap.coe_mk] at heq
  rw [hν₁, integral_map hval.aemeasurable (hν₁ ▸ hgm1), hν₂,
    integral_map hgm.aemeasurable (hν₂ ▸ hgm2)] at heq
  have hzero : ∀ h : lineClosure β', g (h : UnitAddTorus (ι ⊕ ι)) = 0 := fun h =>
    hg0 (by rw [← coe_lineClosure]; exact h.2)
  simp only [hzero, Complex.ofReal_zero, integral_zero, integral_complex_ofReal] at heq
  have hpos : 0 < ∫ q, g (glue q) ∂((lineHaar α).prod (lineHaar α)) := by
    have h1 : line α s₁ ∈ lineClosure α := (line α).range.le_topologicalClosure ⟨_, rfl⟩
    have h2 : line α s₂ ∈ lineClosure α := (line α).range.le_topologicalClosure ⟨_, rfl⟩
    refine (g.continuous.comp hglue).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun q => (hg01 _).1)
      (x := (⟨_, h1⟩, ⟨_, h2⟩)) ?_
    have : g p = 1 := hg1 rfl
    show g p ≠ 0
    rw [this]; exact one_ne_zero
  exact hpos.ne' (by exact_mod_cast heq.symm)

end Kronecker

/-! ## The compact space of local patterns -/

/-- The torus of one scale. -/
abbrev Tor (β : ℝ) := Fin (deg β) → UnitAddCircle

/-- The state space: a phase at every scale, and a function. -/
abbrev State (β : ℝ) := (ℕ → Tor β) × (ℝ → ℝ)

/-- The phase `π(t)`: the class of `(t / β^j) weight` at every scale `j`. -/
noncomputable def phase (β : ℝ) : ℝ →+ (ℕ → Tor β) where
  toFun t j i := ((t / β ^ j * weight β i : ℝ) : UnitAddCircle)
  map_zero' := by funext j i; simp
  map_add' a b := by funext j i; simp [add_div, add_mul]

lemma continuous_phase (β : ℝ) : Continuous (phase β) :=
  continuous_pi fun _ => continuous_pi fun _ =>
    (AddCircle.continuous_mk' 1).comp ((continuous_id.div_const _).mul_const _)

/-- The capped distance from `x + t` to `X_m(β)`. -/
noncomputable def prof (m : ℕ) (β t : ℝ) : ℝ → ℝ :=
  fun x => min 1 (Metric.infDist (x + t) (digitSums m β))

/-- The state at time `t`. -/
noncomputable def point (m : ℕ) (β t : ℝ) : State β := (phase β t, prof m β t)

/-- The limit states along `t → ∞`. -/
def hull (m : ℕ) (β : ℝ) : Set (State β) := ⋂ T : ℝ, closure (point m β '' Ici T)

/-- Translation of a state. -/
noncomputable def shift {β : ℝ} (s : ℝ) (ω : State β) : State β :=
  (ω.1 + phase β s, fun x => ω.2 (x + s))

lemma prof_lipschitz (m : ℕ) (β t x y : ℝ) : |prof m β t x - prof m β t y| ≤ |x - y| := by
  have h := (Metric.lipschitz_infDist_pt (digitSums m β)).const_min 1
  have := h.dist_le_mul (x + t) (y + t)
  simpa [prof, Real.dist_eq] using this

lemma prof_mem (m : ℕ) (β t x : ℝ) : prof m β t x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one Metric.infDist_nonneg, min_le_left _ _⟩

lemma prof_eq_zero {m : ℕ} {β t x : ℝ} (h : x + t ∈ digitSums m β) : prof m β t x = 0 := by
  simp [prof, Metric.infDist_zero_of_mem h]

lemma continuous_shift {β : ℝ} (s : ℝ) : Continuous (shift (β := β) s) :=
  (continuous_fst.add continuous_const).prodMk
    (continuous_pi fun x => (continuous_apply (x + s)).comp continuous_snd)

lemma shift_point (m : ℕ) (β s t : ℝ) : shift s (point m β t) = point m β (t + s) := by
  refine Prod.ext ?_ ?_
  · exact (map_add (phase β) t s).symm
  · funext x
    simp [shift, point, prof, add_assoc, add_comm s t]

lemma isClosed_hull (m : ℕ) (β : ℝ) : IsClosed (hull m β) :=
  isClosed_iInter fun _ => isClosed_closure

lemma isCompact_box (β : ℝ) :
    IsCompact ((univ : Set (ℕ → Tor β)) ×ˢ (univ.pi fun _ : ℝ => Icc (0 : ℝ) 1)) :=
  isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc)

lemma point_mem_box (m : ℕ) (β t : ℝ) :
    point m β t ∈ (univ : Set (ℕ → Tor β)) ×ˢ (univ.pi fun _ : ℝ => Icc (0 : ℝ) 1) :=
  ⟨mem_univ _, fun x _ => prof_mem m β t x⟩

lemma isCompact_hull (m : ℕ) (β : ℝ) : IsCompact (hull m β) := by
  refine (isCompact_box β).of_isClosed_subset (isClosed_hull m β) fun ω hω => ?_
  refine closure_minimal ?_ (isCompact_box β).isClosed (mem_iInter.1 hω 0)
  rintro _ ⟨t, _, rfl⟩
  exact point_mem_box m β t

lemma shift_mem_hull {m : ℕ} {β : ℝ} {ω : State β} (hω : ω ∈ hull m β) (s : ℝ) :
    shift s ω ∈ hull m β := by
  refine mem_iInter.2 fun T => ?_
  have h := mem_iInter.1 hω (T - s)
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_shift s)
    (mem_image_of_mem _ h))
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨t + s, by simp only [mem_Ici] at ht ⊢; linarith, (shift_point m β s t).symm⟩

/-- Every limit state is the limit of `point` along an ultrafilter going to infinity. -/
lemma exists_ultrafilter {m : ℕ} {β : ℝ} {ω : State β} (hω : ω ∈ hull m β) :
    ∃ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ atTop ∧ Tendsto (point m β) U (𝓝 ω) := by
  have hne : (atTop ⊓ comap (point m β) (𝓝 ω)).NeBot := by
    rw [(atTop_basis.inf_basis_neBot_iff ((𝓝 ω).basis_sets.comap (point m β)))]
    intro T _ V hV
    obtain ⟨y, hyV, t, ht, rfl⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hω T) V hV
    exact ⟨t, ht, hyV⟩
  refine ⟨Ultrafilter.of (atTop ⊓ comap (point m β) (𝓝 ω)),
    (Ultrafilter.of_le _).trans inf_le_left, ?_⟩
  exact tendsto_iff_comap.2 ((Ultrafilter.of_le _).trans inf_le_right)

lemma lipschitz_of_mem_hull {m : ℕ} {β : ℝ} {ω : State β} (hω : ω ∈ hull m β) (x y : ℝ) :
    |ω.2 x - ω.2 y| ≤ |x - y| := by
  have hc : IsClosed {p : State β | |p.2 x - p.2 y| ≤ |x - y|} :=
    isClosed_le ((((continuous_apply x).comp continuous_snd).sub
      ((continuous_apply y).comp continuous_snd)).abs) continuous_const
  refine closure_minimal ?_ hc (mem_iInter.1 hω 0)
  rintro _ ⟨t, _, rfl⟩
  exact prof_lipschitz m β t x y

lemma continuousOn_eval (m : ℕ) (β : ℝ) :
    ContinuousOn (fun p : State β × ℝ => p.1.2 p.2) (hull m β ×ˢ univ) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith'
    (fun p : State β × ℝ => p.1.2 p.2) 1 (fun ω hω => ?_) (fun x _ => ?_)
  · exact (LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq] using lipschitz_of_mem_hull hω x y).lipschitzOnWith
  · exact ((continuous_apply x).comp continuous_snd).continuousOn

lemma tendsto_eval {m : ℕ} {β : ℝ} {ω : State β} {l : Filter ℝ}
    (h : Tendsto (point m β) l (𝓝 ω)) {g : ℝ → ℝ} {x : ℝ} (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun t => prof m β t (g t)) l (𝓝 (ω.2 x)) := by
  have h1 : Tendsto (fun t => prof m β t x) l (𝓝 (ω.2 x)) :=
    tendsto_pi_nhds.1 ((continuous_snd.tendsto ω).comp h) x
  have h2 : Tendsto (fun t => prof m β t (g t) - prof m β t x) l (𝓝 0) := by
    refine squeeze_zero_norm (fun t => prof_lipschitz m β t (g t) x) ?_
    have := (hg.sub_const x).abs
    simpa using this
  have := h2.add h1
  simpa using this

lemma phase_mem_closure {m : ℕ} {β : ℝ} {ω : State β} (hω : ω ∈ hull m β) :
    ω.1 ∈ closure (range (phase β)) := by
  have hc : IsClosed {p : State β | p.1 ∈ closure (range (phase β))} :=
    isClosed_closure.preimage continuous_fst
  refine closure_minimal ?_ hc (mem_iInter.1 hω 0)
  rintro _ ⟨t, _, rfl⟩
  exact subset_closure ⟨t, rfl⟩

lemma exists_mem_digitSums_Icc {m : ℕ} {β : ℝ} (hβ1 : 1 < β) (hm : β ≤ m + 1) {y : ℝ}
    (hy : 0 ≤ y) : ∃ x ∈ digitSums m β, x ∈ Icc y (y + 1) := by
  have hR : 1 ≤ (m : ℝ) / (β - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (y + 2) hβ1
  obtain ⟨p, hp, h1, h2⟩ := lowSums_gap hβ1 hm k (y + 1) (by linarith) (by
    have := mul_le_mul_of_nonneg_right hR (show 0 ≤ β ^ k - 1 by linarith)
    linarith)
  exact ⟨p, lowSums_subset _ _ _ hp, by linarith, h1⟩

lemma exists_zero {m : ℕ} {β : ℝ} (hβ1 : 1 < β) (hm : β ≤ m + 1) {ω : State β}
    (hω : ω ∈ hull m β) (y : ℝ) : ∃ x ∈ Icc y (y + 1), ω.2 x = 0 := by
  obtain ⟨U, hU, h⟩ := exists_ultrafilter hω
  have hex : ∀ t : ℝ, ∃ x ∈ Icc y (y + 1), 0 ≤ t + y → x + t ∈ digitSums m β := by
    intro t
    by_cases ht : 0 ≤ t + y
    · obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_digitSums_Icc hβ1 hm ht
      exact ⟨z - t, ⟨by linarith, by linarith⟩, fun _ => by simpa using hz⟩
    · exact ⟨y, ⟨le_rfl, by linarith⟩, fun h => absurd h ht⟩
  choose g hg hgX using hex
  obtain ⟨x, hx, hle⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map g)
    (Ultrafilter.mem_map.2 (univ_mem' hg))
  have hgx : Tendsto g U (𝓝 x) := hle
  refine ⟨x, hx, tendsto_nhds_unique (tendsto_eval h hgx) ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hU (Ici_mem_atTop (-y))] with t ht
  have ht' : 0 ≤ t + y := by simp only [mem_Ici] at ht; linarith
  exact (prof_eq_zero (hgX t ht')).symm

/-- A zero of a limit state is approximated by points of `X - t`. -/
lemma exists_approx {m : ℕ} {β : ℝ} {ω : State β} {U : Ultrafilter ℝ}
    (hU : (U : Filter ℝ) ≤ atTop) (h : Tendsto (point m β) U (𝓝 ω)) {x : ℝ}
    (hx : ω.2 x = 0) : ∃ a : ℝ → ℝ, (∀ t, a t ∈ digitSums m β) ∧
      Tendsto (fun t => a t - t) U (𝓝 x) := by
  have hex : ∀ t : ℝ, ∃ a ∈ digitSums m β,
      dist (x + t) a < Metric.infDist (x + t) (digitSums m β) + 1 / (|t| + 1) := by
    intro t
    exact (Metric.infDist_lt_iff ⟨0, zero_mem_digitSums m β⟩).1
      (lt_add_of_pos_right _ (by positivity))
  choose a ha had using hex
  refine ⟨a, ha, ?_⟩
  have h0 : Tendsto (fun t => prof m β t x) U (𝓝 0) := hx ▸ tendsto_eval h tendsto_const_nhds
  have h1 : Tendsto (fun t => Metric.infDist (x + t) (digitSums m β)) U (𝓝 0) := by
    refine h0.congr' ?_
    filter_upwards [h0.eventually_lt_const zero_lt_one] with t ht
    unfold prof at ht ⊢
    rcases min_lt_iff.1 ht with h | h
    · exact absurd h (lt_irrefl _)
    · exact min_eq_right h.le
  have h2 : Tendsto (fun t : ℝ => 1 / (|t| + 1)) U (𝓝 0) := by
    have : Tendsto (fun t : ℝ => |t| + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_abs_atTop_atTop
    exact (tendsto_const_nhds.div_atTop this).mono_left hU
  have h3 : Tendsto (fun t => a t - t - x) U (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) (by simpa using h1.add h2)
    have := (had t).le
    rw [Real.dist_eq, abs_sub_comm] at this
    rw [Real.norm_eq_abs, show a t - t - x = a t - (x + t) by ring, ← one_div]
    exact this
  simpa using h3.add_const x

/-! ## Finiteness of the fibre over the zero phase -/

lemma tendsto_sub_round {l : Filter ℝ} {g : ℝ → ℝ}
    (h : Tendsto (fun t => ((g t : ℝ) : UnitAddCircle)) l (𝓝 0)) :
    Tendsto (fun t => g t - round (g t)) l (𝓝 0) := by
  have := tendsto_zero_iff_norm_tendsto_zero.1 h
  refine tendsto_zero_iff_norm_tendsto_zero.2 (this.congr fun t => ?_)
  rw [UnitAddCircle.norm_eq, Real.norm_eq_abs]

lemma finite_fibre {m : ℕ} {β : ℝ} (hβ : IsPisot β) :
    {ω : State β | ω ∈ hull m β ∧ ω.1 = 0}.Finite := by
  classical
  have hβ1 : 1 < β := hβ.2.1
  obtain ⟨K, hK0, hK⟩ := exists_high_bound hβ m
  set R : ℝ := m / (β - 1) with hR
  have hR0 : 0 ≤ R := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hQ := conjBound_nonneg hβ m
  set M : ℤ := ⌈K * (R + 1 + conjBound m β)⌉ + 1 with hM
  set Λ : Finset (Fin (deg β) → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-M) M with hΛ
  by_contra hinf
  obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Λ.powerset.card + 1)
  -- a window on which the members of `F` are told apart
  have hsep : ∀ p ∈ F ×ˢ F, ∃ x : ℝ, p.1 ≠ p.2 → p.1.2 x ≠ p.2.2 x := by
    intro p hp
    rw [Finset.mem_product] at hp
    by_cases h : p.1 = p.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · have : p.1.2 ≠ p.2.2 := fun h2 => h (Prod.ext (by
        rw [(hF hp.1).2, (hF hp.2).2]) h2)
      obtain ⟨x, hx⟩ := Function.ne_iff.1 this
      exact ⟨x, fun _ => hx⟩
  choose! w hw using hsep
  set A : ℝ := 1 + ∑ p ∈ F ×ˢ F, |w p| with hA
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (A + 1) hβ1
  have hbj : (0 : ℝ) < β ^ j := pow_pos (by linarith) _
  -- labels of the high parts
  let k : ℝ → Fin (deg β) → ℤ := fun t i => round (t / β ^ j * weight β i)
  let r : ℝ → Fin (deg β) → ℝ := fun t i => t / β ^ j * weight β i - k t i
  let u : ℝ → (Fin (deg β) → ℤ) → ℝ :=
    fun t ℓ => ∑ i, ((ℓ i : ℝ) - r t i) * β ^ (i : ℕ)
  let u₀ : (Fin (deg β) → ℤ) → ℝ := fun ℓ => ∑ i, (ℓ i : ℝ) * β ^ (i : ℕ)
  let has : ℝ → (Fin (deg β) → ℤ) → Prop :=
    fun t ℓ => ∃ a ∈ digitSums m β, a - t / β ^ j = u t ℓ
  have hUex : ∀ ω : State β, ∃ U : Ultrafilter ℝ, ω ∈ F →
      (U : Filter ℝ) ≤ atTop ∧ Tendsto (point m β) U (𝓝 ω) := by
    intro ω
    by_cases h : ω ∈ F
    · obtain ⟨U, hU⟩ := exists_ultrafilter (hF h).1
      exact ⟨U, fun _ => hU⟩
    · exact ⟨Ultrafilter.of atTop, fun h' => absurd h' h⟩
  choose U hU using hUex
  have hr : ∀ ω ∈ F, ∀ i, Tendsto (fun t => r t i) (U ω) (𝓝 0) := by
    intro ω hω i
    refine tendsto_sub_round ?_
    have h1 : Tendsto (fun t => (point m β t).1 j i) (U ω) (𝓝 (ω.1 j i)) :=
      (((continuous_apply i).comp ((continuous_apply j).comp
        (continuous_fst (X := ℕ → Tor β) (Y := ℝ → ℝ)))).tendsto ω).comp (hU ω hω).2
    rw [(hF hω).2] at h1
    exact h1
  have hu : ∀ ω ∈ F, ∀ ℓ, Tendsto (fun t => u t ℓ) (U ω) (𝓝 (u₀ ℓ)) := by
    intro ω hω ℓ
    refine tendsto_finsetSum _ fun i _ => ?_
    have := ((hr ω hω i).const_sub (ℓ i : ℝ)).mul_const (β ^ (i : ℕ))
    simpa using this
  -- the points of `X - t` relevant to the window
  have hlab : ∀ t x : ℝ, |x| ≤ A → prof m β t x < 1 → ∃ p ∈ lowSums m β j, ∃ ℓ ∈ Λ,
      has t ℓ ∧ |(x + t) - (p + β ^ j * (t / β ^ j + u t ℓ))| = prof m β t x := by
    intro t x hx hlt
    have hd : Metric.infDist (x + t) (digitSums m β) < 1 := by
      unfold prof at hlt
      rcases min_lt_iff.1 hlt with h | h
      · exact absurd h (lt_irrefl _)
      · exact h
    have hclosed : IsClosed (digitSums m β) := isClosed_digitSums hβ1
    obtain ⟨b, hb, hbd⟩ := hclosed.exists_infDist_eq_dist ⟨0, zero_mem_digitSums m β⟩ (x + t)
    have hbx : |x + t - b| < 1 := by rw [← Real.dist_eq, ← hbd]; exact hd
    obtain ⟨p, hp, a, ha, hpa⟩ := exists_low_high j hb
    have hp0 : 0 ≤ p := digitSums_nonneg (by linarith) (lowSums_subset _ _ _ hp)
    have hpR : p ≤ R * β ^ j := by
      obtain ⟨d, hd', rfl⟩ := hp
      calc ∑ i ∈ Finset.range j, (d i : ℝ) * β ^ i
          ≤ ∑ i ∈ Finset.range j, (m : ℝ) * β ^ i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hd' i))
              (pow_nonneg (by linarith) _)
        _ = R * (β ^ j - 1) := by
            rw [← Finset.mul_sum, geom_sum_eq hβ1.ne', hR]; ring
        _ ≤ R * β ^ j := mul_le_mul_of_nonneg_left (by linarith) hR0
    have hat : |a - t / β ^ j| ≤ R + 1 := by
      have h1 := abs_lt.1 hbx
      have h2 := abs_le.1 hx
      have e : a - t / β ^ j = (b - t - p) / β ^ j := by
        rw [hpa]; field_simp; ring
      rw [e, abs_div, abs_of_pos hbj, div_le_iff₀ hbj, abs_le]
      have h3 : A + 1 ≤ β ^ j := hj.le
      have h4 : (R + 1) * β ^ j = R * β ^ j + β ^ j := by ring
      constructor <;> linarith [mul_nonneg hR0 hbj.le]
    obtain ⟨c, hc, hcb⟩ := hK a ha
    let ℓ : Fin (deg β) → ℤ := fun i => c i - k t i
    have hau : a - t / β ^ j = u t ℓ := by
      have h1 : t / β ^ j = ∑ i, (t / β ^ j * weight β i) * β ^ (i : ℕ) := by
        simp only [mul_assoc]
        rw [← Finset.mul_sum, sum_weight hβ, mul_one]
      calc a - t / β ^ j = ∑ i, (c i : ℝ) * β ^ (i : ℕ)
            - ∑ i, (t / β ^ j * weight β i) * β ^ (i : ℕ) := by rw [← hc, ← h1]
        _ = u t ℓ := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [ℓ, r]; push_cast; ring
    refine ⟨p, hp, ℓ, ?_, ⟨a, ha, hau⟩, ?_⟩
    · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
      have h1 := hcb (t / β ^ j) i
      have h2 : |r t i| ≤ 1 / 2 := abs_sub_round _
      have h3 : (ℓ i : ℝ) = ((c i : ℝ) - t / β ^ j * weight β i) + r t i := by
        simp only [ℓ, r]; push_cast; ring
      have h4 : |(ℓ i : ℝ)| ≤ K * (R + 1 + conjBound m β) + 1 := by
        rw [h3]
        refine (abs_add_le _ _).trans (add_le_add (h1.trans ?_) (by linarith))
        exact mul_le_mul_of_nonneg_left (by linarith) hK0
      have h5 := Int.le_ceil (K * (R + 1 + conjBound m β))
      have h6 : |(ℓ i : ℝ)| ≤ (M : ℝ) := by
        rw [hM]; push_cast; linarith
      exact_mod_cast h6
    · have : p + β ^ j * (t / β ^ j + u t ℓ) = b := by
        rw [← hau, hpa]; ring
      rw [this, ← Real.dist_eq, ← hbd]
      unfold prof
      rw [min_eq_right hd.le]
  let S : State β → Finset (Fin (deg β) → ℤ) := fun ω => Λ.filter fun ℓ => ∀ᶠ t in U ω, has t ℓ
  have hle : ∀ ω ∈ F, ∀ ω' ∈ F, S ω' = S ω → ∀ x : ℝ, |x| ≤ A → ω.2 x ≤ ω'.2 x := by
    intro ω hω ω' hω' hS x hx
    have h1 : ω.2 x ≤ 1 :=
      le_of_tendsto (tendsto_eval (hU ω hω).2 tendsto_const_nhds)
        (Eventually.of_forall fun t => (prof_mem m β t x).2)
    have h2' := tendsto_eval (hU ω' hω').2 (tendsto_const_nhds (x := x))
    rcases lt_or_ge (ω'.2 x) 1 with hlt | hge
    swap
    · exact h1.trans hge
    have hev : ∀ᶠ t in (U ω' : Filter ℝ), ∃ q ∈ (lowSums m β j) ×ˢ (Λ : Set _),
        has t q.2 ∧ |(x + t) - (q.1 + β ^ j * (t / β ^ j + u t q.2))| = prof m β t x := by
      filter_upwards [h2'.eventually_lt_const hlt] with t ht
      obtain ⟨p, hp, ℓ, hℓ, h3, h4⟩ := hlab t x hx ht
      exact ⟨(p, ℓ), ⟨hp, hℓ⟩, h3, h4⟩
    obtain ⟨q, hq, hqev⟩ := (Ultrafilter.eventually_exists_mem_iff
      ((lowSums_finite m β j).prod Λ.finite_toSet)).1 hev
    have hmemS : q.2 ∈ S ω' :=
      Finset.mem_filter.2 ⟨hq.2, hqev.mono fun t ht => ht.1⟩
    rw [hS] at hmemS
    have hmemS' := (Finset.mem_filter.1 hmemS).2
    have hlim : ∀ η ∈ F, Tendsto (fun t => |x - q.1 - β ^ j * u t q.2|) (U η)
        (𝓝 |x - q.1 - β ^ j * u₀ q.2|) := fun η hη =>
      (((hu η hη q.2).const_mul (β ^ j)).const_sub (x - q.1)).abs
    have e : ∀ t, (x + t) - (q.1 + β ^ j * (t / β ^ j + u t q.2))
        = x - q.1 - β ^ j * u t q.2 := fun t => by field_simp; ring
    have h3 : ω'.2 x = |x - q.1 - β ^ j * u₀ q.2| := by
      refine tendsto_nhds_unique h2' ((hlim ω' hω').congr' ?_)
      filter_upwards [hqev] with t ht
      rw [← e t, ht.2]
    rw [h3]
    refine le_of_tendsto_of_tendsto (tendsto_eval (hU ω hω).2 tendsto_const_nhds)
      (hlim ω hω) ?_
    filter_upwards [hmemS'] with t ht
    obtain ⟨a, ha, hau⟩ := ht
    have hX : q.1 + β ^ j * a ∈ digitSums m β := low_add_high hq.1 ha
    have : |x - q.1 - β ^ j * u t q.2| = dist (x + t) (q.1 + β ^ j * a) := by
      rw [Real.dist_eq, ← e t, ← hau]; congr 3; ring
    rw [this]
    exact (min_le_right _ _).trans (Metric.infDist_le_dist_of_mem hX)
  obtain ⟨ω, hω, ω', hω', hne, hS⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := F) (t := Λ.powerset) (f := S) (by rw [hcard]; exact Nat.lt_succ_self _)
    (fun ω _ => Finset.mem_powerset.2 (Finset.filter_subset _ _))
  have hmem : (ω, ω') ∈ F ×ˢ F := Finset.mem_product.2 ⟨hω, hω'⟩
  have hwA : |w (ω, ω')| ≤ A := by
    have := Finset.single_le_sum (f := fun p => |w p|) (fun _ _ => abs_nonneg _) hmem
    linarith
  exact hw _ hmem hne (le_antisymm (hle ω hω ω' hω' hS.symm _ hwA)
    (hle ω' hω' ω hω hS _ hwA))

/-! ## Joint translations -/

/-- Translate the first state by `s` and the second by `-s / lam`. -/
noncomputable def act {β : ℝ} (lam s : ℝ) (p : State β × State β) : State β × State β :=
  (shift s p.1, shift (-s / lam) p.2)

/-- Nonempty closed invariant sets of pairs of limit states. -/
def Invariant (m : ℕ) (β lam : ℝ) (E : Set (State β × State β)) : Prop :=
  E ⊆ hull m β ×ˢ hull m β ∧ IsClosed E ∧ E.Nonempty ∧ ∀ s, MapsTo (act lam s) E E

lemma continuous_act {β : ℝ} (lam s : ℝ) : Continuous (act (β := β) lam s) :=
  ((continuous_shift s).comp continuous_fst).prodMk ((continuous_shift _).comp continuous_snd)

lemma Invariant.isCompact {m : ℕ} {β lam : ℝ} {E : Set (State β × State β)}
    (h : Invariant m β lam E) : IsCompact E :=
  ((isCompact_hull m β).prod (isCompact_hull m β)).of_isClosed_subset h.2.1 h.1

/-- The phases of the two translates are jointly dense. -/
lemma joint_dense {β lam : ℝ} (hβ : IsPisot β) (hlam : 0 < lam)
    (hK : lam ∉ IntermediateField.adjoin ℚ {β}) (s₁ s₂ : ℝ) :
    (phase β s₁, phase β s₂)
      ∈ closure (range fun t => (phase β t, phase β (-t / lam))) := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ.2.1).ne'
  have happ : ∀ N : ℕ, ∃ t : ℝ, ∀ j < N, ∀ i,
      dist (phase β t j i) (phase β s₁ j i) < 1 / (N + 1) ∧
      dist (phase β (-t / lam) j i) (phase β s₂ j i) < 1 / (N + 1) := by
    intro N
    let α : Fin N × Fin (deg β) → ℝ := fun p => weight β p.2 / β ^ (p.1 : ℕ)
    have hαK : ∀ n : Fin N × Fin (deg β) → ℤ,
        ∑ p, (n p : ℝ) * α p ∈ IntermediateField.adjoin ℚ {β} := fun n =>
      sum_mem fun p _ => mul_mem (intCast_mem _ _) (div_mem (weight_mem _)
        (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ β) _))
    have hres : ∀ n n' : Fin N × Fin (deg β) → ℤ,
        ∑ p, (n p : ℝ) * α p + -(1 / lam) * ∑ p, (n' p : ℝ) * α p = 0 →
        ∑ p, (n p : ℝ) * α p = 0 ∧ ∑ p, (n' p : ℝ) * α p = 0 := by
      intro n n' h
      have hA := hαK n
      have hB := hαK n'
      set A := ∑ p, (n p : ℝ) * α p
      set B := ∑ p, (n' p : ℝ) * α p
      by_cases hB0 : B = 0
      · exact ⟨by simpa [hB0] using h, hB0⟩
      · have h1 : A * lam = B := by
          have : A = B / lam := by linear_combination h
          rw [this]; field_simp
        have hA0 : A ≠ 0 := fun h0 => hB0 (by rw [← h1, h0, zero_mul])
        have : lam = B / A := by rw [← h1]; field_simp
        exact absurd (this ▸ div_mem hB hA) hK
    have h := joint_line α (-(1 / lam)) hres s₁ s₂
    obtain ⟨y, ⟨t, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 h (1 / (N + 1)) (by positivity)
    refine ⟨t, fun j hj i => ?_⟩
    have h1 := (dist_le_pi_dist _ _ (Sum.inl (⟨j, hj⟩, i))).trans_lt hy
    have h2 := (dist_le_pi_dist _ _ (Sum.inr (⟨j, hj⟩, i))).trans_lt hy
    rw [dist_comm] at h1 h2
    have e1 : line (Sum.elim α fun p => -(1 / lam) * α p) t (Sum.inl (⟨j, hj⟩, i))
        = phase β t j i := by
      change ((t * (weight β i / β ^ j) : ℝ) : UnitAddCircle)
        = ((t / β ^ j * weight β i : ℝ) : UnitAddCircle)
      congr 1; ring
    have e2 : line (Sum.elim α fun p => -(1 / lam) * α p) t (Sum.inr (⟨j, hj⟩, i))
        = phase β (-t / lam) j i := by
      change ((t * (-(1 / lam) * (weight β i / β ^ j)) : ℝ) : UnitAddCircle)
        = ((-t / lam / β ^ j * weight β i : ℝ) : UnitAddCircle)
      congr 1; ring
    have e3 : line α s₁ (⟨j, hj⟩, i) = phase β s₁ j i := by
      change ((s₁ * (weight β i / β ^ j) : ℝ) : UnitAddCircle)
        = ((s₁ / β ^ j * weight β i : ℝ) : UnitAddCircle)
      congr 1; ring
    have e4 : line α s₂ (⟨j, hj⟩, i) = phase β s₂ j i := by
      change ((s₂ * (weight β i / β ^ j) : ℝ) : UnitAddCircle)
        = ((s₂ / β ^ j * weight β i : ℝ) : UnitAddCircle)
      congr 1; ring
    rw [e1, Sum.elim_inl, e3] at h1
    rw [e2, Sum.elim_inr, e4] at h2
    exact ⟨h1, h2⟩
  choose t ht using happ
  have hlim : ∀ (x : ℕ → ℝ) (s : ℝ),
      (∀ j i, ∀ N, j < N → dist (phase β (x N) j i) (phase β s j i) < 1 / (N + 1)) →
      Tendsto (fun N => phase β (x N)) atTop (𝓝 (phase β s)) := by
    intro x s h
    refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun i => ?_
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat)
    filter_upwards [eventually_gt_atTop j] with N hN
    exact (h j i N hN).le
  refine mem_closure_of_tendsto ((hlim t s₁ fun j i N h => (ht N j h i).1).prodMk_nhds
    (hlim (fun N => -t N / lam) s₂ fun j i N h => (ht N j h i).2))
    (Eventually.of_forall fun N => ⟨t N, rfl⟩)

/-- A nonempty closed invariant set projects onto all pairs of phases. -/
lemma Invariant.exists_phase {m : ℕ} {β lam : ℝ} {E : Set (State β × State β)}
    (hE : Invariant m β lam E) (hβ : IsPisot β) (hlam : 0 < lam)
    (hK : lam ∉ IntermediateField.adjoin ℚ {β}) {g h : ℕ → Tor β}
    (hg : g ∈ closure (range (phase β))) (hh : h ∈ closure (range (phase β))) :
    ∃ p ∈ E, p.1.1 = g ∧ p.2.1 = h := by
  let proj : State β × State β → (ℕ → Tor β) × (ℕ → Tor β) := fun p => (p.1.1, p.2.1)
  have hproj : Continuous proj :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  have hclosed : IsClosed (proj '' E) := (hE.isCompact.image hproj).isClosed
  obtain ⟨p₀, hp₀⟩ := hE.2.2.1
  have hG : ((phase β).range.topologicalClosure : Set (ℕ → Tor β))
      = closure (range (phase β)) := by
    rw [AddSubgroup.topologicalClosure_coe, AddMonoidHom.coe_range]
  have hsub : ∀ a ∈ closure (range (phase β)), ∀ b ∈ closure (range (phase β)),
      a - b ∈ closure (range (phase β)) := by
    intro a ha b hb
    rw [← hG] at ha hb ⊢
    exact sub_mem ha hb
  have h1 := hsub g hg _ (phase_mem_closure (hE.1 hp₀).1)
  have h2 := hsub h hh _ (phase_mem_closure (hE.1 hp₀).2)
  have h3 : closure (range (phase β)) ×ˢ closure (range (phase β))
      ⊆ closure (range fun t => (phase β t, phase β (-t / lam))) := by
    rw [← closure_prod_eq]
    refine closure_minimal ?_ isClosed_closure
    rintro ⟨_, _⟩ ⟨⟨s₁, rfl⟩, ⟨s₂, rfl⟩⟩
    exact joint_dense hβ hlam hK s₁ s₂
  have h4 := image_closure_subset_closure_image
    (f := fun x : (ℕ → Tor β) × (ℕ → Tor β) => (p₀.1.1, p₀.2.1) + x)
    (continuous_const.add continuous_id) (mem_image_of_mem _ (h3 (mk_mem_prod h1 h2)))
  have h5 : (g, h) ∈ proj '' E := by
    have e : (p₀.1.1, p₀.2.1) + (g - p₀.1.1, h - p₀.2.1) = (g, h) :=
      Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
    simp only [e] at h4
    refine closure_minimal ?_ hclosed h4
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨act lam t p₀, hE.2.2.2 t hp₀, rfl⟩
  obtain ⟨p, hp, he⟩ := h5
  exact ⟨p, hp, (Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2⟩

lemma Invariant.exists_minimal {m : ℕ} {β lam : ℝ} {E : Set (State β × State β)}
    (hE : Invariant m β lam E) : ∃ M ⊆ E, Minimal (Invariant m β lam) M := by
  refine zorn_superset_nonempty {M | Invariant m β lam M} (fun c hc hchain hne => ?_) E hE
  obtain ⟨M₀, hM₀⟩ := hne
  have : Nonempty c := ⟨⟨M₀, hM₀⟩⟩
  refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hM₀).trans (hc hM₀).1,
    isClosed_sInter fun M hM => (hc hM).2.1, ?_,
    fun s p hp => mem_sInter.2 fun M hM => (hc hM).2.2.2 s (mem_sInter.1 hp M hM)⟩,
    fun M hM => sInter_subset_of_mem hM⟩
  refine IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed ?_
    (fun M hM => (hc hM).2.2.1) (fun M hM => Invariant.isCompact (hc hM))
    (fun M hM => (hc hM).2.1)
  intro a ha b hb
  rcases hchain.total ha hb with h | h
  · exact ⟨a, ha, Subset.rfl, h⟩
  · exact ⟨b, hb, h, Subset.rfl⟩

/-- There are only finitely many minimal invariant sets. -/
lemma finite_minimal {m : ℕ} {β lam : ℝ} (hβ : IsPisot β) (hlam : 0 < lam)
    (hK : lam ∉ IntermediateField.adjoin ℚ {β}) :
    {M | Minimal (Invariant m β lam) M}.Finite := by
  have h0 : (0 : ℕ → Tor β) ∈ closure (range (phase β)) :=
    subset_closure ⟨0, map_zero _⟩
  have hex : ∀ M ∈ {M | Minimal (Invariant m β lam) M},
      ∃ p ∈ M, p.1.1 = 0 ∧ p.2.1 = 0 := fun M hM => hM.1.exists_phase hβ hlam hK h0 h0
  choose! f hfM hf1 hf2 using hex
  refine Set.Finite.of_injOn (f := f)
    (t := {ω : State β | ω ∈ hull m β ∧ ω.1 = 0} ×ˢ {ω : State β | ω ∈ hull m β ∧ ω.1 = 0})
    (fun M hM => ?_) (fun M hM N hN h => ?_) ((finite_fibre hβ).prod (finite_fibre hβ))
  · have h := hM.1.1 (hfM M hM)
    exact ⟨⟨h.1, hf1 M hM⟩, ⟨h.2, hf2 M hM⟩⟩
  · have hMN : Invariant m β lam (M ∩ N) :=
      ⟨inter_subset_left.trans hM.1.1, hM.1.2.1.inter hN.1.2.1,
        ⟨f M, hfM M hM, h ▸ hfM N hN⟩,
        fun s => (hM.1.2.2.2 s).inter_inter (hN.1.2.2.2 s)⟩
    exact Subset.antisymm ((hM.2 hMN inter_subset_left).trans inter_subset_right)
      ((hN.2 hMN inter_subset_right).trans inter_subset_left)

/-! ## The set of attainable errors -/

/-- The errors `-u - lam v` in `[c, c + 1]` given by zeros `u`, `v` of a pair in `M`. -/
def errors {β : ℝ} (lam c : ℝ) (M : Set (State β × State β)) : Set ℝ :=
  Icc c (c + 1) ∩ (fun q : (State β × State β) × (ℝ × ℝ) => -q.2.1 - lam * q.2.2) ''
    {q | q ∈ M ×ˢ (Icc (-c - lam - 1) (-c) ×ˢ Icc (0 : ℝ) 1) ∧
      q.1.1.2 q.2.1 = 0 ∧ q.1.2.2 q.2.2 = 0}

lemma isClosed_errors {m : ℕ} {β lam c : ℝ} {M : Set (State β × State β)}
    (hM : Invariant m β lam M) : IsClosed (errors lam c M) := by
  refine isClosed_Icc.inter (IsCompact.isClosed (IsCompact.image ?_
    (by fun_prop : Continuous fun q : (State β × State β) × (ℝ × ℝ) => -q.2.1 - lam * q.2.2)))
  set D := M ×ˢ (Icc (-c - lam - 1) (-c) ×ˢ Icc (0 : ℝ) 1) with hD
  have hDc : IsCompact D := hM.isCompact.prod (isCompact_Icc.prod isCompact_Icc)
  have h1 : ContinuousOn (fun q : (State β × State β) × (ℝ × ℝ) => q.1.1.2 q.2.1) D :=
    (continuousOn_eval m β).comp
      (by fun_prop : Continuous fun q : (State β × State β) × (ℝ × ℝ) => (q.1.1, q.2.1)
        ).continuousOn (fun q hq => ⟨(hM.1 hq.1).1, mem_univ _⟩)
  have h2 : ContinuousOn (fun q : (State β × State β) × (ℝ × ℝ) => q.1.2.2 q.2.2) D :=
    (continuousOn_eval m β).comp
      (by fun_prop : Continuous fun q : (State β × State β) × (ℝ × ℝ) => (q.1.2, q.2.2)
        ).continuousOn (fun q hq => ⟨(hM.1 hq.1).2, mem_univ _⟩)
  have hz : IsClosed ((D ∩ (fun q => q.1.1.2 q.2.1) ⁻¹' {0})
      ∩ (D ∩ (fun q => q.1.2.2 q.2.2) ⁻¹' {0})) :=
    (h1.preimage_isClosed_of_isClosed hDc.isClosed isClosed_singleton).inter
      (h2.preimage_isClosed_of_isClosed hDc.isClosed isClosed_singleton)
  refine hDc.of_isClosed_subset ?_ (fun q hq => hq.1)
  convert hz using 1
  ext q
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
  tauto

/-- A zero of a limit state with the phase of `s` lies in `-s + ℤ[β]`, with bounded
coordinates. -/
lemma exists_box {m : ℕ} {β : ℝ} (hβ : IsPisot β) (D : ℝ) :
    ∃ Λ : Finset (Fin (deg β) → ℤ), ∀ ω ∈ hull m β, ∀ s u : ℝ, |s| ≤ 1 → |u| ≤ D →
      ω.1 = phase β s → ω.2 u = 0 → ∃ ℓ ∈ Λ, u + s = ∑ i, (ℓ i : ℝ) * β ^ (i : ℕ) := by
  obtain ⟨K, hK0, hK⟩ := exists_high_bound hβ m
  set W : ℝ := ∑ i, |weight β i| with hW
  set M : ℤ := ⌈K * (D + 1 + conjBound m β) + W + 1⌉ with hM
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-M) M, fun ω hω s u hs hu hph h0 => ?_⟩
  obtain ⟨U, hU, h⟩ := exists_ultrafilter hω
  obtain ⟨a, ha, hlim⟩ := exists_approx hU h h0
  choose c hc hcb using fun t => hK (a t) (ha t)
  let k : ℝ → Fin (deg β) → ℤ := fun t i => round ((t - s) * weight β i)
  have hk : ∀ i, Tendsto (fun t => (t - s) * weight β i - k t i) U (𝓝 0) := by
    intro i
    refine tendsto_sub_round ?_
    have h1 : Tendsto (fun t => (point m β t).1 0 i) U (𝓝 (ω.1 0 i)) :=
      (((continuous_apply i).comp ((continuous_apply 0).comp
        (continuous_fst (X := ℕ → Tor β) (Y := ℝ → ℝ)))).tendsto ω).comp h
    have h2 := h1.sub_const ((phase β s) 0 i)
    rw [hph, sub_self] at h2
    refine h2.congr fun t => ?_
    have e : ∀ x : ℝ, phase β x 0 i = ((x * weight β i : ℝ) : UnitAddCircle) := fun x => by
      change ((x / β ^ 0 * weight β i : ℝ) : UnitAddCircle) = _
      rw [pow_zero, div_one]
    change phase β t 0 i - phase β s 0 i = _
    rw [e, e, ← AddCircle.coe_sub]
    congr 1; ring
  have hev : ∀ᶠ t in (U : Filter ℝ), ∃ ℓ ∈
      ((Fintype.piFinset fun _ : Fin (deg β) => Finset.Icc (-M) M) : Set (Fin (deg β) → ℤ)),
      (fun i => c t i - k t i) = ℓ := by
    have h1 : ∀ᶠ t in (U : Filter ℝ), |a t - t - u| < 1 := by
      have := (hlim.sub_const u).abs
      rw [sub_self, abs_zero] at this
      exact this.eventually_lt_const zero_lt_one
    filter_upwards [h1] with t ht
    refine ⟨_, ?_, rfl⟩
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
    have h2 := hcb t t i
    have h3 : |a t - t| ≤ D + 1 := by
      have := abs_sub_abs_le_abs_sub (a t - t) u
      linarith
    have h4 : |(c t i : ℝ) - t * weight β i| ≤ K * (D + 1 + conjBound m β) :=
      h2.trans (mul_le_mul_of_nonneg_left (by linarith) hK0)
    have h5 : |(t - s) * weight β i - k t i| ≤ 1 / 2 := abs_sub_round _
    have h6 : |s * weight β i| ≤ W := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hs).trans ?_
      exact Finset.single_le_sum (f := fun i => |weight β i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    have h7 : |((c t i - k t i : ℤ) : ℝ)| ≤ (M : ℝ) := by
      have e : ((c t i - k t i : ℤ) : ℝ) = ((c t i : ℝ) - t * weight β i)
          + ((t - s) * weight β i - k t i) + s * weight β i := by push_cast; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le ((c t i : ℝ) - t * weight β i) ((t - s) * weight β i - k t i)
      have h8 := Int.le_ceil (K * (D + 1 + conjBound m β) + W + 1)
      rw [hM]
      linarith
    exact_mod_cast h7
  obtain ⟨ℓ, hℓ, hℓev⟩ := (Ultrafilter.eventually_exists_mem_iff
    (Finset.finite_toSet _)).1 hev
  refine ⟨ℓ, hℓ, ?_⟩
  have h1 : Tendsto (fun t => a t - t) U
      (𝓝 (∑ i, (ℓ i : ℝ) * β ^ (i : ℕ) - s)) := by
    have h2 : Tendsto (fun t => (∑ i, (ℓ i : ℝ) * β ^ (i : ℕ)) - s
        - ∑ i, ((t - s) * weight β i - k t i) * β ^ (i : ℕ)) U
        (𝓝 ((∑ i, (ℓ i : ℝ) * β ^ (i : ℕ)) - s - ∑ i : Fin (deg β), 0 * β ^ (i : ℕ))) :=
      tendsto_const_nhds.sub (tendsto_finsetSum _ fun i _ => (hk i).mul_const _)
    simp only [zero_mul, Finset.sum_const_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hℓev] with t ht
    have e1 : ∑ i, ((t - s) * weight β i) * β ^ (i : ℕ) = t - s := by
      simp only [mul_assoc]
      rw [← Finset.mul_sum, sum_weight hβ, mul_one]
    have e2 : a t = ∑ i, ((ℓ i : ℝ) + k t i) * β ^ (i : ℕ) := by
      refine (hc t).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [← ht]; push_cast; ring
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at e1 e2 ⊢
    rw [e2, e1]; ring
  have := tendsto_nhds_unique hlim h1
  linarith

/-- The error set of a minimal invariant set contains an interval. -/
lemma errors_contains_interval {m : ℕ} {β lam : ℝ} (hβ : IsPisot β) (hm : β ≤ m + 1)
    (hlam : 0 < lam) (hK : lam ∉ IntermediateField.adjoin ℚ {β}) {c : ℝ} (hc : 0 ≤ c)
    {M : Set (State β × State β)} (hM : Invariant m β lam M) :
    ∃ x ρ : ℝ, 0 < ρ ∧ ∀ y, |y - x| < ρ → y ∈ errors lam c M := by
  obtain ⟨Λ, hΛ⟩ := exists_box (m := m) hβ (c + lam + 1)
  let val : (Fin (deg β) → ℤ) → ℝ := fun ℓ => ∑ i, (ℓ i : ℝ) * β ^ (i : ℕ)
  let τ : (Fin (deg β) → ℤ) × (Fin (deg β) → ℤ) → ℝ := fun e => val e.1 + lam * val e.2
  have hcover : ∀ s ∈ Icc (0 : ℝ) 1, ∃ e ∈ Λ ×ˢ Λ, s - τ e ∈ errors lam c M := by
    intro s hs
    obtain ⟨p, hp, hp1, hp2⟩ := hM.exists_phase hβ hlam hK
      (subset_closure ⟨s, rfl⟩ : phase β s ∈ closure (range (phase β)))
      (subset_closure ⟨0, map_zero _⟩ : (0 : ℕ → Tor β) ∈ closure (range (phase β)))
    have hh := hM.1 hp
    obtain ⟨v, hv, hv0⟩ := exists_zero hβ.2.1 hm hh.2 0
    rw [zero_add] at hv
    obtain ⟨u, hu, hu0⟩ := exists_zero hβ.2.1 hm hh.1 (-c - lam * v - 1)
    have hlv : lam * v ≤ lam := mul_le_of_le_one_right hlam.le hv.2
    have hlv0 : 0 ≤ lam * v := mul_nonneg hlam.le hv.1
    have hu' : u ∈ Icc (-c - lam - 1) (-c) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨ℓ, hℓ, e1⟩ := hΛ p.1 hh.1 s u (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)
      (abs_le.2 ⟨by linarith [hu'.1], by linarith [hu'.2]⟩) hp1 hu0
    obtain ⟨ℓ', hℓ', e2⟩ := hΛ p.2 hh.2 0 v (by simp)
      (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩) (by rw [hp2, map_zero]) hv0
    rw [add_zero] at e2
    refine ⟨(ℓ, ℓ'), Finset.mem_product.2 ⟨hℓ, hℓ'⟩, ?_⟩
    have e : s - τ (ℓ, ℓ') = -u - lam * v := by
      simp only [τ, val]
      rw [← e1, ← e2]; ring
    rw [e]
    exact ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, (p, (u, v)), ⟨⟨hp, hu', hv⟩, hu0, hv0⟩, rfl⟩
  have hint : ∃ e ∈ Λ ×ˢ Λ, (interior ((fun s => s - τ e) ⁻¹' errors lam c M)).Nonempty := by
    by_contra h
    push Not at h
    have hd : Dense (⋂ e ∈ (↑(Λ ×ˢ Λ) : Set _), ((fun s => s - τ e) ⁻¹' errors lam c M)ᶜ) := by
      refine dense_biInter_of_isOpen (fun e _ => ?_) (Finset.countable_toSet _) (fun e he => ?_)
      · exact ((isClosed_errors hM).preimage (continuous_id.sub continuous_const)).isOpen_compl
      · exact interior_eq_empty_iff_dense_compl.1 (h e he)
    obtain ⟨s, hs, hs'⟩ := hd.inter_open_nonempty (Ioo (0 : ℝ) 1) isOpen_Ioo
      (nonempty_Ioo.2 zero_lt_one)
    obtain ⟨e, he, hmem⟩ := hcover s (Ioo_subset_Icc_self hs)
    exact mem_iInter₂.1 hs' e he hmem
  obtain ⟨e, _, x, hx⟩ := hint
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  refine ⟨x - τ e, ρ, hρ, fun y hy => ?_⟩
  have : y + τ e ∈ Metric.ball x ρ := by
    rw [Metric.mem_ball, Real.dist_eq]
    rwa [show y + τ e - x = y - (x - τ e) by ring]
  simpa using interior_subset (hball this)

/-- The scaled low digit sums become dense in `[0, m / (β - 1)]`. -/
lemma exists_low_close {m : ℕ} {β : ℝ} (hβ1 : 1 < β) (hm : β ≤ m + 1) (k : ℕ) {y : ℝ}
    (hy0 : 0 ≤ y) (hy : y ≤ m / (β - 1)) :
    ∃ p ∈ lowSums m β k, |p / β ^ k - y| ≤ m / (β - 1) / β ^ k := by
  set R : ℝ := m / (β - 1) with hR
  have hR1 : 1 ≤ R := by rw [hR, le_div_iff₀ (by linarith)]; linarith
  have hbk : (0 : ℝ) < β ^ k := pow_pos (by linarith) _
  have key : ∃ p ∈ lowSums m β k, |p - y * β ^ k| ≤ R := by
    have hY : y * β ^ k ≤ R * β ^ k := mul_le_mul_of_nonneg_right hy hbk.le
    by_cases h : y * β ^ k ≤ R * (β ^ k - 1)
    · obtain ⟨p, hp, h1, h2⟩ := lowSums_gap hβ1 hm k _ (mul_nonneg hy0 hbk.le) h
      exact ⟨p, hp, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · have htop : R * (β ^ k - 1) = ∑ i ∈ Finset.range k, (m : ℝ) * β ^ i := by
        rw [← Finset.mul_sum, geom_sum_eq hβ1.ne', hR]; ring
      refine ⟨_, ⟨fun _ => m, fun _ => le_rfl, htop⟩, abs_le.2 ?_⟩
      rw [not_le] at h
      constructor <;> linarith
  obtain ⟨p, hp, h⟩ := key
  refine ⟨p, hp, ?_⟩
  rw [show p / β ^ k - y = (p - y * β ^ k) / β ^ k by field_simp, abs_div, abs_of_pos hbk]
  exact div_le_div_of_nonneg_right h hbk.le

/-! ## The theorem -/

/-- **Gaps outside the field.** If `β ≤ m + 1` is Pisot and `lam > 0` is not in `ℚ(β)`, the
gaps of `X_m(β) + lam X_m(β)` tend to zero. -/
theorem gaps_tendsto_zero {m : ℕ} {β lam : ℝ} (hβ : IsPisot β) (hm : β ≤ m + 1)
    (hlam : 0 < lam) (hK : lam ∉ IntermediateField.adjoin ℚ {β}) :
    GapsTendToZero (sumSpectrum m β lam) := by
  have hβ1 : 1 < β := hβ.2.1
  have hβ0 : 0 < β := by linarith
  set R : ℝ := m / (β - 1) with hR
  have hR1 : 1 ≤ R := by rw [hR, le_div_iff₀ (by linarith)]; linarith
  set c : ℝ := ((1 + lam) * R - 1) / 2 with hc
  have hS1 : 1 + lam ≤ (1 + lam) * R := le_mul_of_one_le_right (by linarith) hR1
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  -- one number of low digits which hits every error set
  have hk : ∀ᶠ k : ℕ in atTop, ∀ M ∈ {M | Minimal (Invariant m β lam) M},
      ∃ p ∈ lowSums m β k, (p + lam * p) / β ^ k ∈ errors lam c M := by
    rw [(finite_minimal hβ hlam hK).eventually_all]
    intro M hM
    obtain ⟨x, ρ, hρ, hint⟩ := errors_contains_interval hβ hm hlam hK hc0 hM.1
    have hx : x ∈ errors lam c M := hint x (by simpa using hρ)
    have hx1 : c ≤ x := hx.1.1
    have hx2 : x ≤ c + 1 := hx.1.2
    have hx3 : x / (1 + lam) ≤ R := by
      rw [div_le_iff₀ (by linarith)]
      have : c + 1 ≤ (1 + lam) * R := by rw [hc]; linarith
      linarith
    have hsmall : ∀ᶠ k : ℕ in atTop, (1 + lam) * R / β ^ k < ρ :=
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hβ1)).eventually_lt_const hρ
    filter_upwards [hsmall] with k hk
    obtain ⟨p, hp, h⟩ := exists_low_close hβ1 hm k
      (div_nonneg (hc0.trans hx1) (by linarith)) hx3
    refine ⟨p, hp, hint _ (lt_of_le_of_lt ?_ hk)⟩
    have e : (p + lam * p) / β ^ k - x = (1 + lam) * (p / β ^ k - x / (1 + lam)) := by
      have : (1 : ℝ) + lam ≠ 0 := by linarith
      field_simp
    rw [e, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + lam), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (by linarith)
  obtain ⟨k, hk⟩ := hk.exists
  have hbk : (0 : ℝ) < β ^ k := pow_pos hβ0 _
  intro δ hδ
  by_contra hbad
  push Not at hbad
  -- limit pairs taken at large points `z` far from the sumset
  let B : ℝ → Set (ℝ × ℝ) := fun T =>
    {q | (∀ s ∈ sumSpectrum m β lam, δ ≤ |s - q.1|) ∧ T ≤ q.2 ∧ T ≤ (q.1 / β ^ k - q.2) / lam}
  let pair : ℝ × ℝ → State β × State β :=
    fun q => (point m β q.2, point m β ((q.1 / β ^ k - q.2) / lam))
  let E : Set (State β × State β) := ⋂ T : ℝ, closure (pair '' B T)
  have hsub : ∀ T, closure (pair '' B T)
      ⊆ closure (point m β '' Ici T) ×ˢ closure (point m β '' Ici T) := by
    intro T
    rw [← closure_prod_eq]
    refine closure_mono ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨q.2, hq.2.1, rfl⟩, ⟨_, hq.2.2, rfl⟩⟩
  have hBne : ∀ T, (B T).Nonempty := by
    intro T
    obtain ⟨z, hz, hfar⟩ := hbad (β ^ k * (T + lam * T))
    refine ⟨(z, T), hfar, le_rfl, ?_⟩
    have h1 : T + lam * T ≤ z / β ^ k := by
      rw [le_div_iff₀ hbk]; linarith
    change T ≤ (z / β ^ k - T) / lam
    rw [le_div_iff₀ hlam]; linarith
  have hE : Invariant m β lam E := by
    refine ⟨fun p hp => ?_, isClosed_iInter fun _ => isClosed_closure, ?_, fun s p hp => ?_⟩
    · exact ⟨mem_iInter.2 fun T => (hsub T (mem_iInter.1 hp T)).1,
        mem_iInter.2 fun T => (hsub T (mem_iInter.1 hp T)).2⟩
    · refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
        (fun T T' => ⟨max T T', ?_, ?_⟩) (fun T => ((hBne T).image _).closure)
        (fun T => ?_) (fun _ => isClosed_closure)
      · refine closure_mono (image_mono fun q hq => ?_)
        exact ⟨hq.1, (le_max_left _ _).trans hq.2.1, (le_max_left _ _).trans hq.2.2⟩
      · refine closure_mono (image_mono fun q hq => ?_)
        exact ⟨hq.1, (le_max_right _ _).trans hq.2.1, (le_max_right _ _).trans hq.2.2⟩
      · refine ((isCompact_box β).prod (isCompact_box β)).of_isClosed_subset isClosed_closure ?_
        refine closure_minimal ?_ ((isCompact_box β).isClosed.prod (isCompact_box β).isClosed)
        rintro _ ⟨q, _, rfl⟩
        exact ⟨point_mem_box _ _ _, point_mem_box _ _ _⟩
    · refine mem_iInter.2 fun T => ?_
      have h := mem_iInter.1 hp (T + |s| + |s / lam|)
      refine closure_mono ?_ (image_closure_subset_closure_image (continuous_act lam s)
        (mem_image_of_mem _ h))
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have e : (q.1 / β ^ k - (q.2 + s)) / lam = (q.1 / β ^ k - q.2) / lam + -s / lam := by ring
      have h1 := neg_abs_le s
      have h2 := le_abs_self (s / lam)
      have h3 := abs_nonneg s
      have h4 := abs_nonneg (s / lam)
      refine ⟨(q.1, q.2 + s), ⟨hq.1, ?_, ?_⟩, ?_⟩
      · change T ≤ q.2 + s
        linarith [hq.2.1]
      · change T ≤ (q.1 / β ^ k - (q.2 + s)) / lam
        rw [e, neg_div]
        linarith [hq.2.2]
      · simp only [pair, act, shift_point, e]
  obtain ⟨M, hME, hM⟩ := hE.exists_minimal
  obtain ⟨p, hp, _, ⟨w, ⟨hw, hw0, hw0'⟩, he⟩⟩ := hk M hM
  obtain ⟨⟨ω, η⟩, u, v⟩ := w
  simp only at he hw0 hw0'
  set ε : ℝ := min (1 / 2) (δ / (β ^ k * (1 + lam) + 1)) with hε
  have hden : 0 < β ^ k * (1 + lam) + 1 := by
    have := mul_pos hbk (show 0 < 1 + lam by linarith); linarith
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ hden)
  let V : Set (State β × State β) := {q | q.1.2 u < ε} ∩ {q | q.2.2 v < ε}
  have hV : IsOpen V :=
    (isOpen_lt ((continuous_apply u).comp (continuous_snd.comp continuous_fst))
      continuous_const).inter
    (isOpen_lt ((continuous_apply v).comp (continuous_snd.comp continuous_snd))
      continuous_const)
  have hmemV : (ω, η) ∈ V := by
    constructor
    · change ω.2 u < ε
      rw [hw0]; exact hε0
    · change η.2 v < ε
      rw [hw0']; exact hε0
  obtain ⟨_, hyV, q, hq, rfl⟩ := mem_closure_iff.1 (mem_iInter.1 (hME hw.1) 0) V hV hmemV
  have hclose : ∀ x t : ℝ, prof m β t x < ε → ∃ a ∈ digitSums m β, |a - t - x| < ε := by
    intro x t h
    have h' : Metric.infDist (x + t) (digitSums m β) < ε := by
      rcases min_lt_iff.1 h with h1 | h1
      · have := min_le_left (1 / 2 : ℝ) (δ / (β ^ k * (1 + lam) + 1))
        linarith
      · exact h1
    obtain ⟨a, ha, had⟩ := (Metric.infDist_lt_iff ⟨0, zero_mem_digitSums m β⟩).1 h'
    refine ⟨a, ha, ?_⟩
    rw [Real.dist_eq, abs_sub_comm] at had
    rwa [show a - t - x = a - (x + t) by ring]
  obtain ⟨a, ha, haε⟩ := hclose u _ hyV.1
  obtain ⟨b, hb, hbε⟩ := hclose v _ hyV.2
  have hfar := hq.1 _ ⟨_, low_add_high hp ha, _, low_add_high hp hb, rfl⟩
  have e : p + β ^ k * a + lam * (p + β ^ k * b) - q.1
      = β ^ k * ((a - q.2 - u) + lam * (b - (q.1 / β ^ k - q.2) / lam - v)) := by
    have h1 : p + lam * p = β ^ k * (-u - lam * v) := by
      rw [he]; field_simp
    have h2 : lam * ((q.1 / β ^ k - q.2) / lam) = q.1 / β ^ k - q.2 := by field_simp
    have h3 : β ^ k * (q.1 / β ^ k) = q.1 := by field_simp
    linear_combination h1 + β ^ k * h2 + h3
  have h4 : |p + β ^ k * a + lam * (p + β ^ k * b) - q.1| ≤ β ^ k * (1 + lam) * ε := by
    rw [e, abs_mul, abs_of_pos hbk, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hbk.le
    rw [abs_mul, abs_of_pos hlam, add_mul, one_mul]
    exact add_le_add haε.le (mul_le_mul_of_nonneg_left hbε.le hlam.le)
  have h5 : ε * (β ^ k * (1 + lam) + 1) ≤ δ :=
    (le_div_iff₀ hden).1 (min_le_right _ _)
  have h6 : ε * (β ^ k * (1 + lam) + 1) = β ^ k * (1 + lam) * ε + ε := by ring
  linarith

/-- **Separation inside the field.** If `β` is Pisot and `lam ∈ ℚ(β)`, distinct points of
`X_m(β) + lam X_m(β)` are uniformly separated. -/
theorem uniformlySeparated_of_mem {m : ℕ} {β lam : ℝ} (hβ : IsPisot β)
    (hK : lam ∈ IntermediateField.adjoin ℚ {β}) :
    UniformlySeparated (sumSpectrum m β lam) := by
  -- clear the denominator of `lam`
  obtain ⟨L, N, hN, hL⟩ : ∃ L : ℤ[X], ∃ N : ℕ, 0 < N ∧ (N : ℝ) * lam = aeval β L := by
    have h1 : lam ∈ Algebra.adjoin ℚ {β} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (isIntegralQ hβ).isAlgebraic]
      exact hK
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨P, hP⟩ := h1
    obtain ⟨b, hbm, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hbm
    have h2 : aeval β (IsLocalization.integerNormalization (nonZeroDivisors ℤ) P)
        = (b : ℝ) * lam := by
      rw [← aeval_map_algebraMap ℚ, hb, zsmul_eq_mul, map_mul, map_intCast]
      exact congrArg _ hP
    refine ⟨Int.sign b * IsLocalization.integerNormalization (nonZeroDivisors ℤ) P,
      b.natAbs, Int.natAbs_pos.2 hb0, ?_⟩
    have h3 : ((b.natAbs : ℕ) : ℝ) = ((Int.sign b : ℤ) : ℝ) * (b : ℝ) := by
      rw [← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
    rw [map_mul, h2, h3, mul_assoc]
    simp
  obtain ⟨K, hK0, hKv⟩ := exists_vandermonde hβ
  have hQ := conjBound_nonneg hβ m
  set W : ℝ := N + ∑ z ∈ conjs β, ((N : ℝ) + ‖aeval z L‖) * (2 * conjBound m β) with hW
  have hsum0 : ∀ z ∈ conjs β, 0 ≤ ((N : ℝ) + ‖aeval z L‖) * (2 * conjBound m β) :=
    fun z _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (by linarith)
  have hW0 : 0 ≤ W := add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg hsum0)
  set I : ℤ := ⌈K * W⌉ with hI
  let V : Finset ℝ := (Fintype.piFinset fun _ : Fin (deg β) => Finset.Icc (-I) I).image
    fun c : Fin (deg β) → ℤ => ∑ i, (c i : ℝ) * β ^ (i : ℕ)
  let P : Finset ℝ := insert (N : ℝ) ((V.filter fun v => v ≠ 0).image abs)
  have hPne : P.Nonempty := Finset.insert_nonempty _ _
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hPpos : 0 < P.min' hPne := by
    refine (Finset.lt_min'_iff _ _).2 fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hNr
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact abs_pos.2 (Finset.mem_filter.1 hv).2
  refine ⟨P.min' hPne / N, div_pos hPpos hNr, ?_⟩
  rintro s ⟨a, ha, b, hb, rfl⟩ s' ⟨a', ha', b', hb', rfl⟩ hne
  rw [div_le_iff₀ hNr]
  set d := a + lam * b - (a' + lam * b') with hd
  have habs : |d| * N = |(N : ℝ) * d| := by
    rw [abs_mul, abs_of_pos hNr, mul_comm]
  rw [habs]
  rcases le_or_gt 1 |d| with h1 | h1
  · refine (Finset.min'_le P (N : ℝ) (Finset.mem_insert_self _ _)).trans ?_
    rw [abs_mul, abs_of_pos hNr]
    exact le_mul_of_one_le_right hNr.le h1
  refine Finset.min'_le P _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
    (Finset.mem_filter.2 ⟨?_, mul_ne_zero hNr.ne' (sub_ne_zero.2 hne)⟩)))
  obtain ⟨n₁, d₁, hd₁, rfl⟩ := ha
  obtain ⟨n₂, d₂, hd₂, rfl⟩ := hb
  obtain ⟨n₃, d₃, hd₃, rfl⟩ := ha'
  obtain ⟨n₄, d₄, hd₄, rfl⟩ := hb'
  set H : ℤ[X] := C (N : ℤ) * (digitPoly n₁ d₁ - digitPoly n₃ d₃)
    + L * (digitPoly n₂ d₂ - digitPoly n₄ d₄) with hH
  have hHβ : aeval β H = (N : ℝ) * d := by
    simp only [hH, map_add, map_mul, map_sub, aeval_C, aeval_digitPoly, ← hL, hd]
    simp
    ring
  obtain ⟨c, hc⟩ := exists_coords hβ H
  have hself := sum_of_ev (hc _ (self_mem_conjs hβ))
  rw [hHβ] at hself
  refine Finset.mem_image.2 ⟨c, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_),
    hself⟩
  have hb : |(c i : ℝ)| ≤ K * W := by
    refine hKv (fun i => (c i : ℝ)) W hW0 (fun z hz => ?_) i
    rw [hc z hz]
    by_cases hzβ : z = (β : ℂ)
    · subst hzβ
      have : aeval (β : ℂ) H = ((aeval β H : ℝ) : ℂ) := aeval_algebraMap_apply ℂ β H
      rw [this, hHβ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hNr]
      refine (mul_le_of_le_one_right hNr.le h1.le).trans ?_
      exact le_add_of_nonneg_right (Finset.sum_nonneg hsum0)
    · have hdiff : ∀ (n n' : ℕ) (e e' : ℕ → ℕ), (∀ i, e i ≤ m) → (∀ i, e' i ≤ m) →
          ‖aeval z (digitPoly n e) - aeval z (digitPoly n' e')‖ ≤ 2 * conjBound m β := by
        intro n n' e e' he he'
        have := norm_digitPoly_conj hβ m (n := n) he hz hzβ
        have := norm_digitPoly_conj hβ m (n := n') he' hz hzβ
        refine (norm_sub_le _ _).trans ?_
        linarith
      have h2 : ‖aeval z H‖ ≤ ((N : ℝ) + ‖aeval z L‖) * (2 * conjBound m β) := by
        rw [hH, map_add, map_mul, map_mul, map_sub, map_sub, aeval_C, add_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          refine mul_le_mul (le_of_eq (by simp)) (hdiff _ _ _ _ hd₁ hd₃) (norm_nonneg _)
            hNr.le
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hdiff _ _ _ _ hd₂ hd₄) (norm_nonneg _)
      refine h2.trans ((Finset.single_le_sum
        (f := fun z => ((N : ℝ) + ‖aeval z L‖) * (2 * conjBound m β)) hsum0 hz).trans ?_)
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have : |(c i : ℝ)| ≤ (I : ℝ) := hb.trans (Int.le_ceil _)
  exact_mod_cast this

/-- **The dichotomy** for `X_m(β) + lam X_m(β)`. -/
theorem dichotomy {m : ℕ} {β lam : ℝ} (hβ : IsPisot β) (hm : β ≤ m + 1) (hlam : 0 < lam) :
    (lam ∉ IntermediateField.adjoin ℚ {β} → GapsTendToZero (sumSpectrum m β lam)) ∧
      (lam ∈ IntermediateField.adjoin ℚ {β} → UniformlySeparated (sumSpectrum m β lam)) :=
  ⟨gaps_tendsto_zero hβ hm hlam, uniformlySeparated_of_mem hβ⟩

/-! ## The increasing enumeration -/

lemma finite_sumSpectrum_le {m : ℕ} {β lam : ℝ} (hβ1 : 1 < β) (hlam : 0 < lam) (T : ℝ) :
    (sumSpectrum m β lam ∩ Iic T).Finite := by
  refine (((finite_digitSums_le (m := m) hβ1 T).prod
    (finite_digitSums_le (m := m) hβ1 (T / lam))).image fun p => p.1 + lam * p.2).subset ?_
  rintro y ⟨⟨a, ha, b, hb, rfl⟩, hT⟩
  have ha0 := digitSums_nonneg (by linarith) ha
  have hb0 := mul_nonneg hlam.le (digitSums_nonneg (by linarith) hb)
  have hT' : a + lam * b ≤ T := hT
  refine ⟨(a, b), ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩, rfl⟩
  · change a ≤ T
    linarith
  · change b ≤ T / lam
    rw [le_div_iff₀ hlam]; linarith

lemma exists_digitSums_gt {m : ℕ} {q : ℝ} (hm : 1 ≤ m) (hq : 1 < q) (T : ℝ) :
    ∃ x ∈ digitSums m q, T < x := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt T hq
  refine ⟨q ^ k, ⟨k + 1, fun i => if i = k then 1 else 0, fun i => ?_, ?_⟩, hk⟩
  · dsimp only; split <;> omega
  · rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      dsimp only
      rw [ite_eq_right (Finset.mem_range.1 hi).ne, Nat.cast_zero, zero_mul]]
    simp

/-- A locally finite unbounded set of nonnegative reals containing `0` whose gaps tend to zero
has an increasing enumeration with consecutive differences tending to zero. -/
lemma exists_enumeration {S : Set ℝ} (h0 : (0 : ℝ) ∈ S) (hpos : ∀ x ∈ S, 0 ≤ x)
    (hfin : ∀ T, (S ∩ Iic T).Finite) (hunb : ∀ T : ℝ, ∃ x ∈ S, T < x)
    (hgap : GapsTendToZero S) :
    ∃ e : ℕ → ℝ, StrictMono e ∧ range e = S ∧ Tendsto (fun n => e (n + 1) - e n) atTop (𝓝 0) := by
  have hnext : ∀ x : ℝ, ∃ y, y ∈ S ∧ x < y ∧ ∀ z ∈ S, x < z → y ≤ z := by
    intro x
    obtain ⟨y₀, hy₀, hxy⟩ := hunb x
    have hf : (S ∩ Ioc x y₀).Finite :=
      (hfin y₀).subset fun z hz => ⟨hz.1, hz.2.2⟩
    obtain ⟨y, hy, hmin⟩ := Set.exists_min_image _ id hf ⟨y₀, hy₀, hxy, le_rfl⟩
    refine ⟨y, hy.1, hy.2.1, fun z hz hxz => ?_⟩
    rcases le_or_gt z y₀ with h | h
    · exact hmin z ⟨hz, hxz, h⟩
    · exact hy.2.2.trans h.le
  choose next hmem hlt hmin using hnext
  let e : ℕ → ℝ := fun n => Nat.rec 0 (fun _ x => next x) n
  have hsucc : ∀ n, e (n + 1) = next (e n) := fun _ => rfl
  have heS : ∀ n, e n ∈ S := by
    intro n
    cases n with
    | zero => exact h0
    | succ n => exact hmem _
  have hmono : StrictMono e := strictMono_nat_of_lt_succ fun n => hlt _
  have hrange : range e = S := by
    refine Subset.antisymm (range_subset_iff.2 heS) fun s hs => ?_
    by_contra hns
    have hbelow : ∀ n, e n < s := by
      intro n
      induction n with
      | zero => exact lt_of_le_of_ne (hpos s hs) fun h => hns ⟨0, h⟩
      | succ n ih => exact lt_of_le_of_ne (hmin _ s hs ih) fun h => hns ⟨n + 1, h⟩
    exact Set.infinite_of_injective_forall_mem hmono.injective
      (fun n => (⟨heS n, (hbelow n).le⟩ : e n ∈ S ∩ Iic s)) (hfin s)
  have htop : Tendsto e atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hmono.monotone fun T => ?_
    obtain ⟨x, hx, hTx⟩ := hunb T
    obtain ⟨n, hn⟩ := hrange.symm ▸ hx
    exact ⟨n, hn ▸ hTx.le⟩
  refine ⟨e, hmono, hrange, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hgap (ε / 2) (by linarith)
  obtain ⟨n₀, hn₀⟩ := tendsto_atTop_atTop.1 htop N
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨s, hs, habs⟩ := hN (e n + ε / 2) (by linarith [hn₀ n hn])
  rw [abs_lt] at habs
  have h1 : e (n + 1) ≤ s := hmin _ s hs (by linarith)
  have h2 : e n < e (n + 1) := hmono (Nat.lt_succ_self n)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
  linarith

/-- The theorem outside the field, stated for the increasing enumeration. -/
theorem consecutive_gaps_tendsto_zero {m : ℕ} {β lam : ℝ} (hβ : IsPisot β) (hm : β ≤ m + 1)
    (hlam : 0 < lam) (hK : lam ∉ IntermediateField.adjoin ℚ {β}) :
    ∃ e : ℕ → ℝ, StrictMono e ∧ range e = sumSpectrum m β lam ∧
      Tendsto (fun n => e (n + 1) - e n) atTop (𝓝 0) := by
  have hβ1 : 1 < β := hβ.2.1
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  refine exists_enumeration ⟨0, zero_mem_digitSums _ _, 0, zero_mem_digitSums _ _, by simp⟩
    ?_ (finite_sumSpectrum_le hβ1 hlam) ?_ (gaps_tendsto_zero hβ hm hlam hK)
  · rintro y ⟨a, ha, b, hb, rfl⟩
    exact add_nonneg (digitSums_nonneg (by linarith) ha)
      (mul_nonneg hlam.le (digitSums_nonneg (by linarith) hb))
  · intro T
    obtain ⟨x, hx, hT⟩ := exists_digitSums_gt hm1 hβ1 T
    exact ⟨x, ⟨x, hx, 0, zero_mem_digitSums _ _, by simp⟩, hT⟩

/-! ## The corollary at square roots -/

lemma sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i
      = ∑ i ∈ Finset.range n, f (2 * i) + ∑ i ∈ Finset.range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Splitting even and odd powers. -/
lemma digitSums_eq_sumSpectrum_sq (m : ℕ) (q : ℝ) :
    digitSums m q = sumSpectrum m (q ^ 2) q := by
  have pad : ∀ (n k : ℕ) (d : ℕ → ℕ) (r : ℝ), n ≤ k →
      ∑ i ∈ Finset.range n, (d i : ℝ) * r ^ i
        = ∑ i ∈ Finset.range k, ((if i < n then d i else 0 : ℕ) : ℝ) * r ^ i := by
    intro n k d r h
    rw [← Finset.sum_subset (Finset.range_subset_range.2 h)]
    · exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.1 hi]
    · intro i _ hi
      simp [Finset.mem_range.not.1 hi]
  have split : ∀ (c : ℕ → ℕ) (n : ℕ), ∑ i ∈ Finset.range (2 * n), (c i : ℝ) * q ^ i
      = ∑ i ∈ Finset.range n, (c (2 * i) : ℝ) * (q ^ 2) ^ i
        + q * ∑ i ∈ Finset.range n, (c (2 * i + 1) : ℝ) * (q ^ 2) ^ i := by
    intro c n
    rw [sum_range_two_mul, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [pow_mul]
    · exact Finset.sum_congr rfl fun i _ => by rw [pow_succ, pow_mul]; ring
  ext x
  constructor
  · rintro ⟨n, d, hd, rfl⟩
    have he : ∀ i, (if i < n then d i else 0) ≤ m := fun i => by
      split <;> [exact hd _; exact Nat.zero_le _]
    rw [pad n (2 * n) d q (by omega), split]
    exact ⟨_, ⟨n, _, fun i => he _, rfl⟩, _, ⟨n, _, fun i => he _, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨n, d, hd, rfl⟩, b, ⟨k, d', hd', rfl⟩, rfl⟩
    rw [pad n (n + k) d _ (by omega), pad k (n + k) d' _ (by omega)]
    let c : ℕ → ℕ := fun i => if i % 2 = 0 then (if i / 2 < n then d (i / 2) else 0)
      else (if i / 2 < k then d' (i / 2) else 0)
    refine ⟨2 * (n + k), c, fun i => ?_, ?_⟩
    · dsimp only [c]
      split <;> split <;> first | exact hd _ | exact hd' _ | exact Nat.zero_le _
    · rw [split]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : 2 * i % 2 = 0 := by omega
        have h2 : 2 * i / 2 = i := by omega
        simp [c, h2]
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (2 * i + 1) % 2 = 1 := by omega
        have h2 : (2 * i + 1) / 2 = i := by omega
        simp [c, h2]

/-- Every root of the minimal polynomial of `q²` is the square of a conjugate of `q`, and a
conjugate with the same square as `q` is `q` when `q ∈ ℚ(q²)`. -/
lemma conj_of_sq {q : ℝ} (hq : IsIntegral ℚ q) :
    (∀ y : ℂ, aeval y (minpoly ℚ (q ^ 2)) = 0 →
        ∃ z : ℂ, z ^ 2 = y ∧ aeval z (minpoly ℚ q) = 0) ∧
      (∀ z : ℂ, aeval z (minpoly ℚ q) = 0 → aeval (z ^ 2) (minpoly ℚ (q ^ 2)) = 0) ∧
      (q ∈ IntermediateField.adjoin ℚ {q ^ 2} →
        ∀ z : ℂ, aeval z (minpoly ℚ q) = 0 → z ^ 2 = (q : ℂ) ^ 2 → z = q) := by
  have hq2 : IsIntegral ℚ (q ^ 2) := hq.pow 2
  set E := IntermediateField.adjoin ℚ {q} with hE
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hq
  set g : E := IntermediateField.AdjoinSimple.gen ℚ q with hg
  have hgq : (g : ℝ) = q := IntermediateField.AdjoinSimple.coe_gen ℚ q
  have hmin : ∀ x : E, minpoly ℚ x = minpoly ℚ (x : ℝ) := fun x =>
    (minpoly.algHom_eq E.val E.val.injective x).symm
  have hroot : ∀ (x : E) (y : ℂ), aeval y (minpoly ℚ (x : ℝ)) = 0 ↔ ∃ ψ : E →ₐ[ℚ] ℂ, ψ x = y := by
    intro x y
    have h := Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) (K := E) ℂ x
    rw [Set.ext_iff] at h
    rw [mem_range.symm.trans ((h y).trans (mem_rootSet_of_ne (minpoly.ne_zero
      (Algebra.IsIntegral.isIntegral x)))), hmin]
  have hg2 : ((g ^ 2 : E) : ℝ) = q ^ 2 := by simp [hgq]
  refine ⟨fun y hy => ?_, fun z hz => ?_, fun hmem z hz hsq => ?_⟩
  · rw [← hg2, hroot] at hy
    obtain ⟨ψ, hψ⟩ := hy
    refine ⟨ψ g, by rw [← map_pow]; exact hψ, ?_⟩
    rw [← hgq, hroot]
    exact ⟨ψ, rfl⟩
  · rw [← hgq, hroot] at hz
    obtain ⟨ψ, rfl⟩ := hz
    rw [← hg2, hroot]
    exact ⟨ψ, map_pow _ _ _⟩
  · rw [← hgq, hroot] at hz
    obtain ⟨ψ, rfl⟩ := hz
    have h1 : q ∈ Algebra.adjoin ℚ {q ^ 2} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hq2.isAlgebraic]
      exact hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨P, hP⟩ := h1
    have hP' : aeval (q ^ 2) P = q := hP
    have h2 : aeval (g ^ 2) P = g := by
      apply Subtype.val_injective
      change E.val (aeval (g ^ 2) P) = E.val g
      rw [← aeval_algHom_apply]
      change aeval ((g ^ 2 : E) : ℝ) P = (g : ℝ)
      rw [hg2, hgq, hP']
    have h3 : ψ (g ^ 2) = algebraMap ℝ ℂ (q ^ 2) := by
      rw [map_pow, hsq, map_pow]; rfl
    calc ψ g = ψ (aeval (g ^ 2) P) := by rw [h2]
      _ = aeval (ψ (g ^ 2)) P := (aeval_algHom_apply ψ _ _).symm
      _ = algebraMap ℝ ℂ (aeval (q ^ 2) P) := by rw [h3, aeval_algebraMap_apply]
      _ = q := by rw [hP']; rfl

/-- The square of a Pisot number is Pisot. -/
lemma IsPisot.sq {q : ℝ} (h : IsPisot q) : IsPisot (q ^ 2) := by
  have hq : IsIntegral ℚ q := h.1.tower_top
  refine ⟨h.1.pow 2, one_lt_pow₀ h.2.1 two_ne_zero, fun y hy hne => ?_⟩
  obtain ⟨z, rfl, hz⟩ := (conj_of_sq hq).1 y hy
  have hzq : z ≠ (q : ℂ) := fun e => hne (by rw [e]; push_cast; rfl)
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (h.2.2 z hz hzq) two_ne_zero

/-- If `q²` is Pisot and `q ∈ ℚ(q²)`, then `q` is Pisot. -/
lemma isPisot_of_sq_of_mem {q : ℝ} (hq1 : 1 < q) (h : IsPisot (q ^ 2))
    (hmem : q ∈ IntermediateField.adjoin ℚ {q ^ 2}) : IsPisot q := by
  have hint : IsIntegral ℤ q := IsIntegral.of_pow two_pos h.1
  have hq : IsIntegral ℚ q := hint.tower_top
  refine ⟨hint, hq1, fun z hz hne => ?_⟩
  by_contra hz1
  rw [not_lt] at hz1
  have h2 := (conj_of_sq hq).2.1 z hz
  have h3 : z ^ 2 = ((q ^ 2 : ℝ) : ℂ) := by
    by_contra h4
    have := h.2.2 _ h2 h4
    rw [norm_pow] at this
    exact absurd this (not_lt.2 (one_le_pow₀ hz1))
  exact hne ((conj_of_sq hq).2.2 hmem z hz (by rw [h3]; push_cast; rfl))

/-- **The square-Pisot case**, without any published input: the gaps of `X_m(q)` tend to zero
when `q` is not Pisot but `q² ≤ m + 1` is. -/
theorem gaps_tendsto_zero_of_sq_pisot {m : ℕ} {q : ℝ} (hq : 1 < q) (hqm : q ^ 2 ≤ m + 1)
    (h2 : IsPisot (q ^ 2)) (hnot : ¬ IsPisot q) : GapsTendToZero (digitSums m q) := by
  rw [digitSums_eq_sumSpectrum_sq]
  exact gaps_tendsto_zero h2 hqm (by linarith) fun hmem =>
    hnot (isPisot_of_sq_of_mem hq h2 hmem)

/-- At a Pisot base the gaps of `X_m(q)` do not tend to zero. -/
theorem not_gaps_tendsto_zero_of_pisot {m : ℕ} {q : ℝ} (h : IsPisot q) :
    ¬ GapsTendToZero (digitSums m q) := by
  intro hgap
  obtain ⟨δ, hδ, hsep⟩ := uniformlySeparated_of_mem (m := m) (lam := 1) h (one_mem _)
  have hsub : digitSums m q ⊆ sumSpectrum m q 1 := fun x hx =>
    ⟨x, hx, 0, zero_mem_digitSums _ _, by simp⟩
  obtain ⟨N, hN⟩ := hgap (δ / 4) (by linarith)
  obtain ⟨s, hs, h1⟩ := hN N le_rfl
  obtain ⟨t, ht, h2⟩ := hN (N + δ / 2) (by linarith)
  rw [abs_lt] at h1 h2
  have := hsep s (hsub hs) t (hsub ht) (by intro h; rw [h] at h1; linarith)
  rw [abs_sub_comm, abs_of_pos (by linarith)] at this
  linarith

lemma isPisot_natCast {n : ℕ} (hn : 1 < n) : IsPisot (n : ℝ) := by
  refine ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (n : ℤ)),
    Nat.one_lt_cast.2 hn, fun z hz hne => absurd ?_ hne⟩
  have h : minpoly ℚ (n : ℝ) = X - C (n : ℚ) := by
    rw [← minpoly.eq_X_sub_C ℝ (n : ℚ)]
    simp
  rw [h, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz
  simpa using hz

/-- The published input used in the corollary: Feng, J. Eur. Math. Soc. 18 (2016), Theorem 1.4,
in the case `q²` not Pisot. It is **not** proved here. -/
def FengInput (m : ℕ) : Prop :=
  ∀ q : ℝ, 1 < q → q < Real.sqrt (m + 1) → ¬ IsPisot (q ^ 2) →
    GapsTendToZero (digitSums m q)

/-- **Corollary**, conditional on Feng's theorem: for `1 < q ≤ √(m + 1)` the gaps of `X_m(q)`
tend to zero exactly when `q` is not Pisot. -/
theorem gaps_tendsto_zero_iff_of_feng {m : ℕ} (hm : 1 ≤ m) (hFeng : FengInput m) {q : ℝ}
    (hq : 1 < q) (hqm : q ≤ Real.sqrt (m + 1)) :
    GapsTendToZero (digitSums m q) ↔ ¬ IsPisot q := by
  refine ⟨fun hgap h => not_gaps_tendsto_zero_of_pisot h hgap, fun hnot => ?_⟩
  have hsq : q ^ 2 ≤ m + 1 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ q) hqm 2
    rwa [Real.sq_sqrt (by positivity)] at h
  by_cases h2 : IsPisot (q ^ 2)
  · exact gaps_tendsto_zero_of_sq_pisot hq hsq h2 hnot
  refine hFeng q hq (lt_of_le_of_ne hqm fun e => h2 ?_) h2
  have : q ^ 2 = ((m + 1 : ℕ) : ℝ) := by
    rw [e, Real.sq_sqrt (by positivity)]; push_cast; rfl
  rw [this]
  exact isPisot_natCast (by omega)

end KomornikSquarePisot
