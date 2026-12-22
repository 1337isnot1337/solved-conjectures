import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Cut, charge and variance bounds for rainbow cycles

The label bound assumes the four implications in `LabelCond`. The variance
bound is an inequality for real weights with no sign restriction on the parameter.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-! ## 1. Bipartite cut gap inequality (`PROOF.md` §1) -/

/-- For `σ, ρ ≥ 0` with `1/2 ≤ σ + ρ ≤ 1`, we have `(σ + ρ)/2 - σ * ρ ≥ 3/16`. -/
theorem bipartite_cut_gap_ineq {σ ρ : ℝ} (hlo : (1 : ℝ) / 2 ≤ σ + ρ) (hhi : σ + ρ ≤ 1) :
    (3 : ℝ) / 16 ≤ (σ + ρ) / 2 - σ * ρ := by
  have h1 : 4 * σ * ρ ≤ (σ + ρ) ^ 2 := by nlinarith [sq_nonneg (σ - ρ)]
  have h2 : (σ + ρ - 1 / 2) * (1 - (σ + ρ)) ≥ 0 := by nlinarith
  nlinarith

/-! ## 2. Charge inequalities (`PROOF.md` §5) -/

/-- Excess-edit measure `Δ(a, b) = 1/2 - max(a, b) + min(a, b)` for `0 ≤ a, b ≤ 1/2`. -/
noncomputable def chargeDelta (a b : ℝ) : ℝ :=
  (1 : ℝ) / 2 - max a b + min a b

lemma chargeDelta_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) : 0 ≤ chargeDelta a b := by
  unfold chargeDelta
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]; linarith
  · rw [max_eq_left h, min_eq_right h]; linarith

/-- Key charge inequality of `PROOF.md` §5: `4ab - a - b + 1/2 ≥ (1/2) Δ(a, b)`. -/
theorem charge_quadratic_ge_half_delta {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    (1 / 2 : ℝ) * chargeDelta a b ≤ 4 * a * b - a - b + 1 / 2 := by
  unfold chargeDelta
  rcases le_total b a with h | h
  · rw [max_eq_left h, min_eq_right h]
    -- Affine in `b` on `[0, a]`: at `b = 0` value is `1/4 - a/2 ≥ 0`, at `b = a` value is `4(a - 1/4)^2 ≥ 0`.
    have h0 : 0 ≤ (1 / 2 - a) * (a - b) := by nlinarith
    have h1 : 0 ≤ (4 * a - 1) ^ 2 * b := by positivity
    nlinarith [sq_nonneg (2 * a - 1 / 2), mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr h),
               mul_nonneg hb0 (sub_nonneg.mpr h)]
  · rw [max_eq_right h, min_eq_left h]
    nlinarith [sq_nonneg (2 * b - 1 / 2), mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr h),
               mul_nonneg ha0 (sub_nonneg.mpr h)]

/-- `|1/2 - a - b| ≤ Δ(a, b)` for `0 ≤ a, b ≤ 1/2` (`PROOF.md` §5). -/
theorem abs_half_sub_add_le_chargeDelta {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    |1 / 2 - a - b| ≤ chargeDelta a b := by
  unfold chargeDelta
  rw [abs_le]
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]; constructor <;> linarith
  · rw [max_eq_left h, min_eq_right h]; constructor <;> linarith

/-- Weak-side charge identity (`PROOF.md` §5): `1/2 - b - b(1 - 2b) = 2(1/2 - b)²`. -/
theorem weak_charge_identity (b : ℝ) :
    1 / 2 - b - b * (1 - 2 * b) = 2 * (1 / 2 - b) ^ 2 := by ring

/-! ## 3. Degree-variance reweighting bound (`PROOF.md` §2) -/

/-- Reweighting vertices by `w_i = (1 + lam z_i) / n` (where `z_i = d_i/n - 2q`, `∑ z_i = 0`,
`V = (∑ z_i²) / n`) gives a lower bound on the edge weight `Q = ∑_{ij ∈ E} w_i w_j` of
`q + (lam - lam²/2) V` for every real `lam`. -/
theorem variance_reweight_bound {V_t : Type*} [Fintype V_t] (H : SimpleGraph V_t)
    (hn : 0 < Fintype.card V_t) (lam : ℝ) :
    let n : ℝ := Fintype.card V_t
    let q : ℝ := (H.edgeFinset.card : ℝ) / n ^ 2
    let z : V_t → ℝ := fun i => (H.degree i : ℝ) / n - 2 * q
    let Vvar : ℝ := (∑ i : V_t, (z i) ^ 2) / n
    let w : V_t → ℝ := fun i => (1 + lam * z i) / n
    q + (lam - lam ^ 2 / 2) * Vvar ≤
      (1 / 2 : ℝ) * ∑ i : V_t, ∑ j ∈ H.neighborFinset i, w i * w j := by
  intro n q z Vvar w
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  -- Handshaking lemma: ∑ d(i) = 2 |E(H)|
  have hshake : (∑ i : V_t, (H.degree i : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  -- Mean zero: ∑ z_i = 0
  have hsum_z : ∑ i : V_t, z i = 0 := by
    simp only [z, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hshake, q]
    field_simp
    ring
  -- Linear term: ∑_i z_i d_i / n = ∑_i z_i^2 = n * Vvar
  have hlin : ∑ i : V_t, z i * ((H.degree i : ℝ) / n) = n * Vvar := by
    have h1 : ∀ i : V_t, z i * ((H.degree i : ℝ) / n) = (z i) ^ 2 + 2 * q * z i := by
      intro i; dsimp only [z]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_z, mul_zero, add_zero]
    dsimp only [Vvar]
    field_simp
  -- Quadratic term bound: |∑_{i~j} z_i z_j| ≤ (∑ |z_i|)² ≤ n ∑ z_i² = n² Vvar
  have hquad : -(n ^ 2 * Vvar) ≤ ∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j := by
    have hcs : (∑ i : V_t, |z i|) ^ 2 ≤ n * ∑ i : V_t, (z i) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V_t)) (f := fun i => |z i|)
      simpa [sq_abs, n] using h
    have habs : |∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j| ≤ (∑ i : V_t, |z i|) ^ 2 := by
      calc
        |∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j|
            ≤ ∑ i : V_t, |∑ j ∈ H.neighborFinset i, z i * z j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : V_t, ∑ j ∈ H.neighborFinset i, |z i * z j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : V_t, ∑ j : V_t, |z i| * |z j| := by
            apply Finset.sum_le_sum; intro i _
            simp_rw [abs_mul]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (∑ i : V_t, |z i|) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
    have hV : n * ∑ i : V_t, (z i) ^ 2 = n ^ 2 * Vvar := by
      dsimp only [Vvar]; field_simp
    linarith [(abs_le.mp habs).1]
  -- Expand the ordered edge weight sum
  have hexp :
      ∑ i : V_t, ∑ j ∈ H.neighborFinset i, w i * w j =
      (2 * (H.edgeFinset.card : ℝ)
        + 2 * lam * (∑ i : V_t, z i * (H.degree i : ℝ))
        + lam ^ 2 * (∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j)) / n ^ 2 := by
    have hsym : ∑ i : V_t, ∑ j ∈ H.neighborFinset i, z j =
        ∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i := by
      have h1 : ∀ f : V_t → V_t → ℝ,
          ∑ i : V_t, ∑ j ∈ H.neighborFinset i, f i j =
          ∑ i : V_t, ∑ j ∈ H.neighborFinset i, f j i := by
        intro f
        simp_rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        simp [SimpleGraph.adj_comm]
      exact (h1 (fun i j => z i)).symm
    have hdeg_sum : ∀ f : V_t → ℝ,
        ∑ i : V_t, ∑ _j ∈ H.neighborFinset i, f i = ∑ i : V_t, f i * (H.degree i : ℝ) := by
      intro f
      congr 1; ext i
      simp [SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
    calc
      ∑ i : V_t, ∑ j ∈ H.neighborFinset i, w i * w j
          = (∑ i : V_t, ∑ j ∈ H.neighborFinset i,
              (1 + lam * z i + lam * z j + lam ^ 2 * (z i * z j))) / n ^ 2 := by
            simp only [w, div_mul_div_comm, ← sq, ← Finset.sum_div]
            congr 1
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            ring
      _ = ((∑ i : V_t, ∑ _j ∈ H.neighborFinset i, (1 : ℝ))
            + lam * (∑ i : V_t, ∑ _j ∈ H.neighborFinset i, z i)
            + lam * (∑ i : V_t, ∑ j ∈ H.neighborFinset i, z j)
            + lam ^ 2 * (∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j)) / n ^ 2 := by
            congr 1
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (2 * (H.edgeFinset.card : ℝ)
            + 2 * lam * (∑ i : V_t, z i * (H.degree i : ℝ))
            + lam ^ 2 * (∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j)) / n ^ 2 := by
            rw [hsym, hdeg_sum (fun _ => (1 : ℝ)), hdeg_sum z]
            simp only [one_mul, hshake]
            ring
  rw [hexp]
  have hlin' : ∑ i : V_t, z i * (H.degree i : ℝ) = n ^ 2 * Vvar := by
    have : ∑ i : V_t, z i * (H.degree i : ℝ) = n * ∑ i : V_t, z i * ((H.degree i : ℝ) / n) := by
      rw [Finset.mul_sum]
      congr 1; ext i; field_simp
    rw [this, hlin]; ring
  rw [hlin']
  have hmul : lam ^ 2 * (-(n ^ 2 * Vvar)) ≤ lam ^ 2 * ∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j :=
    mul_le_mul_of_nonneg_left hquad (sq_nonneg lam)
  have hpos2 : 0 < n ^ 2 := sq_pos_of_pos hn_pos
  rw [show q = (H.edgeFinset.card : ℝ) / n ^ 2 from rfl]
  -- Direct linear arithmetic after clearing n^2
  have hstep : 2 * (H.edgeFinset.card : ℝ) + 2 * lam * (n ^ 2 * Vvar) - lam ^ 2 * (n ^ 2 * Vvar) ≤
      2 * (H.edgeFinset.card : ℝ) + 2 * lam * (n ^ 2 * Vvar) +
      lam ^ 2 * ∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j := by linarith
  have hdiv : (2 * (H.edgeFinset.card : ℝ) + 2 * lam * (n ^ 2 * Vvar) - lam ^ 2 * (n ^ 2 * Vvar)) / n ^ 2 ≤
      (2 * (H.edgeFinset.card : ℝ) + 2 * lam * (n ^ 2 * Vvar) +
      lam ^ 2 * ∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j) / n ^ 2 :=
    div_le_div_of_nonneg_right hstep (le_of_lt hpos2)
  have heq : (1 / 2 : ℝ) * ((2 * (H.edgeFinset.card : ℝ) + 2 * lam * (n ^ 2 * Vvar) -
      lam ^ 2 * (n ^ 2 * Vvar)) / n ^ 2) = (H.edgeFinset.card : ℝ) / n ^ 2 + (lam - lam ^ 2 / 2) * Vvar := by
    field_simp; ring
  linarith

/-! ## 4. Four-label-set bound (`EXACT.md` §4, implication (5)) -/

/-- The oriented cycle implication (5) from `EXACT.md` §4:
whenever a label `x` appears in both `A` and `B`, the two opposite sets `A'` and `B'`
are subsets of `{x}`. -/
def LabelCond {α : Type*} (Sa Sa' Sb Sb' : Finset α) : Prop :=
  (∀ x, x ∈ Sa → x ∈ Sb → Sa' ∪ Sb' ⊆ {x}) ∧
  (∀ x, x ∈ Sa → x ∈ Sb' → Sa' ∪ Sb ⊆ {x}) ∧
  (∀ x, x ∈ Sa' → x ∈ Sb → Sa ∪ Sb' ⊆ {x}) ∧
  (∀ x, x ∈ Sa' → x ∈ Sb' → Sa ∪ Sb ⊆ {x})

/-- `EXACT.md` §4: Under implication (5), four subsets of a `u`-element set `U` have total
cardinality at most `2u + max(0, 3 - u)` (in `ℕ`: `2 * U.card + (3 - U.card)`). -/
theorem label_four_set_bound {α : Type*} {U Sa Sa' Sb Sb' : Finset α}
    (hSa : Sa ⊆ U) (hSa' : Sa' ⊆ U) (hSb : Sb ⊆ U) (hSb' : Sb' ⊆ U)
    (hcond : LabelCond Sa Sa' Sb Sb') :
    Sa.card + Sa'.card + Sb.card + Sb'.card ≤ 2 * U.card + (3 - U.card) := by
  have hpair : ∀ {X Y X' Y' : Finset α},
      X ⊆ U → Y ⊆ U → X' ⊆ U → Y' ⊆ U →
      (∀ x, x ∈ X → x ∈ Y → X' ∪ Y' ⊆ {x}) →
      (X.card + Y.card ≥ U.card + 2 → X'.card + Y'.card = 0) ∧
      (X.card + Y.card = U.card + 1 → X'.card + Y'.card ≤ 2) := by
    intro X Y X' Y' hX hY _ _ himp
    have hinter : X.card + Y.card ≤ U.card + (X ∩ Y).card := by
      have := Finset.card_union_add_card_inter X Y
      have hu : (X ∪ Y).card ≤ U.card := Finset.card_le_card (Finset.union_subset hX hY)
      omega
    constructor
    · intro hge
      have h2 : 2 ≤ (X ∩ Y).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (X ∩ Y).card)
      rw [Finset.mem_inter] at hx hy
      have subx := himp x hx.1 hx.2
      have suby := himp y hy.1 hy.2
      have hEmpty : X' ∪ Y' = ∅ := by
        ext z
        simp only [Finset.notMem_empty, iff_false]
        intro hz
        have hzx : z = x := Finset.mem_singleton.mp (subx hz)
        have hzy : z = y := Finset.mem_singleton.mp (suby hz)
        exact hxy (hzx.symm.trans hzy)
      have hX' : X' = ∅ := Finset.subset_empty.mp (hEmpty ▸ Finset.subset_union_left)
      have hY' : Y' = ∅ := Finset.subset_empty.mp (hEmpty ▸ Finset.subset_union_right)
      simp [hX', hY']
    · intro heq
      have h1 : 1 ≤ (X ∩ Y).card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (X ∩ Y).card)
      rw [Finset.mem_inter] at hx
      have subx := himp x hx.1 hx.2
      have hX' : X'.card ≤ 1 :=
        (Finset.card_le_card (Finset.subset_union_left.trans subx)).trans (by simp)
      have hY' : Y'.card ≤ 1 :=
        (Finset.card_le_card (Finset.subset_union_right.trans subx)).trans (by simp)
      omega
  have hp1 := hpair hSa hSb hSa' hSb' hcond.1
  have hp2 := hpair hSa' hSb' hSa hSb hcond.2.2.2
  have hca : Sa.card ≤ U.card := Finset.card_le_card hSa
  have hcb : Sb.card ≤ U.card := Finset.card_le_card hSb
  have hca' : Sa'.card ≤ U.card := Finset.card_le_card hSa'
  have hcb' : Sb'.card ≤ U.card := Finset.card_le_card hSb'
  by_cases h1 : Sa.card + Sb.card ≥ U.card + 2
  · have := hp1.1 h1; omega
  · by_cases h2 : Sa'.card + Sb'.card ≥ U.card + 2
    · have := hp2.1 h2; omega
    · by_cases h3 : Sa.card + Sb.card = U.card + 1
      · have := hp1.2 h3; omega
      · by_cases h4 : Sa'.card + Sb'.card = U.card + 1
        · have := hp2.2 h4; omega
        · omega

end RainbowSevenCycle
