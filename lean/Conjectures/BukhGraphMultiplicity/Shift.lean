import Conjectures.BukhGraphMultiplicity.Trace
import Conjectures.BukhGraphMultiplicity.Rate
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Negation, integer translation and graph complements
-/

namespace BukhGraphMultiplicity

open Matrix Finset Polynomial

variable {μ : ℝ}

theorem aeval_minpoly_neg {B : Type*} [CommRing B] [Algebra ℚ B] (μ : ℝ) (z : B) :
    aeval z (minpoly ℚ (-μ)) = 0 ↔ aeval (-z) (minpoly ℚ μ) = 0 := by
  rw [minpoly.neg, map_mul, aeval_comp]
  simp only [map_pow, map_neg, map_one, aeval_X]
  exact (((isUnit_one (M := B)).neg.pow _).mul_right_eq_zero)

theorem aeval_minpoly_add {B : Type*} [CommRing B] [Algebra ℚ B] (μ : ℝ) (c : ℤ) (z : B) :
    aeval z (minpoly ℚ (μ + c)) = 0 ↔ aeval (z - c) (minpoly ℚ μ) = 0 := by
  have h : (c : ℝ) = algebraMap ℚ ℝ (c : ℚ) := by simp
  rw [h, minpoly.add_algebraMap, aeval_comp]
  simp

theorem deg_neg (μ : ℝ) : deg (-μ) = deg μ := by
  by_cases h : minpoly ℚ μ = 0
  · rw [deg, deg, minpoly.neg, h]; simp
  rw [deg, minpoly.neg, natDegree_mul', natDegree_comp]
  · simp [deg]
  · have h1 : (-1 : ℚ[X]) ^ (minpoly ℚ μ).natDegree =
        C ((-1 : ℚ) ^ (minpoly ℚ μ).natDegree) := by simp
    rw [h1, leadingCoeff_C, leadingCoeff_comp (by simp)]
    simp [h]

theorem deg_add_int (μ : ℝ) (c : ℤ) : deg (μ + c) = deg μ := by
  have h : (c : ℝ) = algebraMap ℚ ℝ (c : ℚ) := by simp
  rw [deg, h, minpoly.add_algebraMap, natDegree_comp, natDegree_X_sub_C, mul_one, deg]

theorem TotallyRealInt.neg (h : TotallyRealInt μ) : TotallyRealInt (-μ) := by
  refine ⟨h.1.neg, fun z hz => ?_⟩
  simpa using h.2 _ ((aeval_minpoly_neg μ z).1 hz)

theorem TotallyRealInt.add_int (h : TotallyRealInt μ) (c : ℤ) : TotallyRealInt (μ + c) := by
  refine ⟨h.1.add (isIntegral_algebraMap (R := ℤ) (x := c)), fun z hz => ?_⟩
  simpa using h.2 _ ((aeval_minpoly_add μ c z).1 hz)

theorem conjTrace_eq_sum {ν : ℝ} (hν : IsIntegral ℚ ν) {k : ℕ} (s : Fin k → ℝ)
    (hs : Function.Injective s) (h : ∀ z : ℝ, aeval z (minpoly ℚ ν) = 0 ↔ ∃ j, s j = z) :
    conjTrace ν = ∑ j, s j := by
  have hsep : (minpoly ℚ ν).Separable := (minpoly.irreducible hν).separable
  have h1 : (minpoly ℚ ν).aroots ℝ = univ.val.map s := by
    refine (Multiset.Nodup.ext (nodup_roots hsep.map)
      ((Multiset.nodup_map_iff_of_injective hs).2 univ.nodup)).2 fun z => ?_
    rw [mem_aroots, h, Multiset.mem_map]
    simp only [Finset.mem_val, mem_univ, true_and, ne_eq, minpoly.ne_zero hν,
      not_false_eq_true]
  rw [conjTrace, h1]; rfl

theorem conjTrace_neg (h : TotallyRealInt μ) : conjTrace (-μ) = -conjTrace μ := by
  obtain ⟨e, r, hr⟩ := h.exists_conj
  rw [hr.conjTrace_eq, conjTrace_eq_sum h.neg.isIntegral_rat (fun j => -r j)
    (neg_injective.comp hr.mono.injective) fun z => ?_, Finset.sum_neg_distrib]
  rw [aeval_minpoly_neg, hr.iff]
  exact exists_congr fun j => by constructor <;> intro h <;> linarith

theorem conjTrace_add_int (h : TotallyRealInt μ) (c : ℤ) :
    conjTrace (μ + c) = conjTrace μ + deg μ * c := by
  obtain ⟨e, r, hr⟩ := h.exists_conj
  rw [hr.conjTrace_eq, conjTrace_eq_sum (h.add_int c).isIntegral_rat (fun j => r j + c)
    ((add_left_injective _).comp hr.mono.injective) fun z => ?_, Finset.sum_add_distrib, hr.deg_eq]
  · simp
  · rw [aeval_minpoly_add, hr.iff]
    exact exists_congr fun j => by constructor <;> intro h <;> linarith

/-- The number whose multiplicity corresponds to that of `μ` under complementation. -/
theorem compl_eq (μ : ℝ) : -1 - μ = -(μ + (1 : ℤ)) := by push_cast; ring

theorem TotallyRealInt.compl (h : TotallyRealInt μ) : TotallyRealInt (-1 - μ) := by
  rw [compl_eq]; exact (h.add_int 1).neg

theorem deg_compl (μ : ℝ) : deg (-1 - μ) = deg μ := by rw [compl_eq, deg_neg, deg_add_int]

theorem conjTrace_compl (h : TotallyRealInt μ) :
    conjTrace (-1 - μ) = -deg μ - conjTrace μ := by
  rw [compl_eq, conjTrace_neg (h.add_int 1), conjTrace_add_int h]; push_cast; ring

/-- Complementation loses at most one dimension. -/
theorem graphMult_le_compl {n : ℕ} (G : SimpleGraph (Fin n)) (μ : ℝ) :
    graphMult G μ ≤ graphMult Gᶜ (-1 - μ) + 1 := by
  classical
  let E := Module.End.eigenspace (toLin' (G.adjMatrix ℝ)) μ
  let ℓ : E →ₗ[ℝ] ℝ := (∑ i, LinearMap.proj i) ∘ₗ E.subtype
  have hℓ : ∀ x : E, ℓ x = ∑ i, x.1 i := fun x => by simp [ℓ]
  have h1 : graphMult G μ ≤ Module.finrank ℝ (LinearMap.ker ℓ) + 1 := by
    rw [graphMult_def]
    change Module.finrank ℝ E ≤ _
    rw [← LinearMap.finrank_range_add_finrank_ker ℓ, add_comm]
    gcongr
    simpa using Submodule.finrank_le (LinearMap.range ℓ)
  refine h1.trans (Nat.add_le_add_right ?_ 1)
  rw [graphMult_def]
  let L : LinearMap.ker ℓ →ₗ[ℝ] (Fin n → ℝ) := E.subtype ∘ₗ (LinearMap.ker ℓ).subtype
  refine le_mult_of_injective (V := LinearMap.ker ℓ) L
    (Subtype.val_injective.comp Subtype.val_injective) fun x => ?_
  have hx0 : ∑ i, x.1.1 i = 0 := by rw [← hℓ]; exact LinearMap.mem_ker.1 x.2
  have hx := mem_eigenspace.1 x.1.2
  funext i
  have hi := congrFun hx i
  change ∑ j, Gᶜ.adjMatrix ℝ i j * x.1.1 j = (-1 - μ) * x.1.1 i
  change ∑ j, G.adjMatrix ℝ i j * x.1.1 j = μ * x.1.1 i at hi
  have hc : ∀ j, Gᶜ.adjMatrix ℝ i j * x.1.1 j =
      x.1.1 j - (if i = j then x.1.1 j else 0) - G.adjMatrix ℝ i j * x.1.1 j := fun j => by
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases ha : G.Adj i j <;> simp [hij, ha]
  simp only [hc, Finset.sum_sub_distrib, hx0, hi]
  simp; ring

theorem Es_le_compl (n : ℕ) (μ : ℝ) : Es n μ ≤ Es n (-1 - μ) + 1 := by
  refine Es_le fun G => (graphMult_le_compl G μ).trans (Nat.add_le_add_right ?_ 1)
  simpa using graphMult_le_Es Gᶜ (-1 - μ)

/-! ### The deficit -/

/-- The deficit `D_μ(n) = n / d - E_s(n, μ)`. -/
noncomputable def deficit (μ : ℝ) (n : ℕ) : ℝ := n / deg μ - Es n μ

theorem deficit_nonneg (h : TotallyRealInt μ) (n : ℕ) : 0 ≤ deficit μ n :=
  sub_nonneg.2 (Es_le_div h n)

theorem deficit_compl_le (μ : ℝ) (n : ℕ) : deficit (-1 - μ) n ≤ deficit μ n + 1 := by
  have : (Es n μ : ℝ) ≤ Es n (-1 - μ) + 1 := by exact_mod_cast Es_le_compl n μ
  rw [deficit, deficit, deg_compl]; linarith

theorem deficit_le_compl (μ : ℝ) (n : ℕ) : deficit μ n ≤ deficit (-1 - μ) n + 1 := by
  have := deficit_compl_le (-1 - μ) n
  rwa [show -1 - (-1 - μ) = μ by ring] at this

/-- **The square-root gap for positive trace.** -/
theorem deficit_lower_of_pos (h : TotallyRealInt μ) (hT : 0 < conjTrace μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * √n ≤ deficit μ n := by
  obtain ⟨e, r, hr⟩ := h.exists_conj
  have hd := h.deg_pos
  set d := deg μ
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set T := conjTrace μ
  set M := ((1 + ∑ j, |r j|) * ∑ j, |r j|) ^ 2
  have hM : 0 ≤ M := sq_nonneg _
  set c' := T / (d * (8 * M + 1)) with hc'
  have hc'0 : 0 < c' := by positivity
  refine ⟨min c' (1 / 2) / d, by positivity, fun n => ?_⟩
  obtain ⟨G, hG⟩ := exists_graph_Es n μ
  have hin := hr.trace_ineq hT G
  have hle := deg_mul_Es_le h.isIntegral_rat n
  rw [hG] at hin
  set m := Es n μ
  set s := n - d * m with hs
  have hsR : (s : ℝ) = n - d * m := by rw [hs, Nat.cast_sub hle]; push_cast; ring
  have hdef : deficit μ n = s / d := by
    change (n : ℝ) / d - m = s / d
    rw [hsR]; field_simp
  rw [hdef, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hdR]
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · simp [h0]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  have hsqrt : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  rcases lt_or_ge (2 * (d * m)) n with hsmall | hbig
  · have h1 : (2 * (d * m) : ℝ) < n := by exact_mod_cast hsmall
    have h2 : √(n : ℝ) ≤ n := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    calc min c' (1 / 2) * √(n : ℝ) ≤ 1 / 2 * n := by gcongr; exact min_le_right _ _
      _ ≤ s := by rw [hsR]; linarith
  · have h1 : (n : ℝ) ≤ 2 * (d * m) := by exact_mod_cast hbig
    have hm0 : (0 : ℝ) < m := by
      by_contra hcon
      have : (m : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
      rw [this] at h1; linarith
    have hpos : 0 < ((m : ℝ) * T) ^ 2 := by positivity
    have hs1 : (1 : ℝ) ≤ s := by
      by_contra hcon
      have : s = 0 := by
        have : s < 1 := by exact_mod_cast not_le.1 hcon
        omega
      refine absurd hpos (not_lt.2 (hin.trans (le_of_eq ?_)))
      rw [this]; simp
    have h2 : ((m : ℝ) * T) ^ 2 ≤ 2 * s ^ 2 * (M * n) := by
      refine hin.trans ?_
      gcongr
      nlinarith
    have h3 : (n * T) ^ 2 ≤ 8 * d ^ 2 * s ^ 2 * M * n := by
      have h4 : (n * T) ^ 2 ≤ (2 * (d * m) * T) ^ 2 := by gcongr
      calc (n * T) ^ 2 ≤ (2 * (d * m) * T) ^ 2 := h4
        _ = 4 * d ^ 2 * (m * T) ^ 2 := by ring
        _ ≤ 4 * d ^ 2 * (2 * s ^ 2 * (M * n)) := by gcongr
        _ = _ := by ring
    have h5 : n * T ^ 2 ≤ 8 * d ^ 2 * s ^ 2 * M := by
      have : (0 : ℝ) < n := by linarith
      refine le_of_mul_le_mul_right ?_ this
      calc n * T ^ 2 * n = (n * T) ^ 2 := by ring
        _ ≤ _ := h3
    have h6 : (c' * √(n : ℝ)) ^ 2 ≤ (s : ℝ) ^ 2 := by
      rw [mul_pow, hsq, hc', div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h7 : 8 * M ≤ (8 * M + 1) ^ 2 := by nlinarith
      calc T ^ 2 * n = n * T ^ 2 := mul_comm _ _
        _ ≤ 8 * d ^ 2 * s ^ 2 * M := h5
        _ = d ^ 2 * s ^ 2 * (8 * M) := by ring
        _ ≤ d ^ 2 * s ^ 2 * (8 * M + 1) ^ 2 := by gcongr
        _ = s ^ 2 * (d * (8 * M + 1)) ^ 2 := by ring
    calc min c' (1 / 2) * √(n : ℝ) ≤ c' * √(n : ℝ) := by gcongr; exact min_le_left _ _
      _ ≤ s := le_of_sq_le_sq h6 (by positivity)

/-- **Theorem 2 of the deficit note, lower bound.** -/
theorem deficit_lower_sqrt (h : TotallyRealInt μ)
    (hT : 0 < conjTrace μ ∨ conjTrace μ < -deg μ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → c * √n ≤ deficit μ n := by
  rcases hT with hT | hT
  · obtain ⟨c, hc, hcn⟩ := deficit_lower_of_pos h hT
    exact ⟨c, hc, 0, fun n _ => hcn n⟩
  · obtain ⟨c, hc, hcn⟩ := deficit_lower_of_pos h.compl (by rw [conjTrace_compl h]; linarith)
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((2 / c) ^ 2)
    refine ⟨c / 2, by positivity, n₀, fun n hn => ?_⟩
    have h1 := (hcn n).trans (deficit_compl_le μ n)
    have h2 : 2 / c ≤ √(n : ℝ) :=
      Real.le_sqrt_of_sq_le (hn₀.trans (by exact_mod_cast hn))
    rw [div_le_iff₀ hc] at h2
    linarith

end BukhGraphMultiplicity
