import Conjectures.L1SumsPackingConstant.HilbertSum
import Conjectures.L1SumsPackingConstant.TwoCopies
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Packing and covering constants of sums with `ℓ₁`

For a normed space `X`, `gamma X` is the infimum of all `r > 0` such that some 2-separated subset
of `X` is `r`-dense, and `gammaStar X` is the same infimum over additive subgroups. Both are
defined in `L1SumsPackingConstant.Basic`, with values in `ℝ≥0∞`.

The three theorems of the written proof are

* `two_div_sqrt_three_le_gamma`: `γ(Y ⊕₂ H) ≥ 2 / √3` for a nonzero real normed space `Y` and a
  nonzero real inner product space `H`;
* `gamma_l1_hilbert`: `γ = γ* = 2 / √3` for `ℓ₁(ι) ⊕₂ H`, if `ι` is infinite and the nonzero real
  inner product space `H` has a dense subset of cardinality at most `#ι`;
* `gamma_absSum`: `γ = γ* = 1` for `ℓ₁(ι) × ℓ₁(ι)` with the norm `N(‖y‖, ‖z‖)`, if `ι` is infinite
  and `N` is a norm on the plane that depends only on the absolute values of the coordinates.

This file adds the cases that the source paper asks about: `ℓ₁ ⊕₂ ℝ` and `ℓ₁ ⊕₂ ℓ₂`. The sums
`ℓ₁ ⊕ₚ ℓ₁` with `1 ≤ p ≤ ∞` are in `gamma_l1_lp_l1`.
-/

open Set Cardinal TopologicalSpace

namespace L1SumsPackingConstant

universe u v

/-- Theorem 2 for a separable space `H` and any infinite index type. -/
theorem gamma_l1_separable (ι : Type u) [Infinite ι] (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] [SeparableSpace H] :
    gamma (WithLp 2 (L1 ι × H)) = ENNReal.ofReal (2 / √3) ∧
      gammaStar (WithLp 2 (L1 ι × H)) = ENNReal.ofReal (2 / √3) := by
  obtain ⟨S, hSc, hS⟩ := exists_countable_dense H
  refine gamma_l1_hilbert ⟨S, hS, ?_⟩
  refine (lift_le_aleph0.2 (le_aleph0_iff_set_countable.2 hSc)).trans ?_
  exact aleph0_le_lift.2 (aleph0_le_mk ι)

/-- Both constants of `ℓ₁ ⊕₂ ℝ` are `2 / √3`. -/
theorem gamma_l1_real :
    gamma (WithLp 2 (L1 ℕ × ℝ)) = ENNReal.ofReal (2 / √3) ∧
      gammaStar (WithLp 2 (L1 ℕ × ℝ)) = ENNReal.ofReal (2 / √3) :=
  gamma_l1_separable ℕ ℝ

/-- The real sequence space `ℓ₂` is separable. -/
instance separableSpace_l2 : SeparableSpace (lp (fun _ : ℕ => ℝ) 2) := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2) := ⟨LinearIsometryEquiv.refl ℝ _⟩
  have h := ((countable_range b).isSeparable.span (R := ℝ)).closure
  have h' : closure (Submodule.span ℝ (range b) : Set (lp (fun _ : ℕ => ℝ) 2)) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe]
  rw [h'] at h
  exact isSeparable_univ_iff.1 h

/-- Both constants of `ℓ₁ ⊕₂ ℓ₂` are `2 / √3`. -/
theorem gamma_l1_l2 :
    gamma (WithLp 2 (L1 ℕ × lp (fun _ : ℕ => ℝ) 2)) = ENNReal.ofReal (2 / √3) ∧
      gammaStar (WithLp 2 (L1 ℕ × lp (fun _ : ℕ => ℝ) 2)) = ENNReal.ofReal (2 / √3) := by
  have : Nontrivial (lp (fun _ : ℕ => ℝ) 2) := by
    refine ⟨lp.single 2 0 1, 0, fun h => ?_⟩
    have h1 := lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 0 1
    rw [h] at h1
    simp at h1
  exact gamma_l1_separable ℕ _

/-- In a triangle of the hexagonal lattice with side 1, every point has squared distance at most
`1 / 3` from one of the vertices. -/
theorem hexagonal_triangle {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    u ^ 2 + u * v + v ^ 2 ≤ 1 / 3 ∨ (u - 1) ^ 2 + (u - 1) * v + v ^ 2 ≤ 1 / 3 ∨
      u ^ 2 + u * (v - 1) + (v - 1) ^ 2 ≤ 1 / 3 := by
  by_contra! h
  obtain ⟨h0, h1, h2⟩ := h
  rcases hu.eq_or_lt with rfl | hu'
  · nlinarith [mul_nonneg hv (sub_nonneg.2 h2.le), mul_nonneg (sub_nonneg.2 huv)
      (sub_nonneg.2 h0.le), sq_nonneg (v - 1 / 2)]
  · nlinarith [mul_pos hu' (sub_pos.2 h1), mul_nonneg hv (sub_nonneg.2 h2.le),
      mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 h0.le), sq_nonneg (u - v),
      sq_nonneg (u + v - 2 / 3)]

/-- Every point has squared distance at most `1 / 3` from the hexagonal lattice with minimal
distance 1. -/
theorem hexagonal_cover (a b : ℝ) :
    ∃ m n : ℤ, (a - m) ^ 2 + (a - m) * (b - n) + (b - n) ^ 2 ≤ 1 / 3 := by
  have ha := Int.fract_nonneg a
  have hb := Int.fract_nonneg b
  have ha' := (Int.fract_lt_one a).le
  have hb' := (Int.fract_lt_one b).le
  have ea := Int.self_sub_floor a
  have eb := Int.self_sub_floor b
  rcases le_total (Int.fract a + Int.fract b) 1 with h | h
  · rcases hexagonal_triangle ha hb h with h | h | h
    · refine ⟨⌊a⌋, ⌊b⌋, ?_⟩
      rwa [ea, eb]
    · refine ⟨⌊a⌋ + 1, ⌊b⌋, ?_⟩
      push_cast
      rwa [← sub_sub, ea, eb]
    · refine ⟨⌊a⌋, ⌊b⌋ + 1, ?_⟩
      push_cast
      rwa [← sub_sub b, ea, eb]
  · rcases hexagonal_triangle (sub_nonneg.2 ha') (sub_nonneg.2 hb') (by linarith) with h | h | h
    · refine ⟨⌊a⌋ + 1, ⌊b⌋ + 1, ?_⟩
      push_cast
      rw [← sub_sub, ← sub_sub, ea, eb]
      linarith
    · refine ⟨⌊a⌋, ⌊b⌋ + 1, ?_⟩
      push_cast
      rw [← sub_sub b, ea, eb]
      linarith
    · refine ⟨⌊a⌋ + 1, ⌊b⌋, ?_⟩
      push_cast
      rw [← sub_sub, ea, eb]
      linarith

/-- The hexagonal lattice with minimal distance 2, as the points `(2m + n, √3 n)`. -/
noncomputable def hexagonal : ℤ × ℤ →+ WithLp 2 (ℝ × ℝ) where
  toFun p := WithLp.toLp 2 (2 * (p.1 : ℝ) + p.2, √3 * p.2)
  map_zero' := by simp
  map_add' p q := by
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp <;> ring

/-- Both constants of the Euclidean plane `ℝ ⊕₂ ℝ` are `2 / √3`. The hexagonal lattice attains
the value. -/
theorem gamma_plane :
    gamma (WithLp 2 (ℝ × ℝ)) = ENNReal.ofReal (2 / √3) ∧
      gammaStar (WithLp 2 (ℝ × ℝ)) = ENNReal.ofReal (2 / √3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have hR : (2 / √3) ^ 2 = 4 / 3 := by rw [div_pow, h3]; norm_num
  have low : ENNReal.ofReal (2 / √3) ≤ gamma (WithLp 2 (ℝ × ℝ)) := two_div_sqrt_three_le_gamma
  have up : gammaStar (WithLp 2 (ℝ × ℝ)) ≤ ENNReal.ofReal (2 / √3) := by
    refine gammaStar_le (by positivity) hexagonal.range (twoSeparated_subgroup ?_) ?_
    · rintro _ ⟨⟨m, n⟩, rfl⟩ h0
      have hmn : 1 ≤ m ^ 2 + m * n + n ^ 2 := by
        by_contra! hlt
        have hn : n = 0 := by
          have : n ^ 2 < 2 := by nlinarith [sq_nonneg (2 * m + n)]
          by_contra hn
          have : 1 ≤ n ^ 2 := by have := sq_pos_of_ne_zero hn; omega
          nlinarith [sq_nonneg (2 * m + n)]
        subst hn
        have hm : m = 0 := by
          by_contra hm
          have := sq_pos_of_ne_zero hm
          simp at hlt
          omega
        subst hm
        exact h0 (map_zero hexagonal)
      have hmn' : (1 : ℝ) ≤ m ^ 2 + m * n + n ^ 2 := by exact_mod_cast hmn
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [hexagonal, AddMonoidHom.coe_mk, ZeroHom.coe_mk, WithLp.toLp_fst, WithLp.toLp_snd,
        Real.norm_eq_abs, sq_abs]
      rw [mul_pow, h3]
      linarith
    · intro ε hε x
      obtain ⟨m, n, h⟩ := hexagonal_cover ((x.fst - x.snd / √3) / 2) (x.snd / √3)
      refine ⟨hexagonal (m, n), ⟨(m, n), rfl⟩, le_trans ?_ (le_add_of_nonneg_right hε.le)⟩
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [WithLp.prod_norm_sq_eq_of_L2, hR]
      simp only [hexagonal, AddMonoidHom.coe_mk, ZeroHom.coe_mk, WithLp.sub_fst, WithLp.sub_snd,
        WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
      obtain ⟨b, hb⟩ : ∃ b, b = x.snd / √3 := ⟨_, rfl⟩
      have hb' : x.snd = √3 * b := by rw [hb]; field_simp
      rw [← hb] at h
      rw [hb', ← mul_sub, mul_pow, h3]
      linarith
  exact ⟨le_antisymm (gamma_le_gammaStar.trans up) low,
    le_antisymm up (low.trans gamma_le_gammaStar)⟩

end L1SumsPackingConstant
