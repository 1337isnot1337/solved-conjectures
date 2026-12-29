import Conjectures.PisotRajchmanNormality.Greedy
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Pisot numbers and integer traces

The traces `t k` of `b^k` are integers with `|t k - b^k| ≤ C ρ^k`, `ρ < 1`, and the vectors
`(t (k + l) - b^(k+l))_{l < d}` all lie in the kernel of one linear functional that does not vanish
on `(1, b, …, b^(d-1))`.
-/

open Polynomial Finset IntermediateField

namespace PisotRajchmanNormality

/-- A Pisot number: a real algebraic integer greater than one all of whose other conjugates have
modulus less than one. The integers greater than one are included. -/
def IsPisot (b : ℝ) : Prop :=
  IsIntegral ℤ b ∧ 1 < b ∧ ∀ z : ℂ, aeval z (minpoly ℚ b) = 0 → z ≠ (b : ℂ) → ‖z‖ < 1

/-- The algebraic degree of a real number over `ℚ`. -/
noncomputable def deg (b : ℝ) : ℕ := (minpoly ℚ b).natDegree

lemma IsPisot.deg_pos {b : ℝ} (h : IsPisot b) : 0 < deg b :=
  minpoly.natDegree_pos h.1.tower_top

/-- Powers below the degree are linearly independent over the integers. -/
lemma sum_ne_zero (b : ℝ) {k : Fin (deg b) → ℤ} (hk : k ≠ 0) :
    ∑ l, (k l : ℝ) * b ^ (l : ℕ) ≠ 0 := by
  intro h
  have hli := linearIndependent_pow (K := ℚ) b
  rw [Fintype.linearIndependent_iff] at hli
  apply hk
  have := hli (fun l => (k l : ℚ)) (by
    rw [← h]
    exact sum_congr rfl fun l _ => by simp [Rat.smul_def])
  funext l
  exact_mod_cast this l

/-- The integers approximating the powers of a Pisot number, and the linear functional that
separates `(1, b, …, b^(d-1))` from the error vectors. -/
theorem IsPisot.traces {b : ℝ} (h : IsPisot b) :
    ∃ (t : ℕ → ℤ) (C ρ : ℝ) (g : Fin (deg b) → ℝ), 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ k, |(t k : ℝ) - b ^ k| ≤ C * ρ ^ k) ∧
      (∀ k, ∑ l, g l * ((t (k + l) : ℝ) - b ^ (k + (l : ℕ))) = 0) ∧
      ∑ l, g l * b ^ (l : ℕ) = 1 := by
  classical
  have hint : IsIntegral ℚ b := h.1.tower_top
  set m := minpoly ℚ b with hm
  have hirr : Irreducible m := minpoly.irreducible hint
  let K := ℚ⟮b⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional hint
  let γ : K := AdjoinSimple.gen ℚ b
  have hγ : algebraMap K ℝ γ = b := AdjoinSimple.algebraMap_gen ℚ b
  let σ₀ : K →ₐ[ℚ] ℂ := (Algebra.ofId ℝ ℂ |>.restrictScalars ℚ).comp K.val
  have hσ₀ : σ₀ γ = (b : ℂ) := rfl
  have hroot : ∀ σ : K →ₐ[ℚ] ℂ, aeval (σ γ) m = 0 := by
    intro σ
    rw [aeval_algHom_apply]
    have : aeval γ m = 0 := by
      apply (algebraMap K ℝ).injective
      rw [← aeval_algebraMap_apply, hγ, map_zero]; exact minpoly.aeval ℚ b
    rw [this, map_zero]
  have hne : ∀ σ : K →ₐ[ℚ] ℂ, σ ≠ σ₀ → σ γ ≠ (b : ℂ) := by
    intro σ hσ he
    refine hσ (IntermediateField.adjoin_algHom_ext ℚ fun x hx => ?_)
    obtain rfl : x = b := hx
    exact he.trans hσ₀.symm
  -- the traces
  have htr : ∀ k : ℕ, ∃ t : ℤ, (t : ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, (σ γ) ^ k := by
    intro k
    have hγi : IsIntegral ℤ (γ ^ k) := by
      refine IsIntegral.pow ?_ k
      exact (isIntegral_algebraMap_iff (B := ℝ)).1 (by rw [hγ]; exact h.1)
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) hγi)
    refine ⟨t, ?_⟩
    have h1 := trace_eq_sum_embeddings (K := ℚ) ℂ (x := γ ^ k)
    simp only [map_pow] at h1
    rw [← h1, ← ht]
    simp
  choose t ht using htr
  have hdiff : ∀ k, (((t k : ℝ) - b ^ k : ℝ) : ℂ) = ∑ σ ∈ univ.erase σ₀, (σ γ) ^ k := by
    intro k
    push_cast
    rw [ht k, ← add_sum_erase _ _ (mem_univ σ₀), hσ₀]
    ring
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ σ ∈ univ.erase σ₀, ‖σ γ‖ ≤ ρ := by
    have h1 : ∀ σ ∈ univ.erase σ₀, ‖σ γ‖ < 1 := fun σ hσ =>
      h.2.2 _ (hroot σ) (hne σ (ne_of_mem_erase hσ))
    rcases (univ.erase σ₀).eq_empty_or_nonempty with he | he
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp [he]⟩
    · obtain ⟨σ, hσ, hmax⟩ := exists_max_image _ (fun σ : K →ₐ[ℚ] ℂ => ‖σ γ‖) he
      exact ⟨max (1 / 2) ‖σ γ‖, by positivity, max_lt (by norm_num) (h1 σ hσ),
        fun τ hτ => (hmax τ hτ).trans (le_max_right _ _)⟩
  -- the functional
  obtain ⟨g, hg⟩ : (X - Polynomial.C b) ∣ m.map (algebraMap ℚ ℝ) := by
    rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]; exact minpoly.aeval ℚ b
  have hsep : (m.map (algebraMap ℚ ℝ)).Separable := (hirr.separable).map
  have hgb : g.eval b ≠ 0 := by
    intro h0
    have h1 := hsep.eval₂_derivative_ne_zero (RingHom.id ℝ) (x := b)
      (by rw [eval₂_id, eval_map_algebraMap]; exact minpoly.aeval ℚ b)
    apply h1
    rw [hg, derivative_mul]
    simp [h0, eval₂_id]
  have hmne : m.map (algebraMap ℚ ℝ) ≠ 0 := hsep.ne_zero
  have hgne : g ≠ 0 := by rintro rfl; simp at hgb
  have hgdeg : g.natDegree < deg b := by
    have h1 := congrArg natDegree hg
    rw [natDegree_mul (X_sub_C_ne_zero b) hgne, natDegree_X_sub_C, natDegree_map] at h1
    change g.natDegree < m.natDegree; omega
  have hgσ : ∀ σ ∈ univ.erase σ₀, aeval (σ γ) g = 0 := by
    intro σ hσ
    have h1 : aeval (σ γ) (m.map (algebraMap ℚ ℝ)) = 0 := by
      rw [aeval_map_algebraMap]; exact hroot σ
    rw [hg, map_mul] at h1
    refine (mul_eq_zero.1 h1).resolve_left ?_
    simpa [sub_eq_zero] using hne σ (ne_of_mem_erase hσ)
  have hgsum : ∀ z : ℂ, aeval z g = ∑ l : Fin (deg b), ((g.coeff l : ℝ) : ℂ) * z ^ (l : ℕ) := by
    intro z
    rw [aeval_eq_sum_range' hgdeg, ← Fin.sum_univ_eq_sum_range (fun i => g.coeff i • z ^ i)]
    exact sum_congr rfl fun l _ => by rw [Complex.real_smul]
  refine ⟨t, (univ.erase σ₀).card, ρ, fun l => g.coeff l / g.eval b, by positivity, hρ0, hρ1,
    fun k => ?_, fun k => ?_, ?_⟩
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff k]
    refine (norm_sum_le_of_le _ (fun σ hσ => ?_)).trans (by rw [sum_const, nsmul_eq_mul])
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hρ σ hσ) k
  · have h1 : ((∑ l : Fin (deg b), g.coeff l * ((t (k + l) : ℝ) - b ^ (k + (l : ℕ))) : ℝ) : ℂ)
        = 0 := by
      rw [Complex.ofReal_sum]
      simp only [Complex.ofReal_mul, hdiff, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun σ hσ => ?_
      have := hgσ σ hσ
      rw [hgsum] at this
      calc _ = (σ γ) ^ k * ∑ l : Fin (deg b), ((g.coeff l : ℝ) : ℂ) * (σ γ) ^ (l : ℕ) := by
            rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have h2 : ∑ l : Fin (deg b), g.coeff l * ((t (k + l) : ℝ) - b ^ (k + (l : ℕ))) = 0 := by
      exact_mod_cast h1
    simp only [div_mul_eq_mul_div, ← sum_div, h2, zero_div]
  · have : ∑ l : Fin (deg b), g.coeff l * b ^ (l : ℕ) = g.eval b := by
      rw [eval_eq_sum_range' hgdeg, ← Fin.sum_univ_eq_sum_range (fun i => g.coeff i * b ^ i)]
    simp only [div_mul_eq_mul_div, ← sum_div, this, div_self hgb]

end PisotRajchmanNormality
