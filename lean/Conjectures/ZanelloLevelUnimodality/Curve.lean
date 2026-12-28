import Conjectures.ZanelloLevelUnimodality.General
import Conjectures.ZanelloLevelUnimodality.Restriction
import Mathlib.Algebra.Polynomial.Basis

/-!
# Forms on a plane curve

The curve `y ^ (c - 1) w = z ^ c` is parametrized by `y ↦ 1`, `z ↦ t`, `w ↦ t ^ c`. The forms of
degree `l` on it have dimension `phi c l`, which is `P l - P (l - c)` for `c ≤ l` and `P l` for
`l < c`.
-/

namespace ZanelloLevelUnimodality

open MvPolynomial Module ZanelloLevelInterval

variable {K : Type*} [Field K]

theorem phi_eq_P {c n : ℕ} (h : n + 1 ≤ c) : phi c n = P n := by
  induction c, h using Nat.le_induction with
  | base =>
    have h1 := phi_add_P (le_refl n)
    have h2 : P (n - n) = 1 := by rw [Nat.sub_self]; rfl
    rw [phi, Finset.sum_range_succ, ← phi]
    omega
  | succ c hc ih =>
    rw [phi, Finset.sum_range_succ, ← phi, ih]
    omega

/-- The exponents that occur in degree `l`. -/
def expo (c l : ℕ) : Finset ℕ :=
  ((Finset.range c).sigma fun b => Finset.range (l + 1 - b)).image fun x => x.1 + c * x.2

theorem card_expo (c l : ℕ) : (expo c l).card = phi c l := by
  rw [expo, Finset.card_image_of_injOn, Finset.card_sigma, phi]
  · exact Finset.sum_congr rfl fun b _ => Finset.card_range _
  · rintro ⟨b, d⟩ hx ⟨b', d'⟩ hx' h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range] at hx hx' h
    have hc : 0 < c := by omega
    have h1 : b = b' := by
      have := congrArg (· % c) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hx'.1] using this
    subst h1
    have h2 : d = d' := Nat.eq_of_mul_eq_mul_left hc (Nat.add_left_cancel h)
    rw [h2]

theorem mem_expo {c l : ℕ} (hc : 0 < c) (b d : ℕ) (h : b + d ≤ l) : b + c * d ∈ expo c l := by
  induction b using Nat.strong_induction_on generalizing d with
  | _ b ih =>
    rcases Nat.lt_or_ge b c with hb | hb
    · exact Finset.mem_image.2 ⟨⟨b, d⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 hb,
        Finset.mem_range.2 (show d < l + 1 - b by omega)⟩, rfl⟩
    · have h1 := ih (b - c) (by omega) (d + 1) (by omega)
      rwa [show b - c + c * (d + 1) = b + c * d by rw [mul_add]; omega] at h1

theorem exists_of_mem_expo {c l n : ℕ} (h : n ∈ expo c l) : ∃ b d, b + d ≤ l ∧ n = b + c * d := by
  obtain ⟨⟨b, d⟩, hx, rfl⟩ := Finset.mem_image.1 h
  simp only [Finset.mem_sigma, Finset.mem_range] at hx
  exact ⟨b, d, by omega, rfl⟩

/-- The Hilbert function of the curve. The remaining variables are sent to zero. -/
theorem hilb_curve {σ : Type*} {φ : MvPolynomial σ K →ₐ[K] Polynomial K} {c : ℕ} (hc : 0 < c)
    {i₀ i₁ i₂ : σ} (h₀ : φ (X i₀) = 1) (h₁ : φ (X i₁) = Polynomial.X)
    (h₂ : φ (X i₂) = Polynomial.X ^ c)
    (h : ∀ i, i = i₀ ∨ i = i₁ ∨ i = i₂ ∨ φ (X i) = 0) (l : ℕ) : hilb φ l = phi c l := by
  classical
  let V : ℕ → Submodule K (Polynomial K) := fun l =>
    Submodule.span K (Set.range fun n : expo c l => (Polynomial.X : Polynomial K) ^ (n : ℕ))
  have hV : ∀ l b d, b + d ≤ l → (Polynomial.X : Polynomial K) ^ (b + c * d) ∈ V l :=
    fun l b d hbd => Submodule.subset_span ⟨⟨_, mem_expo hc b d hbd⟩, rfl⟩
  have hle : ∀ l, (Pol σ K l).map φ.toLinearMap ≤ V l := by
    intro l
    have h1 : (Pol σ K 1).map φ.toLinearMap ≤ V 1 := by
      have h2 := homogeneousSubmodule_one_eq_span_X (σ := σ) (R := K)
      rw [Pol, h2, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change φ (X i) ∈ V 1
      rcases h i with rfl | rfl | rfl | h3
      · rw [h₀]; simpa using hV 1 0 0 (by omega)
      · rw [h₁]; simpa using hV 1 1 0 (by omega)
      · rw [h₂]; simpa using hV 1 0 1 (by omega)
      · rw [h3]; exact zero_mem _
    have hpow : Pol σ K 1 ^ l = Pol σ K l := homogeneousSubmodule_one_pow (σ := σ) (R := K) l
    rw [← hpow, Submodule.map_pow]
    clear hpow
    induction l with
    | zero =>
      rw [pow_zero, Submodule.one_le]
      simpa using hV 0 0 0 (by omega)
    | succ l ih =>
      rw [pow_succ]
      refine (mul_le_mul' ih h1).trans ?_
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨⟨n, hn⟩, rfl⟩, _, ⟨⟨n', hn'⟩, rfl⟩, rfl⟩
      obtain ⟨b, d, hbd, rfl⟩ := exists_of_mem_expo hn
      obtain ⟨b', d', hbd', rfl⟩ := exists_of_mem_expo hn'
      have := hV (l + 1) (b + b') (d + d') (by omega)
      change (Polynomial.X : Polynomial K) ^ (b + c * d) * Polynomial.X ^ (b' + c * d') ∈ V (l + 1)
      rwa [← pow_add, show b + c * d + (b' + c * d') = b + b' + c * (d + d') by ring]
  have hge : V l ≤ (Pol σ K l).map φ.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨n, hn⟩, rfl⟩
    obtain ⟨b, d, hbd, rfl⟩ := exists_of_mem_expo hn
    refine ⟨X i₀ ^ (l - b - d) * X i₁ ^ b * X i₂ ^ d, ?_, ?_⟩
    · have h1 := IsHomogeneous.mul (IsHomogeneous.mul
        (IsHomogeneous.pow (isHomogeneous_X K i₀) (l - b - d))
        (IsHomogeneous.pow (isHomogeneous_X K i₁) b)) (IsHomogeneous.pow (isHomogeneous_X K i₂) d)
      rwa [show 1 * (l - b - d) + 1 * b + 1 * d = l by omega] at h1
    · change φ (X i₀ ^ (l - b - d) * X i₁ ^ b * X i₂ ^ d) = _
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, h₀, h₁, h₂, one_pow, one_mul, ← pow_mul,
        ← pow_add]
  have hli : LinearIndependent K fun n : expo c l => (Polynomial.X : Polynomial K) ^ (n : ℕ) := by
    have h1 := (Polynomial.basisMonomials K).linearIndependent
    rw [Polynomial.coe_basisMonomials] at h1
    have h2 := h1.comp (fun n : expo c l => (n : ℕ)) Subtype.val_injective
    convert h2 using 2 with n
    exact Polynomial.X_pow_eq_monomial _
  rw [hilb, le_antisymm (hle l) hge, finrank_span_eq_card hli, Fintype.card_coe, card_expo]

end ZanelloLevelUnimodality
