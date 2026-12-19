import Conjectures.PlateauedFourierRank.Main
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Field.Basic

/-!
# The theorems for Boolean functions on `𝔽₂ⁿ`

We model `𝔽₂ⁿ` as `Fin n → ZMod 2`, the character `χ_x(v) = (-1)^{x·v}` with the
dot product `x ⬝ᵥ v`, and the Walsh transform of an integer valued function as an integer sum.
-/


open Module Finset Matrix

noncomputable section

open Classical

namespace PlateauedFourierRank

/-- The Boolean cube `𝔽₂ⁿ`. -/
abbrev Cube (n : ℕ) := Fin n → ZMod 2

/-- Unnormalized Walsh–Hadamard transform `∑_v f(v) (-1)^{x·v}` of an integer valued function. -/
def walsh {n : ℕ} (f : Cube n → ℤ) (x : Cube n) : ℤ := ∑ v, f v * (-1) ^ (x ⬝ᵥ v).val

/-- Normalized Fourier coefficient `f̂(x) = 2^{-n} ∑_v f(v) (-1)^{x·v}`. -/
def fourierCoeff {n : ℕ} (f : Cube n → ℤ) (x : Cube n) : ℚ := (walsh f x : ℚ) / 2 ^ n

/-- The Fourier support `{x | f̂(x) ≠ 0}`. -/
def fourierSupport {n : ℕ} (f : Cube n → ℤ) : Set (Cube n) := {x | fourierCoeff f x ≠ 0}

/-- A Boolean sign: a function with values `±1`. -/
def IsBooleanSign {n : ℕ} (f : Cube n → ℤ) : Prop := ∀ v, f v = 1 ∨ f v = -1

theorem sgn_eq_pow (c : ZMod 2) : sgn c = (-1) ^ c.val := by
  rcases zmod2_cases c with rfl | rfl <;> rfl

theorem walsh_eq {n : ℕ} (f : Cube n → ℤ) (x : Cube n) : walsh f x = ∑ v, f v * sgn (x ⬝ᵥ v) := by
  simp only [walsh, sgn_eq_pow]

/-- The functional `x ↦ x ⬝ᵥ u`. -/
def dotL {n : ℕ} (u : Cube n) : Dual (ZMod 2) (Cube n) where
  toFun x := x ⬝ᵥ u
  map_add' x y := add_dotProduct x y u
  map_smul' c x := by simp [smul_dotProduct]

@[simp] theorem dotL_apply {n : ℕ} (u x : Cube n) : dotL u x = x ⬝ᵥ u := rfl

theorem dual_eq_dotL {n : ℕ} (φ : Dual (ZMod 2) (Cube n)) :
    φ = dotL (fun i => φ (fun j => if i = j then 1 else 0)) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ φ x]
  simp [dotL_apply, dotProduct, smul_eq_mul]

theorem dotL_eq_zero_iff {n : ℕ} (u : Cube n) : dotL u = 0 ↔ u = 0 := by
  constructor
  · intro h; funext i
    have := congrArg (fun φ : Dual (ZMod 2) (Cube n) => φ (Pi.single i 1)) h
    simpa [single_dotProduct] using this
  · rintro rfl; ext x; simp

theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by simp [Cube]

/-- Orthogonality of the characters. -/
theorem sum_sgn_dot {n : ℕ} (u : Cube n) :
    ∑ x : Cube n, sgn (x ⬝ᵥ u) = if u = 0 then (2 : ℤ) ^ n else 0 := by
  have := sum_sgn_linear_univ (dotL u)
  simp only [dotL_apply] at this
  rw [this, card_cube]
  by_cases hu : u = 0
  · rw [ite_eq_left ((dotL_eq_zero_iff u).mpr hu), ite_eq_left hu]; push_cast; rfl
  · rw [ite_eq_right (mt (dotL_eq_zero_iff u).mp hu), ite_eq_right hu]

/-- Fourier inversion: the spectral function of the scaled coefficients is `Q f`. -/
theorem spec_dotL {n q : ℕ} (f : Cube n → ℤ) (a : Cube n → ℤ)
    (ha : ∀ x, (2 : ℤ) ^ n * a x = 2 ^ q * walsh f x) (v : Cube n) :
    spec a (dotL v) = 2 ^ q * f v := by
  have hpos : (2 : ℤ) ^ n ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  unfold spec
  rw [Finset.mul_sum]
  simp_rw [dotL_apply, ← mul_assoc, ha, walsh_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ w : Cube n, ∑ x : Cube n, 2 ^ q * (f w * sgn (x ⬝ᵥ w)) * sgn (x ⬝ᵥ v) =
      2 ^ q * f w * (if w + v = 0 then (2 : ℤ) ^ n else 0) := by
    intro w
    rw [← sum_sgn_dot, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [dotProduct_add, sgn_add]; ring
  simp_rw [this]
  rw [Finset.sum_eq_single v]
  · rw [ite_eq_left (add_self' v)]; ring
  · intro w _ hw
    rw [ite_eq_right]; · ring
    intro h; exact hw (eq_of_add_eq_zero' h)
  · simp

theorem isSign_of_walsh {n q : ℕ} {f : Cube n → ℤ} (hf : IsBooleanSign f) (a : Cube n → ℤ)
    (ha : ∀ x, (2 : ℤ) ^ n * a x = 2 ^ q * walsh f x) : IsSign (2 ^ q) a := by
  intro φ
  rw [dual_eq_dotL φ, spec_dotL f a ha]
  rcases hf (fun i => φ (fun j => if i = j then 1 else 0)) with h | h <;> rw [h] <;> push_cast <;> simp

theorem fourierCoeff_ne_zero_iff {n : ℕ} (f : Cube n → ℤ) (x : Cube n) :
    fourierCoeff f x ≠ 0 ↔ walsh f x ≠ 0 := by
  unfold fourierCoeff
  constructor
  · intro h h'; apply h; rw [h']; simp
  · intro h h'
    rw [div_eq_zero_iff] at h'
    rcases h' with h' | h'
    · exact h (by exact_mod_cast h')
    · exact (pow_ne_zero n two_ne_zero) h'

/-! ### Theorem (a): the Fourier denominator bound -/

/-- **Main theorem.** Let `f : 𝔽₂ⁿ → {±1}` and let `Q = 2^q` clear all denominators of the
normalized Fourier coefficients, i.e. every `Q f̂(x)` is an integer. Then for every frequency `x`,
`dim aff(supp f̂) + |Q f̂(x)| ≤ 2Q - 1`.  (Taking `x` with `|Q f̂(x)|` maximal gives the bound with
`M = max_x |Q f̂(x)|`.) -/
theorem affine_rank_add_le {n q : ℕ} (f : Cube n → ℤ) (hf : IsBooleanSign f)
    (hQ : ∀ x, ∃ m : ℤ, (2 : ℚ) ^ q * fourierCoeff f x = m) (x : Cube n) (m : ℤ)
    (hm : (2 : ℚ) ^ q * fourierCoeff f x = m) :
    finrank (ZMod 2) (vectorSpan (ZMod 2) (fourierSupport f)) + m.natAbs ≤ 2 * 2 ^ q - 1 := by
  choose a ha using hQ
  have haZ : ∀ x, (2 : ℤ) ^ n * a x = 2 ^ q * walsh f x := by
    intro x
    have h := ha x
    unfold fourierCoeff at h
    have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
    have : ((2 ^ n * a x : ℤ) : ℚ) = ((2 ^ q * walsh f x : ℤ) : ℚ) := by
      push_cast; rw [← h]; field_simp
    exact_mod_cast this
  have hsign := isSign_of_walsh hf a haZ
  have hsupp : (supp a : Set (Cube n)) = fourierSupport f := by
    ext y
    simp only [Finset.mem_coe, mem_supp, fourierSupport, Set.mem_ofPred_eq]
    constructor
    · intro h hF; apply h
      have := ha y; rw [hF, mul_zero] at this; exact_mod_cast this.symm
    · intro h ha0; apply h
      have := ha y; rw [ha0, Int.cast_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have hmx : m = a x := by
    have := (ha x).symm.trans hm
    exact_mod_cast this.symm
  have hmain := mainStmt q (Cube n) a hsign x
  unfold affdim at hmain
  rw [hsupp, ← hmx] at hmain
  exact hmain

/-- Linear-span form of the main theorem: `dim span(supp f̂) ≤ 2Q - 1`. -/
theorem linear_rank_le {n q : ℕ} (f : Cube n → ℤ) (hf : IsBooleanSign f)
    (hQ : ∀ x, ∃ m : ℤ, (2 : ℚ) ^ q * fourierCoeff f x = m) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (fourierSupport f)) ≤ 2 * 2 ^ q - 1 := by
  -- a nonzero coefficient exists, because `f ≠ 0`
  have hne : (fourierSupport f).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hw : ∀ x, walsh f x = 0 := by
      intro x
      by_contra hx
      have : x ∈ fourierSupport f := (fourierCoeff_ne_zero_iff f x).mpr hx
      rw [h] at this; exact this
    -- inversion at a point
    choose a ha using hQ
    have haZ : ∀ x, (2 : ℤ) ^ n * a x = 2 ^ q * walsh f x := by
      intro x
      have h := ha x
      unfold fourierCoeff at h
      have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
      have : ((2 ^ n * a x : ℤ) : ℚ) = ((2 ^ q * walsh f x : ℤ) : ℚ) := by
        push_cast; rw [← h]; field_simp
      exact_mod_cast this
    have h0 := spec_dotL f a haZ 0
    have ha0 : ∀ x, a x = 0 := by
      intro x; have := haZ x; rw [hw x, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    unfold spec at h0
    simp only [ha0, zero_mul, Finset.sum_const_zero] at h0
    have hp := pow_pos (two_pos : (0:ℤ) < 2) q
    rcases hf 0 with h1 | h1 <;> rw [h1] at h0 <;> linarith
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨m, hm⟩ := hQ x0
  have h1 := affine_rank_add_le f hf hQ x0 m hm
  have h2 : finrank (ZMod 2) (Submodule.span (ZMod 2) (fourierSupport f)) ≤
      finrank (ZMod 2) (vectorSpan (ZMod 2) (fourierSupport f)) + 1 :=
    finrank_span_le_affdim_add_one (fourierSupport f) ⟨x0, hx0⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : fourierCoeff f x0 = 0 := by
      have := hm; simp only [Int.cast_zero, mul_eq_zero] at this
      exact this.resolve_left (by positivity)
    exact hx0 this
  have := Int.natAbs_pos.mpr hm0
  omega

end PlateauedFourierRank
