import Conjectures.PlateauedFourierRank.Concrete

/-!
# Plateaued spectra (Section 7 of the proof)

A plateaued Boolean sign with `4^m` nonzero Fourier coefficients has affine Fourier rank at most
`2^{m+1} - 2` and linear Fourier rank at most `2^{m+1} - 1`; both bounds are attained by the
selector sign.
-/


open Module Finset Matrix

noncomputable section

open Classical

namespace PlateauedFourierRank

/-- Parseval for the Walsh transform. -/
theorem walsh_parseval {n : ℕ} (f : Cube n → ℤ) :
    ∑ x, walsh f x * walsh f x = 2 ^ n * ∑ v, f v * f v := by
  have key : ∀ v w : Cube n, ∑ x : Cube n, f v * sgn (x ⬝ᵥ v) * (f w * sgn (x ⬝ᵥ w)) =
      f v * f w * (if v + w = 0 then (2 : ℤ) ^ n else 0) := by
    intro v w
    rw [← sum_sgn_dot, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [dotProduct_add, sgn_add]; ring
  calc ∑ x, walsh f x * walsh f x
      = ∑ x : Cube n, ∑ v, ∑ w, f v * sgn (x ⬝ᵥ v) * (f w * sgn (x ⬝ᵥ w)) := by
        simp_rw [walsh_eq, Finset.sum_mul_sum]
    _ = ∑ v : Cube n, ∑ w : Cube n, ∑ x : Cube n, f v * sgn (x ⬝ᵥ v) * (f w * sgn (x ⬝ᵥ w)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun v _ => Finset.sum_comm)
    _ = ∑ v : Cube n, ∑ w : Cube n, f v * f w * (if v + w = 0 then (2 : ℤ) ^ n else 0) := by
        simp_rw [key]
    _ = ∑ v : Cube n, 2 ^ n * (f v * f v) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.sum_eq_single v]
        · rw [ite_eq_left (add_self' v)]; ring
        · intro w _ hw
          rw [ite_eq_right]; · ring
          intro h; exact hw (eq_of_add_eq_zero' h).symm
        · simp
    _ = 2 ^ n * ∑ v, f v * f v := by rw [Finset.mul_sum]

theorem walsh_support_eq {n : ℕ} (f : Cube n → ℤ) :
    ((univ.filter (fun x => walsh f x ≠ 0) : Finset (Cube n)) : Set (Cube n)) = fourierSupport f := by
  ext x; simp [fourierSupport, fourierCoeff_ne_zero_iff]

/-- For a plateaued sign with `4^m` nonzero coefficients, `2^m f̂(x) = sign(walsh f x)`. -/
theorem plateaued_scaled {n m : ℕ} (f : Cube n → ℤ) (hf : IsBooleanSign f)
    (hcard : (fourierSupport f).ncard = 4 ^ m)
    (hplat : ∀ x ∈ fourierSupport f, ∀ y ∈ fourierSupport f, |fourierCoeff f x| = |fourierCoeff f y|) :
    ∀ x, (2 : ℚ) ^ m * fourierCoeff f x = (Int.sign (walsh f x) : ℚ) := by
  set S := univ.filter (fun x => walsh f x ≠ 0)
  have hS := walsh_support_eq f
  have hScard : S.card = 4 ^ m := by rw [← Set.ncard_coe_finset, hS, hcard]
  obtain ⟨x0, hx0⟩ : S.Nonempty := by rw [← Finset.card_pos, hScard]; positivity
  have hx0' : x0 ∈ fourierSupport f := by rw [← hS]; exact hx0
  set c := (walsh f x0).natAbs
  have habs : ∀ x ∈ S, (walsh f x).natAbs = c := by
    intro x hx
    have hx' : x ∈ fourierSupport f := by rw [← hS]; exact hx
    have h := hplat x hx' x0 hx0'
    unfold fourierCoeff at h
    rw [abs_div, abs_div] at h
    have h2 : |((walsh f x : ℤ) : ℚ)| = |((walsh f x0 : ℤ) : ℚ)| := by
      have hp : |(2 : ℚ) ^ n| ≠ 0 := by positivity
      exact (div_left_inj' hp).mp h
    have h3 : |walsh f x| = |walsh f x0| := by exact_mod_cast h2
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h3
    exact_mod_cast h3
  have hpars := walsh_parseval f
  have hff : ∑ v, f v * f v = 2 ^ n := by
    rw [Finset.sum_congr rfl (fun v _ => show f v * f v = 1 by rcases hf v with h | h <;> rw [h] <;> norm_num)]
    simp
  rw [hff] at hpars
  have hsumS : ∑ x, walsh f x * walsh f x = ∑ x ∈ S, walsh f x * walsh f x := by
    rw [Finset.sum_filter_of_ne]
    intro x _ hx h; apply hx; rw [h, mul_zero]
  have hsumc : ∑ x ∈ S, walsh f x * walsh f x = S.card * ((c : ℤ) * c) := by
    rw [Finset.sum_congr rfl (fun x hx => show walsh f x * walsh f x = (c : ℤ) * c by
      rw [← habs x hx, Int.natAbs_mul_self'])]
    simp
  rw [hsumS, hsumc, hScard] at hpars
  have hN : (2 ^ m * c) ^ 2 = (2 ^ n) ^ 2 := by
    have : ((4 ^ m * (c * c) : ℕ) : ℤ) = ((2 ^ n * 2 ^ n : ℕ) : ℤ) := by push_cast; exact hpars
    have h' : 4 ^ m * (c * c) = 2 ^ n * 2 ^ n := by exact_mod_cast this
    have h4 : (4 : ℕ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
    rw [h4] at h'
    linear_combination h'
  have hc : 2 ^ m * c = 2 ^ n := (Nat.pow_left_injective two_ne_zero) hN
  intro x
  by_cases hx : walsh f x = 0
  · unfold fourierCoeff; rw [hx]; simp
  · have hxS : x ∈ S := by simp [S, hx]
    have hxc := habs x hxS
    unfold fourierCoeff
    have hw : (walsh f x : ℚ) = (Int.sign (walsh f x) : ℚ) * c := by
      rw [← hxc]
      have h5 : ((walsh f x : ℤ) : ℚ) = (((walsh f x).sign * ((walsh f x).natAbs : ℤ) : ℤ) : ℚ) := by
        rw [Int.sign_mul_natAbs]
      rw [h5, Int.cast_mul, Int.cast_natCast]
    rw [hw]
    have hcQ : (2 : ℚ) ^ m * c = 2 ^ n := by exact_mod_cast hc
    have hp : (2 : ℚ) ^ n ≠ 0 := by positivity
    field_simp
    linear_combination (Int.sign (walsh f x) : ℚ) * hcQ

/-! ### Theorem (b): plateaued spectra -/

/-- **Plateaued corollary (affine rank).** A plateaued Boolean sign whose Fourier support has
`4^m` elements has affine Fourier rank at most `2^{m+1} - 2`. -/
theorem plateaued_affine_rank_le {n m : ℕ} (f : Cube n → ℤ) (hf : IsBooleanSign f)
    (hcard : (fourierSupport f).ncard = 4 ^ m)
    (hplat : ∀ x ∈ fourierSupport f, ∀ y ∈ fourierSupport f, |fourierCoeff f x| = |fourierCoeff f y|) :
    finrank (ZMod 2) (vectorSpan (ZMod 2) (fourierSupport f)) ≤ 2 ^ (m + 1) - 2 := by
  have hsc := plateaued_scaled f hf hcard hplat
  have hS := walsh_support_eq f
  obtain ⟨x0, hx0⟩ : (univ.filter (fun x => walsh f x ≠ 0)).Nonempty := by
    rw [← Finset.card_pos, ← Set.ncard_coe_finset, hS, hcard]; positivity
  have h := affine_rank_add_le f hf (fun x => ⟨_, hsc x⟩) x0 _ (hsc x0)
  have h1 : (Int.sign (walsh f x0)).natAbs = 1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0
    rcases lt_trichotomy (walsh f x0) 0 with h' | h' | h'
    · rw [Int.sign_eq_neg_one_of_neg h']; rfl
    · exact absurd h' hx0
    · rw [Int.sign_eq_one_of_pos h']; rfl
  rw [h1] at h
  have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  omega

/-- **Plateaued corollary (linear rank).** The linear span of the Fourier support of such a sign
has dimension at most `2^{m+1} - 1`. -/
theorem plateaued_linear_rank_le {n m : ℕ} (f : Cube n → ℤ) (hf : IsBooleanSign f)
    (hcard : (fourierSupport f).ncard = 4 ^ m)
    (hplat : ∀ x ∈ fourierSupport f, ∀ y ∈ fourierSupport f, |fourierCoeff f x| = |fourierCoeff f y|) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (fourierSupport f)) ≤ 2 ^ (m + 1) - 1 := by
  have hsc := plateaued_scaled f hf hcard hplat
  have h := linear_rank_le (q := m) f hf (fun x => ⟨_, hsc x⟩)
  have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  omega

/-! ### Sharpness -/

/-- Synthesis: a scaled spectrum with values `±2^m` of its spectral function is the scaled Fourier
transform of a Boolean sign. -/
theorem synth {N m : ℕ} (a : Cube N → ℤ) (ha : IsSign (2 ^ m) a) :
    ∃ f : Cube N → ℤ, IsBooleanSign f ∧ ∀ x, fourierCoeff f x = (a x : ℚ) / 2 ^ m := by
  set f : Cube N → ℤ := fun v => spec a (dotL v) / 2 ^ m
  have hf2 : ∀ v, 2 ^ m * f v = spec a (dotL v) := by
    intro v
    apply Int.mul_ediv_cancel'
    rcases ha (dotL v) with h | h <;> rw [h] <;> simp
  refine ⟨f, fun v => ?_, fun x => ?_⟩
  · have := hf2 v
    have hp : (0 : ℤ) < 2 ^ m := by positivity
    rcases ha (dotL v) with h | h <;> rw [h] at this <;> push_cast at this
    · left; nlinarith
    · right; nlinarith
  · have key : (2 : ℤ) ^ m * walsh f x = 2 ^ N * a x := by
      rw [walsh_eq, Finset.mul_sum]
      simp_rw [← mul_assoc, hf2]
      unfold spec
      simp_rw [dotL_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ y : Cube N, ∑ v : Cube N, a y * sgn (y ⬝ᵥ v) * sgn (x ⬝ᵥ v) =
          a y * (if y + x = 0 then (2 : ℤ) ^ N else 0) := by
        intro y
        rw [← sum_sgn_dot, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [mul_assoc, ← sgn_add, ← add_dotProduct, dotProduct_comm]
      simp_rw [this]
      rw [Finset.sum_eq_single x]
      · rw [ite_eq_left (add_self' x)]; ring
      · intro y _ hy
        rw [ite_eq_right]; · ring
        intro h; exact hy (eq_of_add_eq_zero' h)
      · simp
    unfold fourierCoeff
    have hk : (2 : ℚ) ^ m * walsh f x = 2 ^ N * a x := by exact_mod_cast key
    have h1 : (2 : ℚ) ^ m ≠ 0 := by positivity
    have h2 : (2 : ℚ) ^ N ≠ 0 := by positivity
    field_simp
    linear_combination hk

/-- **Sharpness of the plateaued bounds.** For every `m` there is a plateaued Boolean sign with
exactly `4^m` nonzero Fourier coefficients, each of magnitude `2^{-m}`, whose Fourier support has
affine rank `2^{m+1} - 2` and linear rank `2^{m+1} - 1`. -/
theorem plateaued_sharp (m : ℕ) :
    ∃ (n : ℕ) (f : Cube n → ℤ), IsBooleanSign f ∧ (fourierSupport f).ncard = 4 ^ m ∧
      (∀ x ∈ fourierSupport f, |fourierCoeff f x| = 1 / 2 ^ m) ∧
      finrank (ZMod 2) (vectorSpan (ZMod 2) (fourierSupport f)) = 2 ^ (m + 1) - 2 ∧
      finrank (ZMod 2) (Submodule.span (ZMod 2) (fourierSupport f)) = 2 ^ (m + 1) - 1 := by
  obtain ⟨S0⟩ := selector_exists m
  set N := finrank (ZMod 2) S0.H
  let e : S0.H ≃ₗ[ZMod 2] Cube N := LinearEquiv.ofFinrankEq _ _ (by simp [N])
  set a : Cube N → ℤ := fun y => S0.c (e.symm y)
  have ha : IsSign (2 ^ m) a := by
    intro φ
    have : spec a φ = spec S0.c (φ ∘ₗ e.toLinearMap) := by
      unfold spec
      exact Fintype.sum_equiv e.symm.toEquiv _ _ (fun y => by simp [a])
    rw [this]; exact S0.sign _
  obtain ⟨f, hf, hfc⟩ := synth a ha
  have hsuppE : fourierSupport f = ((supp S0.c).image e : Finset (Cube N)) := by
    ext y
    simp only [fourierSupport, Set.mem_ofPred_eq, hfc, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, mem_supp]
    constructor
    · intro h
      refine ⟨e.symm y, ?_, by simp⟩
      intro h0; apply h; simp [a, h0]
    · rintro ⟨h, hh, rfl⟩
      simp [a, hh]
  have hcard : (fourierSupport f).ncard = 4 ^ m := by
    rw [hsuppE, Set.ncard_coe_finset, Finset.card_image_of_injective _ e.injective, S0.card,
      ← mul_pow]
    norm_num
  have hmag : ∀ x ∈ fourierSupport f, |fourierCoeff f x| = 1 / 2 ^ m := by
    intro x hx
    rw [hfc]
    have hx' : fourierCoeff f x ≠ 0 := hx
    rw [hfc] at hx'
    have hax : a x ≠ 0 := by intro h; apply hx'; simp [h]
    rcases S0.pm (e.symm x) with h | h | h
    · exact absurd h hax
    · simp only [a] at *; rw [h]; simp
    · simp only [a] at *; rw [h]; simp [abs_div]
  have hspan : finrank (ZMod 2) (Submodule.span (ZMod 2) (fourierSupport f)) = 2 ^ (m + 1) - 1 := by
    rw [hsuppE, Finset.coe_image]
    have : Submodule.span (ZMod 2) (e '' (supp S0.c : Set S0.H)) =
        Submodule.map e.toLinearMap (Submodule.span (ZMod 2) (supp S0.c : Set S0.H)) := by
      rw [Submodule.map_span]; rfl
    rw [this, S0.span_top]
    rw [LinearEquiv.finrank_map_eq, finrank_top, S0.dim]
    ring_nf
  have hplat : ∀ x ∈ fourierSupport f, ∀ y ∈ fourierSupport f, |fourierCoeff f x| = |fourierCoeff f y| :=
    fun x hx y hy => by rw [hmag x hx, hmag y hy]
  refine ⟨N, f, hf, hcard, hmag, ?_, hspan⟩
  have hle := plateaued_affine_rank_le f hf hcard hplat
  have hne : (fourierSupport f).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), hcard]; positivity
  have hge : finrank (ZMod 2) (Submodule.span (ZMod 2) (fourierSupport f)) ≤
      finrank (ZMod 2) (vectorSpan (ZMod 2) (fourierSupport f)) + 1 :=
    finrank_span_le_affdim_add_one (fourierSupport f) hne
  rw [hspan] at hge
  have : 2 ≤ 2 ^ (m + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end PlateauedFourierRank
