import Conjectures.NemethSeberryShuWeightedCoefficient
import Conjectures.NemethSeberryShuPairingGeometric
import Conjectures.NemethSeberryShuRookCoefficients
import Conjectures.NemethSeberryShuRookRateBounds

/-!
# High-degree rook tail for middle-density circulants

The Fourier expansion of a rook coefficient can be recovered by averaging products of
elementary symmetric polynomials over phases and integrating the squared amplitudes
against exponential weights. Phase averaging retains pairs of words with the same
frequency multiplicities. Each exponential moment then supplies the factorial that
counts the matchings within one frequency.

The weighted centered coefficient inequality bounds the integrand. Grouping the
resulting moments by multiplicity gives a complete homogeneous sum in the Fourier
moduli. Its geometric generating series bounds the high-degree rook tail.
-/

open Classical Finset MeasureTheory Polynomial Set
open scoped BigOperators ComplexConjugate

namespace NemethSeberryShu

noncomputable section

private theorem gamma_monomial' (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ k) = (k.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (show 0 < (k : ℝ) + 1 by positivity)
  simpa only [Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast] using h.symm

private theorem integrable_gamma_monomial' (k : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ k) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (show 0 < (k : ℝ) + 1 by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using h

private def expMomentOp : ∀ {n : ℕ}, ((Fin n → ℝ) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | _ + 1, F => ∫ t in Ioi (0 : ℝ), Real.exp (-t) * expMomentOp (fun x => F (Fin.cons t x))

private def monomialSum {n : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (d : ι → Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ j : ι, a j * ∏ i : Fin n, x i ^ d j i

private theorem monomialSum_cons {n : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (d : ι → Fin (n + 1) → ℕ) (t : ℝ) (x : Fin n → ℝ) :
    monomialSum a d (Fin.cons t x) =
      monomialSum (fun j => a j * t ^ d j 0) (fun j i => d j i.succ) x := by
  unfold monomialSum
  apply sum_congr rfl
  intro j _
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp_rw [Fin.cons_succ]
  ring

private theorem expMomentOp_monomialSum :
    ∀ {n : ℕ} {ι : Type*} [Fintype ι] (a : ι → ℝ) (d : ι → Fin n → ℕ),
      expMomentOp (monomialSum a d) =
        ∑ j : ι, a j * ∏ i : Fin n, ((d j i).factorial : ℝ)
  | 0, _, _, a, d => by
    simp [expMomentOp, monomialSum]
  | n + 1, ι, _, a, d => by
    rw [expMomentOp]
    have hstep (t : ℝ) :
        expMomentOp (fun x => monomialSum a d (Fin.cons t x)) =
          ∑ j : ι, (a j * t ^ d j 0) * ∏ i : Fin n, ((d j i.succ).factorial : ℝ) := by
      have hfun_eq : (fun x => monomialSum a d (Fin.cons t x)) =
          monomialSum (fun j => a j * t ^ d j 0) (fun j i => d j i.succ) :=
        funext (monomialSum_cons a d t)
      rw [hfun_eq, expMomentOp_monomialSum]
    simp_rw [hstep]
    have hfun : EqOn
        (fun t : ℝ => Real.exp (-t) *
          ∑ j, (a j * t ^ d j 0) * ∏ i : Fin n, ((d j i.succ).factorial : ℝ))
        (fun t : ℝ => ∑ j, (Real.exp (-t) * t ^ d j 0) *
          (a j * ∏ i : Fin n, ((d j i.succ).factorial : ℝ))) (Ioi 0) := by
      intro t _
      dsimp only
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun,
      integral_finsetSum univ (fun j _ => (integrable_gamma_monomial' (d j 0)).mul_const _)]
    simp only [integral_mul_const, gamma_monomial']
    apply sum_congr rfl
    intro j _
    rw [Fin.prod_univ_succ]
    ring

private theorem expMomentOp_monomialSum_le :
    ∀ {n : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
      (a₁ : ι₁ → ℝ) (d₁ : ι₁ → Fin n → ℕ) (a₂ : ι₂ → ℝ) (d₂ : ι₂ → Fin n → ℕ),
      (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → monomialSum a₁ d₁ x ≤ monomialSum a₂ d₂ x) →
      expMomentOp (monomialSum a₁ d₁) ≤ expMomentOp (monomialSum a₂ d₂)
  | 0, _, _, _, _, a₁, d₁, a₂, d₂, hle => by
    simpa only [expMomentOp] using hle Fin.elim0 (fun i => Fin.elim0 i)
  | n + 1, _, _, _, _, a₁, d₁, a₂, d₂, hle => by
    rw [expMomentOp, expMomentOp]
    have hc₁ (t : ℝ) : (fun x => monomialSum a₁ d₁ (Fin.cons t x)) =
        monomialSum (fun j => a₁ j * t ^ d₁ j 0) (fun j i => d₁ j i.succ) :=
      funext (monomialSum_cons a₁ d₁ t)
    have hc₂ (t : ℝ) : (fun x => monomialSum a₂ d₂ (Fin.cons t x)) =
        monomialSum (fun j => a₂ j * t ^ d₂ j 0) (fun j i => d₂ j i.succ) :=
      funext (monomialSum_cons a₂ d₂ t)
    simp_rw [hc₁, hc₂]
    have hint₁ : IntegrableOn (fun t : ℝ => Real.exp (-t) *
        expMomentOp (monomialSum (fun j => a₁ j * t ^ d₁ j 0) (fun j i => d₁ j i.succ))) (Ioi 0) := by
      simp_rw [expMomentOp_monomialSum, mul_sum]
      refine integrable_finsetSum univ fun j _ => ?_
      have hrew : (fun t : ℝ => Real.exp (-t) *
          ((a₁ j * t ^ d₁ j 0) * ∏ i : Fin n, ((d₁ j i.succ).factorial : ℝ))) =
          (fun t : ℝ => (Real.exp (-t) * t ^ d₁ j 0) *
            (a₁ j * ∏ i : Fin n, ((d₁ j i.succ).factorial : ℝ))) := by
        ext t; ring
      rw [hrew]
      exact (integrable_gamma_monomial' (d₁ j 0)).mul_const _
    have hint₂ : IntegrableOn (fun t : ℝ => Real.exp (-t) *
        expMomentOp (monomialSum (fun j => a₂ j * t ^ d₂ j 0) (fun j i => d₂ j i.succ))) (Ioi 0) := by
      simp_rw [expMomentOp_monomialSum, mul_sum]
      refine integrable_finsetSum univ fun j _ => ?_
      have hrew : (fun t : ℝ => Real.exp (-t) *
          ((a₂ j * t ^ d₂ j 0) * ∏ i : Fin n, ((d₂ j i.succ).factorial : ℝ))) =
          (fun t : ℝ => (Real.exp (-t) * t ^ d₂ j 0) *
            (a₂ j * ∏ i : Fin n, ((d₂ j i.succ).factorial : ℝ))) := by
        ext t; ring
      rw [hrew]
      exact (integrable_gamma_monomial' (d₂ j 0)).mul_const _
    refine setIntegral_mono_on hint₁ hint₂ measurableSet_Ioi fun t ht => ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    refine expMomentOp_monomialSum_le _ _ _ _ fun x hx => ?_
    rw [← monomialSum_cons, ← monomialSum_cons]
    exact hle (Fin.cons t x) (Fin.cases (le_of_lt ht) hx)

private theorem finsetEquiv_heq' {ι : Type*} {m : ℕ} {s t : Finset ι} (h : s = t)
    {e : Fin m ≃ s} {f : Fin m ≃ t} (happly : ∀ k, (e k : ι) = f k) : HEq e f := by
  subst t
  exact heq_of_eq (Equiv.ext fun k => Subtype.ext (happly k))

private def embeddingFinEquiv' {ι : Type*} [Fintype ι] (m : ℕ) :
    (Fin m ↪ ι) ≃ Σ s : {s : Finset ι // s.card = m}, Fin m ≃ ↥s.val where
  toFun f :=
    let s := univ.map f
    let e : Fin m ≃ s := Equiv.ofBijective
      (fun t => ⟨f t, mem_map.mpr ⟨t, mem_univ _, rfl⟩⟩)
      ⟨fun x y h => f.injective (congrArg Subtype.val h), by
        rintro ⟨i, hi⟩
        obtain ⟨t, _, rfl⟩ := mem_map.mp hi
        exact ⟨t, rfl⟩⟩
    ⟨⟨s, by simp [s]⟩, e⟩
  invFun p := p.2.toEmbedding.trans (Function.Embedding.subtype (· ∈ p.1.val))
  left_inv f := DFunLike.ext _ _ fun _ => rfl
  right_inv := by
    rintro ⟨⟨s, hs⟩, e⟩
    have h : univ.map (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))) = s := by
      ext i
      constructor
      · rintro hi
        obtain ⟨t, _, rfl⟩ := mem_map.mp hi
        exact (e t).property
      · intro hi
        exact mem_map.mpr ⟨e.symm ⟨i, hi⟩, mem_univ _, by simp⟩
    have hs' : (⟨univ.map (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))),
          by simp⟩ : {s : Finset ι // s.card = m}) = ⟨s, hs⟩ := Subtype.ext h
    apply Sigma.ext hs'
    exact finsetEquiv_heq' h (fun _ => rfl)

private theorem embeddingFinEquiv'_apply {ι : Type*} [Fintype ι] (m : ℕ) (f : Fin m ↪ ι) (t : Fin m) :
    (((embeddingFinEquiv' m f).2 t) : ι) = f t := rfl

private theorem factorial_mul_productPolynomial_coeff {n m : ℕ} (z : Fin n → ℂ) :
    (m.factorial : ℂ) * (productPolynomial z).coeff m =
      ∑ φ : Fin m ↪ Fin n, ∏ t, z (φ t) := by
  have hexp : productPolynomial z =
      ∑ s : Finset (Fin n), C (∏ i ∈ s, z i) * X ^ s.card := by
    unfold productPolynomial
    simp_rw [add_comm (1 : ℂ[X])]
    rw [Fintype.prod_add]
    apply sum_congr rfl
    intro s _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, map_prod, Finset.prod_const]
  have hcoeff : (productPolynomial z).coeff m =
      ∑ s : {s : Finset (Fin n) // s.card = m}, ∏ i ∈ s.val, z i := by
    rw [hexp, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    simp_rw [show ∀ s : Finset (Fin n), (m = s.card) ↔ (s.card = m) from fun _ => eq_comm]
    rw [← sum_filter]
    exact sum_subtype (p := fun s : Finset (Fin n) => s.card = m) _
      (fun s => mem_filter.trans (and_iff_right (mem_univ s))) (fun s => ∏ i ∈ s, z i)
  rw [hcoeff, mul_sum]
  symm
  calc
    (∑ φ : Fin m ↪ Fin n, ∏ t, z (φ t)) =
        ∑ p : (Σ s : {s : Finset (Fin n) // s.card = m}, Fin m ≃ ↥s.val),
          ∏ i ∈ p.1.val, z i := by
      apply Fintype.sum_equiv (embeddingFinEquiv' m)
      intro φ
      let s := (embeddingFinEquiv' m φ).1.val
      let e := (embeddingFinEquiv' m φ).2
      rw [Finset.prod_subtype (F := inferInstanceAs (Fintype ↥s)) s (fun _ => Iff.rfl) z]
      exact Fintype.prod_equiv e _ (fun u => z u.val) (fun t => (congrArg z (embeddingFinEquiv'_apply m φ t)).symm)
    _ = ∑ s : {s : Finset (Fin n) // s.card = m}, (m.factorial : ℂ) * ∏ i ∈ s.val, z i := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      rintro ⟨s, hs⟩ _
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [Fintype.card_equiv (s.equivFinOfCardEq hs).symm, Fintype.card_fin]

private def wordMult {m p : ℕ} (ℓ : Fin m → Fin p) (c : Fin p) : ℕ :=
  Fintype.card {t : Fin m // ℓ t = c}

private theorem prod_eq_prod_pow_wordMult {m p : ℕ} {M : Type*} [CommMonoid M]
    (ℓ : Fin m → Fin p) (g : Fin p → M) :
    (∏ t : Fin m, g (ℓ t)) = ∏ c : Fin p, g c ^ wordMult ℓ c := by
  rw [← (Equiv.sigmaFiberEquiv ℓ).prod_comp, Fintype.prod_sigma]
  apply prod_congr rfl
  intro c _
  calc
    (∏ t : {t : Fin m // ℓ t = c}, g (ℓ t.1)) = ∏ _ : {t : Fin m // ℓ t = c}, g c :=
      prod_congr rfl fun t _ => congrArg g t.2
    _ = g c ^ wordMult ℓ c := by simp [wordMult]

private theorem wordMult_lt_succ {m p : ℕ} (ℓ : Fin m → Fin p) (c : Fin p) :
    wordMult ℓ c < m + 1 := by
  unfold wordMult
  exact Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin m))

private theorem phase_orthogonality {p N : ℕ} [NeZero N] (d₁ d₂ : Fin p → ℕ)
    (hd₁ : ∀ c, d₁ c < N) (hd₂ : ∀ c, d₂ c < N) :
    ((N : ℂ)⁻¹ ^ p) *
      (∑ k : Fin p → ZMod N, ∏ c : Fin p,
        ZMod.stdAddChar (((d₁ c : ZMod N) - (d₂ c : ZMod N)) * k c)) =
      if d₁ = d₂ then 1 else 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← Fintype.prod_sum (fun (c : Fin p) (r : ZMod N) =>
    ZMod.stdAddChar (((d₁ c : ZMod N) - (d₂ c : ZMod N)) * r))]
  simp_rw [standardCharacter_sum]
  have heq (c : Fin p) : (d₁ c : ZMod N) - (d₂ c : ZMod N) = 0 ↔ d₁ c = d₂ c := by
    rw [sub_eq_zero]
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (hd₁ c), ZMod.val_natCast_of_lt (hd₂ c)] at hv
    · intro h
      rw [h]
  simp_rw [heq]
  by_cases h : d₁ = d₂
  · subst d₂
    simp only [ite_true, Finset.prod_const, card_univ, Fintype.card_fin]
    rw [← mul_pow, inv_mul_cancel₀ hN, one_pow]
  · rw [ite_eq_right h]
    obtain ⟨c, hc⟩ : ∃ c, d₁ c ≠ d₂ c := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (mem_univ c) (by simp [hc]), mul_zero]

private def permCompFiberEquiv {m p : ℕ} (ℓ₁ ℓ₂ : Fin m → Fin p) :
    {π : Equiv.Perm (Fin m) // ∀ t, ℓ₁ (π t) = ℓ₂ t} ≃
      (∀ c : Fin p, {t : Fin m // ℓ₂ t = c} ≃ {s : Fin m // ℓ₁ s = c}) where
  toFun π c :=
    { toFun := fun t => ⟨π.1 t.1, (π.2 t.1).trans t.2⟩
      invFun := fun s => ⟨π.1.symm s.1, by
        have h := π.2 (π.1.symm s.1)
        rw [π.1.apply_symm_apply] at h
        exact h.symm.trans s.2⟩
      left_inv := fun t => Subtype.ext (π.1.symm_apply_apply t.1)
      right_inv := fun s => Subtype.ext (π.1.apply_symm_apply s.1) }
  invFun e :=
    let E₂ := Equiv.sigmaFiberEquiv ℓ₂
    let E₁ := Equiv.sigmaFiberEquiv ℓ₁
    ⟨E₂.symm.trans ((Equiv.sigmaCongrRight e).trans E₁), fun t => (e (ℓ₂ t) ⟨t, rfl⟩).2⟩
  left_inv π := by
    apply Subtype.ext
    apply Equiv.ext
    intro t
    rfl
  right_inv e := by
    funext c
    apply Equiv.ext
    rintro ⟨t, rfl⟩
    rfl

private theorem card_perm_comp_eq {m p : ℕ} (ℓ₁ ℓ₂ : Fin m → Fin p) :
    ((univ.filter fun π : Equiv.Perm (Fin m) => ∀ t, ℓ₁ (π t) = ℓ₂ t).card : ℂ) =
      if wordMult ℓ₁ = wordMult ℓ₂ then ∏ c : Fin p, ((wordMult ℓ₁ c).factorial : ℂ) else 0 := by
  rw [← Fintype.card_subtype (fun π : Equiv.Perm (Fin m) => ∀ t, ℓ₁ (π t) = ℓ₂ t),
    Fintype.card_congr (permCompFiberEquiv ℓ₁ ℓ₂)]
  by_cases h : wordMult ℓ₁ = wordMult ℓ₂
  · rw [ite_eq_left h, Fintype.card_pi, Nat.cast_prod]
    apply prod_congr rfl
    intro c _
    have hc : Fintype.card {t : Fin m // ℓ₂ t = c} = Fintype.card (Fin (wordMult ℓ₁ c)) := by
      rw [Fintype.card_fin]
      exact (congrFun h c).symm
    let ec₁ : {s : Fin m // ℓ₁ s = c} ≃ Fin (wordMult ℓ₁ c) :=
      Fintype.equivOfCardEq (Fintype.card_fin (wordMult ℓ₁ c)).symm
    let ec₂ : {t : Fin m // ℓ₂ t = c} ≃ Fin (wordMult ℓ₁ c) := Fintype.equivOfCardEq hc
    rw [Fintype.card_congr (Equiv.equivCongr ec₂ ec₁), Fintype.card_perm, Fintype.card_fin]
  · rw [ite_eq_right h]
    obtain ⟨c, hc⟩ : ∃ c, wordMult ℓ₁ c ≠ wordMult ℓ₂ c := Function.ne_iff.mp h
    have hempty : IsEmpty (∀ d : Fin p, {t : Fin m // ℓ₂ t = d} ≃ {s : Fin m // ℓ₁ s = d}) :=
      ⟨fun e => hc (Fintype.card_congr (e c)).symm⟩
    simp

private def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.val : ZMod p)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv z := ZMod.natCast_zmod_val z

section CirculantMoments

variable {p : ℕ} [NeZero p]

private def modeAmp (S : Finset (ZMod p)) (ℓ : Fin p) : ℝ :=
  ‖centeredFourier S (finEquivZMod p ℓ)‖

private def modeLeft (S : Finset (ZMod p)) (ℓ : Fin p) : ℂ :=
  (Real.sqrt (modeAmp S ℓ) : ℂ)

private def modeRight (S : Finset (ZMod p)) (ℓ : Fin p) : ℂ :=
  if modeAmp S ℓ = 0 then 0
  else centeredFourier S (finEquivZMod p ℓ) / (Real.sqrt (modeAmp S ℓ) : ℂ)

private theorem modeLeft_mul_modeRight (S : Finset (ZMod p)) (ℓ : Fin p) :
    modeLeft S ℓ * modeRight S ℓ = centeredFourier S (finEquivZMod p ℓ) := by
  unfold modeLeft modeRight
  by_cases h : modeAmp S ℓ = 0
  · rw [ite_eq_left h, mul_zero]
    exact (norm_eq_zero.mp h).symm
  · rw [ite_eq_right h]
    have hpos : 0 < modeAmp S ℓ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have hne : (Real.sqrt (modeAmp S ℓ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    exact mul_div_cancel₀ _ hne

private theorem norm_sq_modeLeft (S : Finset (ZMod p)) (ℓ : Fin p) :
    ‖modeLeft S ℓ‖ ^ 2 = modeAmp S ℓ := by
  unfold modeLeft modeAmp
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (norm_nonneg _)]

private theorem norm_sq_modeRight (S : Finset (ZMod p)) (ℓ : Fin p) :
    ‖modeRight S ℓ‖ ^ 2 = modeAmp S ℓ := by
  unfold modeRight
  by_cases h : modeAmp S ℓ = 0
  · simp [h]
  · rw [ite_eq_right h, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow]
    have hsq : Real.sqrt (modeAmp S ℓ) ^ 2 = modeAmp S ℓ :=
      Real.sq_sqrt (by unfold modeAmp; positivity)
    rw [hsq]
    change modeAmp S ℓ ^ 2 / modeAmp S ℓ = modeAmp S ℓ
    field_simp

private def basisLeft (ℓ i : Fin p) : ℂ :=
  ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (finEquivZMod p ℓ * finEquivZMod p i)

private def basisRight (ℓ j : Fin p) : ℂ :=
  ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(finEquivZMod p ℓ * finEquivZMod p j))

private theorem basis_fourier_entry (S : Finset (ZMod p)) (hS : S.Nonempty) (i j : Fin p) :
    (∑ ℓ : Fin p, modeLeft S ℓ * modeRight S ℓ * basisLeft ℓ i * basisRight ℓ j) =
      (centeredCirculant S (finEquivZMod p i) (finEquivZMod p j) : ℂ) := by
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hsq : ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ((Real.sqrt p : ℝ) : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hp, Complex.ofReal_natCast]
  rw [centeredCirculant_fourier_entry S hS, ← (finEquivZMod p).sum_comp, mul_sum]
  apply sum_congr rfl
  intro ℓ _
  rw [modeLeft_mul_modeRight]
  unfold basisLeft basisRight
  calc
    centeredFourier S (finEquivZMod p ℓ) *
        (((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (finEquivZMod p ℓ * finEquivZMod p i)) *
        (((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(finEquivZMod p ℓ * finEquivZMod p j))) =
      (((Real.sqrt p : ℝ) : ℂ)⁻¹ * ((Real.sqrt p : ℝ) : ℂ)⁻¹) *
        (centeredFourier S (finEquivZMod p ℓ) *
          ZMod.stdAddChar (finEquivZMod p ℓ * finEquivZMod p i) *
          ZMod.stdAddChar (-(finEquivZMod p ℓ * finEquivZMod p j))) := by ring
    _ = _ := by rw [hsq]

private theorem sum_basisLeft_eq_zero {ℓ : Fin p} (hℓ : finEquivZMod p ℓ ≠ 0) :
    (∑ i : Fin p, basisLeft ℓ i) = 0 := by
  unfold basisLeft
  rw [← mul_sum, (finEquivZMod p).sum_comp (fun z => ZMod.stdAddChar (finEquivZMod p ℓ * z)),
    standardCharacter_sum, ite_eq_right hℓ, mul_zero]

private theorem sum_basisRight_eq_zero {ℓ : Fin p} (hℓ : finEquivZMod p ℓ ≠ 0) :
    (∑ j : Fin p, basisRight ℓ j) = 0 := by
  unfold basisRight
  have hneg : -finEquivZMod p ℓ ≠ 0 := neg_ne_zero.mpr hℓ
  simp_rw [← neg_mul]
  rw [← mul_sum, (finEquivZMod p).sum_comp (fun z => ZMod.stdAddChar (-finEquivZMod p ℓ * z)),
    standardCharacter_sum, ite_eq_right hneg, mul_zero]

private theorem basisLeft_orthonormal (ℓ₁ ℓ₂ : Fin p) :
    (∑ i : Fin p, basisLeft ℓ₁ i * conj (basisLeft ℓ₂ i)) = if ℓ₁ = ℓ₂ then 1 else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hsq : ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ((Real.sqrt p : ℝ) : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hp, Complex.ofReal_natCast]
  unfold basisLeft
  simp_rw [map_mul, map_inv₀, Complex.conj_ofReal]
  have hrew (i : Fin p) :
      ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (finEquivZMod p ℓ₁ * finEquivZMod p i) *
        (((Real.sqrt p : ℝ) : ℂ)⁻¹ * conj (ZMod.stdAddChar (finEquivZMod p ℓ₂ * finEquivZMod p i))) =
      (p : ℂ)⁻¹ * (ZMod.stdAddChar (finEquivZMod p i * finEquivZMod p ℓ₁) *
        conj (ZMod.stdAddChar (finEquivZMod p i * finEquivZMod p ℓ₂))) := by
    rw [mul_comm (finEquivZMod p ℓ₁), mul_comm (finEquivZMod p ℓ₂)]
    linear_combination (ZMod.stdAddChar (finEquivZMod p i * finEquivZMod p ℓ₁) *
      conj (ZMod.stdAddChar (finEquivZMod p i * finEquivZMod p ℓ₂))) * hsq
  simp_rw [hrew, ← mul_sum]
  rw [(finEquivZMod p).sum_comp (fun z =>
    ZMod.stdAddChar (z * finEquivZMod p ℓ₁) * conj (ZMod.stdAddChar (z * finEquivZMod p ℓ₂))),
    character_orthogonality]
  by_cases h : ℓ₁ = ℓ₂
  · subst ℓ₂
    simp [inv_mul_cancel₀ hp0]
  · have hne : finEquivZMod p ℓ₁ ≠ finEquivZMod p ℓ₂ := fun he => h ((finEquivZMod p).injective he)
    simp [h, hne]

private theorem basisRight_orthonormal (ℓ₁ ℓ₂ : Fin p) :
    (∑ j : Fin p, basisRight ℓ₁ j * conj (basisRight ℓ₂ j)) = if ℓ₁ = ℓ₂ then 1 else 0 := by
  have hconj (ℓ j : Fin p) : basisRight ℓ j = conj (basisLeft ℓ j) := by
    unfold basisRight basisLeft
    rw [map_mul, map_inv₀, Complex.conj_ofReal, standardCharacter_neg]
  have hterm (j : Fin p) :
      basisRight ℓ₁ j * conj (basisRight ℓ₂ j) = basisLeft ℓ₂ j * conj (basisLeft ℓ₁ j) := by
    rw [hconj, hconj, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  simp_rw [hterm]
  rw [basisLeft_orthonormal]
  by_cases h : ℓ₁ = ℓ₂
  · subst ℓ₂; simp
  · simp [h, Ne.symm h]

private theorem norm_sq_sum_basisLeft (c : Fin p → ℂ) :
    (∑ i : Fin p, ‖∑ ℓ : Fin p, c ℓ * basisLeft ℓ i‖ ^ 2) = ∑ ℓ : Fin p, ‖c ℓ‖ ^ 2 := by
  have hnorm (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * conj z := (RCLike.mul_conj z).symm
  apply Complex.ofReal_injective
  push_cast
  simp_rw [hnorm, map_sum, Finset.sum_mul_sum]
  rw [sum_comm]
  calc
    (∑ ℓ₁ : Fin p, ∑ i : Fin p, ∑ ℓ₂ : Fin p,
        (c ℓ₁ * basisLeft ℓ₁ i) * conj (c ℓ₂ * basisLeft ℓ₂ i)) =
      ∑ ℓ₁ : Fin p, ∑ ℓ₂ : Fin p, (c ℓ₁ * conj (c ℓ₂)) *
        ∑ i : Fin p, basisLeft ℓ₁ i * conj (basisLeft ℓ₂ i) := by
      apply sum_congr rfl
      intro ℓ₁ _
      rw [sum_comm]
      apply sum_congr rfl
      intro ℓ₂ _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [map_mul]
      ring
    _ = ∑ ℓ : Fin p, c ℓ * conj (c ℓ) := by
      simp_rw [basisLeft_orthonormal]
      simp
    _ = _ := rfl

private theorem norm_sq_sum_basisRight (c : Fin p → ℂ) :
    (∑ j : Fin p, ‖∑ ℓ : Fin p, c ℓ * basisRight ℓ j‖ ^ 2) = ∑ ℓ : Fin p, ‖c ℓ‖ ^ 2 := by
  have hnorm (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * conj z := (RCLike.mul_conj z).symm
  apply Complex.ofReal_injective
  push_cast
  simp_rw [hnorm, map_sum, Finset.sum_mul_sum]
  rw [sum_comm]
  calc
    (∑ ℓ₁ : Fin p, ∑ j : Fin p, ∑ ℓ₂ : Fin p,
        (c ℓ₁ * basisRight ℓ₁ j) * conj (c ℓ₂ * basisRight ℓ₂ j)) =
      ∑ ℓ₁ : Fin p, ∑ ℓ₂ : Fin p, (c ℓ₁ * conj (c ℓ₂)) *
        ∑ j : Fin p, basisRight ℓ₁ j * conj (basisRight ℓ₂ j) := by
      apply sum_congr rfl
      intro ℓ₁ _
      rw [sum_comm]
      apply sum_congr rfl
      intro ℓ₂ _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [map_mul]
      ring
    _ = ∑ ℓ : Fin p, c ℓ * conj (c ℓ) := by
      simp_rw [basisRight_orthonormal]
      simp
    _ = _ := rfl

private def fourierVecX {m : ℕ} (S : Finset (ZMod p)) (x : Fin p → ℝ)
    (k : Fin p → ZMod (m + 1)) (i : Fin p) : ℂ :=
  ∑ ℓ : Fin p, (modeLeft S ℓ * (Real.sqrt (x ℓ) : ℂ) * ZMod.stdAddChar (k ℓ)) * basisLeft ℓ i

private def fourierVecY {m : ℕ} (S : Finset (ZMod p)) (x : Fin p → ℝ)
    (k : Fin p → ZMod (m + 1)) (j : Fin p) : ℂ :=
  ∑ ℓ : Fin p, (modeRight S ℓ * (Real.sqrt (x ℓ) : ℂ) * ZMod.stdAddChar (-k ℓ)) * basisRight ℓ j

private theorem sum_fourierVecX {m : ℕ} (S : Finset (ZMod p)) (x : Fin p → ℝ)
    (k : Fin p → ZMod (m + 1)) : (∑ i : Fin p, fourierVecX S x k i) = 0 := by
  unfold fourierVecX
  rw [sum_comm]
  apply sum_eq_zero
  intro ℓ _
  rw [← mul_sum]
  by_cases h0 : finEquivZMod p ℓ = 0
  · have hm0 : modeAmp S ℓ = 0 := by simp [modeAmp, h0, centeredFourier]
    simp [modeLeft, hm0]
  · rw [sum_basisLeft_eq_zero h0, mul_zero]

private theorem sum_fourierVecY {m : ℕ} (S : Finset (ZMod p)) (x : Fin p → ℝ)
    (k : Fin p → ZMod (m + 1)) : (∑ j : Fin p, fourierVecY S x k j) = 0 := by
  unfold fourierVecY
  rw [sum_comm]
  apply sum_eq_zero
  intro ℓ _
  rw [← mul_sum]
  by_cases h0 : finEquivZMod p ℓ = 0
  · have hm0 : modeAmp S ℓ = 0 := by simp [modeAmp, h0, centeredFourier]
    simp [modeRight, hm0]
  · rw [sum_basisRight_eq_zero h0, mul_zero]

private theorem norm_sq_fourierVecX {m : ℕ} (S : Finset (ZMod p)) {x : Fin p → ℝ}
    (hx : ∀ ℓ, 0 ≤ x ℓ) (k : Fin p → ZMod (m + 1)) :
    (∑ i : Fin p, ‖fourierVecX S x k i‖ ^ 2) = ∑ ℓ : Fin p, modeAmp S ℓ * x ℓ := by
  unfold fourierVecX
  rw [norm_sq_sum_basisLeft]
  apply sum_congr rfl
  intro ℓ _
  have hchar : ‖ZMod.stdAddChar (k ℓ)‖ = 1 := by simp [ZMod.stdAddChar_apply]
  rw [norm_mul, norm_mul, hchar, mul_one, mul_pow, norm_sq_modeLeft,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hx ℓ)]

private theorem norm_sq_fourierVecY {m : ℕ} (S : Finset (ZMod p)) {x : Fin p → ℝ}
    (hx : ∀ ℓ, 0 ≤ x ℓ) (k : Fin p → ZMod (m + 1)) :
    (∑ j : Fin p, ‖fourierVecY S x k j‖ ^ 2) = ∑ ℓ : Fin p, modeAmp S ℓ * x ℓ := by
  unfold fourierVecY
  rw [norm_sq_sum_basisRight]
  apply sum_congr rfl
  intro ℓ _
  have hchar : ‖ZMod.stdAddChar (-k ℓ)‖ = 1 := by simp [ZMod.stdAddChar_apply]
  rw [norm_mul, norm_mul, hchar, mul_one, mul_pow, norm_sq_modeRight,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hx ℓ)]

private def wordFactorX {m : ℕ} (S : Finset (ZMod p)) (ℓ : Fin m → Fin p) : ℂ :=
  (∏ t : Fin m, modeLeft S (ℓ t)) * ∑ φ : Fin m ↪ Fin p, ∏ t : Fin m, basisLeft (ℓ t) (φ t)

private def wordFactorY {m : ℕ} (S : Finset (ZMod p)) (ℓ : Fin m → Fin p) : ℂ :=
  (∏ t : Fin m, modeRight S (ℓ t)) * ∑ ψ : Fin m ↪ Fin p, ∏ t : Fin m, basisRight (ℓ t) (ψ t)

private theorem wordFactorY_comp_perm {m : ℕ} (S : Finset (ZMod p)) (ℓ : Fin m → Fin p)
    (π : Equiv.Perm (Fin m)) : wordFactorY S (ℓ ∘ π) = wordFactorY S ℓ := by
  unfold wordFactorY
  congr 1
  · exact Equiv.prod_comp π (fun t => modeRight S (ℓ t))
  · apply Fintype.sum_equiv (π.embeddingCongr (Equiv.refl (Fin p)))
    intro ψ
    symm
    refine (Equiv.prod_comp π (fun s => basisRight (ℓ s) (ψ (π.symm s)))).symm.trans ?_
    apply prod_congr rfl
    intro t _
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

private theorem coeff_fourierVecX_expand {m : ℕ} (S : Finset (ZMod p)) (x : Fin p → ℝ)
    (k : Fin p → ZMod (m + 1)) :
    (m.factorial : ℂ) * (productPolynomial (fourierVecX S x k)).coeff m =
      ∑ ℓ : Fin m → Fin p,
        (∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ c) *
        (∏ c : Fin p, ZMod.stdAddChar ((wordMult ℓ c : ZMod (m + 1)) * k c)) *
        wordFactorX S ℓ := by
  rw [factorial_mul_productPolynomial_coeff]
  have hterm (φ : Fin m ↪ Fin p) :
      (∏ t : Fin m, fourierVecX S x k (φ t)) =
        ∑ ℓ : Fin m → Fin p,
          ((∏ t : Fin m, (Real.sqrt (x (ℓ t)) : ℂ)) *
            (∏ t : Fin m, ZMod.stdAddChar (k (ℓ t))) *
            (∏ t : Fin m, modeLeft S (ℓ t))) *
          (∏ t : Fin m, basisLeft (ℓ t) (φ t)) := by
    unfold fourierVecX
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro ℓ _
    simp only [Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro ℓ _
  rw [← mul_sum]
  have hrad : (∏ t : Fin m, (Real.sqrt (x (ℓ t)) : ℂ)) =
      ∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ c :=
    prod_eq_prod_pow_wordMult ℓ (fun c => (Real.sqrt (x c) : ℂ))
  have hph : (∏ t : Fin m, ZMod.stdAddChar (k (ℓ t))) =
      ∏ c : Fin p, ZMod.stdAddChar ((wordMult ℓ c : ZMod (m + 1)) * k c) := by
    rw [prod_eq_prod_pow_wordMult ℓ (fun c => ZMod.stdAddChar (k c))]
    apply prod_congr rfl
    intro c _
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  rw [hrad, hph]
  unfold wordFactorX
  ring

private theorem coeff_fourierVecY_expand {m : ℕ} (S : Finset (ZMod p)) (x : Fin p → ℝ)
    (k : Fin p → ZMod (m + 1)) :
    (m.factorial : ℂ) * (productPolynomial (fourierVecY S x k)).coeff m =
      ∑ ℓ : Fin m → Fin p,
        (∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ c) *
        (∏ c : Fin p, ZMod.stdAddChar (-((wordMult ℓ c : ZMod (m + 1)) * k c))) *
        wordFactorY S ℓ := by
  rw [factorial_mul_productPolynomial_coeff]
  have hterm (ψ : Fin m ↪ Fin p) :
      (∏ t : Fin m, fourierVecY S x k (ψ t)) =
        ∑ ℓ : Fin m → Fin p,
          ((∏ t : Fin m, (Real.sqrt (x (ℓ t)) : ℂ)) *
            (∏ t : Fin m, ZMod.stdAddChar (-k (ℓ t))) *
            (∏ t : Fin m, modeRight S (ℓ t))) *
          (∏ t : Fin m, basisRight (ℓ t) (ψ t)) := by
    unfold fourierVecY
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro ℓ _
    simp only [Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro ℓ _
  rw [← mul_sum]
  have hrad : (∏ t : Fin m, (Real.sqrt (x (ℓ t)) : ℂ)) =
      ∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ c :=
    prod_eq_prod_pow_wordMult ℓ (fun c => (Real.sqrt (x c) : ℂ))
  have hph : (∏ t : Fin m, ZMod.stdAddChar (-k (ℓ t))) =
      ∏ c : Fin p, ZMod.stdAddChar (-((wordMult ℓ c : ZMod (m + 1)) * k c)) := by
    rw [prod_eq_prod_pow_wordMult ℓ (fun c => ZMod.stdAddChar (-k c))]
    apply prod_congr rfl
    intro c _
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_neg]
  rw [hrad, hph]
  unfold wordFactorY
  ring

private def phaseAvgPoly (m : ℕ) (S : Finset (ZMod p)) (x : Fin p → ℝ) : ℂ :=
  (((m + 1 : ℕ) : ℂ)⁻¹ ^ p) *
    ∑ k : Fin p → ZMod (m + 1),
      (productPolynomial (fourierVecX S x k)).coeff m *
      (productPolynomial (fourierVecY S x k)).coeff m

private theorem phaseAvgPoly_eq_monomials (m : ℕ) (S : Finset (ZMod p)) {x : Fin p → ℝ}
    (hx : ∀ c, 0 ≤ x c) :
    phaseAvgPoly m S x =
      ∑ pair : (Fin m → Fin p) × (Fin m → Fin p),
        (if wordMult pair.1 = wordMult pair.2 then
          wordFactorX S pair.1 * wordFactorY S pair.2 / ((m.factorial : ℂ) ^ 2) else 0) *
        ((∏ c : Fin p, x c ^ wordMult pair.1 c : ℝ) : ℂ) := by
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hfac2 : (m.factorial : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hfac
  apply mul_left_cancel₀ hfac2
  unfold phaseAvgPoly
  have hscale : (m.factorial : ℂ) ^ 2 *
      ((((m + 1 : ℕ) : ℂ)⁻¹ ^ p) *
        ∑ k : Fin p → ZMod (m + 1),
          (productPolynomial (fourierVecX S x k)).coeff m *
          (productPolynomial (fourierVecY S x k)).coeff m) =
      (((m + 1 : ℕ) : ℂ)⁻¹ ^ p) *
        ∑ k : Fin p → ZMod (m + 1),
          ((m.factorial : ℂ) * (productPolynomial (fourierVecX S x k)).coeff m) *
          ((m.factorial : ℂ) * (productPolynomial (fourierVecY S x k)).coeff m) := by
    rw [← mul_assoc, mul_comm ((m.factorial : ℂ) ^ 2), mul_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro k _
    ring
  rw [hscale]
  simp_rw [coeff_fourierVecX_expand, coeff_fourierVecY_expand, Finset.sum_mul_sum]
  have hswap :
      (∑ k : Fin p → ZMod (m + 1), ∑ ℓ₁ : Fin m → Fin p, ∑ ℓ₂ : Fin m → Fin p,
        ((∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₁ c) *
          (∏ c : Fin p, ZMod.stdAddChar ((wordMult ℓ₁ c : ZMod (m + 1)) * k c)) *
          wordFactorX S ℓ₁) *
        ((∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₂ c) *
          (∏ c : Fin p, ZMod.stdAddChar (-((wordMult ℓ₂ c : ZMod (m + 1)) * k c))) *
          wordFactorY S ℓ₂)) =
      ∑ pair : (Fin m → Fin p) × (Fin m → Fin p), ∑ k : Fin p → ZMod (m + 1),
        ((∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult pair.1 c) *
          (∏ c : Fin p, ZMod.stdAddChar ((wordMult pair.1 c : ZMod (m + 1)) * k c)) *
          wordFactorX S pair.1) *
        ((∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult pair.2 c) *
          (∏ c : Fin p, ZMod.stdAddChar (-((wordMult pair.2 c : ZMod (m + 1)) * k c))) *
          wordFactorY S pair.2) := by
    rw [Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro ℓ₁ _
    exact sum_comm
  rw [hswap, mul_sum, mul_sum]
  apply sum_congr rfl
  intro pair _
  let ℓ₁ := pair.1
  let ℓ₂ := pair.2
  have hchar (k : Fin p → ZMod (m + 1)) :
      ((∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₁ c) *
        (∏ c : Fin p, ZMod.stdAddChar ((wordMult ℓ₁ c : ZMod (m + 1)) * k c)) *
        wordFactorX S ℓ₁) *
      ((∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₂ c) *
        (∏ c : Fin p, ZMod.stdAddChar (-((wordMult ℓ₂ c : ZMod (m + 1)) * k c))) *
        wordFactorY S ℓ₂) =
      (wordFactorX S ℓ₁ * wordFactorY S ℓ₂ *
        ((∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₁ c) *
          (∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₂ c))) *
      (∏ c : Fin p, ZMod.stdAddChar
        (((wordMult ℓ₁ c : ZMod (m + 1)) - (wordMult ℓ₂ c : ZMod (m + 1))) * k c)) := by
    have hprod :
        (∏ c : Fin p, ZMod.stdAddChar ((wordMult ℓ₁ c : ZMod (m + 1)) * k c)) *
        (∏ c : Fin p, ZMod.stdAddChar (-((wordMult ℓ₂ c : ZMod (m + 1)) * k c))) =
        ∏ c : Fin p, ZMod.stdAddChar
          (((wordMult ℓ₁ c : ZMod (m + 1)) - (wordMult ℓ₂ c : ZMod (m + 1))) * k c) := by
      rw [← Finset.prod_mul_distrib]
      apply prod_congr rfl
      intro c _
      rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, sub_mul]
    linear_combination (wordFactorX S ℓ₁ * wordFactorY S ℓ₂ *
      ((∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₁ c) *
        (∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₂ c))) * hprod
  dsimp only [ℓ₁, ℓ₂] at hchar
  simp_rw [hchar]
  rw [← mul_sum]
  have horth := phase_orthogonality (N := m + 1) (wordMult ℓ₁) (wordMult ℓ₂)
    (wordMult_lt_succ ℓ₁) (wordMult_lt_succ ℓ₂)
  rw [show (((m + 1 : ℕ) : ℂ)⁻¹ ^ p) *
      (wordFactorX S ℓ₁ * wordFactorY S ℓ₂ *
        ((∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₁ c) *
          (∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₂ c)) *
        ∑ k : Fin p → ZMod (m + 1), ∏ c : Fin p, ZMod.stdAddChar
          (((wordMult ℓ₁ c : ZMod (m + 1)) - (wordMult ℓ₂ c : ZMod (m + 1))) * k c)) =
      (wordFactorX S ℓ₁ * wordFactorY S ℓ₂ *
        ((∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₁ c) *
          (∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₂ c))) *
      ((((m + 1 : ℕ) : ℂ)⁻¹ ^ p) *
        ∑ k : Fin p → ZMod (m + 1), ∏ c : Fin p, ZMod.stdAddChar
          (((wordMult ℓ₁ c : ZMod (m + 1)) - (wordMult ℓ₂ c : ZMod (m + 1))) * k c)) by ring]
  rw [horth]
  by_cases h : wordMult ℓ₁ = wordMult ℓ₂
  · rw [ite_eq_left h, ite_eq_left h, mul_one, ← h]
    have hrad : (∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₁ c) *
        (∏ c : Fin p, (Real.sqrt (x c) : ℂ) ^ wordMult ℓ₁ c) =
        ((∏ c : Fin p, x c ^ wordMult ℓ₁ c : ℝ) : ℂ) := by
      rw [← Finset.prod_mul_distrib, Complex.ofReal_prod]
      apply prod_congr rfl
      intro c _
      rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (hx c), Complex.ofReal_pow]
    rw [hrad, ← mul_assoc, mul_div_cancel₀ _ hfac2]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_mul, mul_zero]

private theorem sum_wordFactor_diagonal_eq_rookCoefficient (S : Finset (ZMod p))
    (hS : S.Nonempty) (m : ℕ) :
    (∑ ℓ : Fin m → Fin p, wordFactorX S ℓ * wordFactorY S ℓ) / (m.factorial : ℂ) =
      (rookCoefficient (centeredCirculant S) m : ℂ) := by
  unfold rookCoefficient
  push_cast
  congr 1
  have hreindex :
      (∑ x : Fin m ↪ ZMod p, ∑ y : Fin m ↪ ZMod p,
        ∏ t : Fin m, (centeredCirculant S (x t) (y t) : ℂ)) =
      ∑ φ : Fin m ↪ Fin p, ∑ ψ : Fin m ↪ Fin p,
        ∏ t : Fin m, (centeredCirculant S (finEquivZMod p (φ t)) (finEquivZMod p (ψ t)) : ℂ) := by
    symm
    apply Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl (Fin m)) (finEquivZMod p))
    intro φ
    apply Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl (Fin m)) (finEquivZMod p))
    intro ψ
    rfl
  rw [hreindex]
  simp_rw [← basis_fourier_entry S hS]
  have hprod (φ ψ : Fin m ↪ Fin p) :
      (∏ t : Fin m, ∑ ℓ : Fin p, modeLeft S ℓ * modeRight S ℓ * basisLeft ℓ (φ t) * basisRight ℓ (ψ t)) =
      ∑ ℓ : Fin m → Fin p,
        ((∏ t : Fin m, modeLeft S (ℓ t)) * (∏ t : Fin m, basisLeft (ℓ t) (φ t))) *
        ((∏ t : Fin m, modeRight S (ℓ t)) * (∏ t : Fin m, basisRight (ℓ t) (ψ t))) := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro ℓ _
    simp only [Finset.prod_mul_distrib]
    ring
  simp_rw [hprod]
  calc
    (∑ ℓ : Fin m → Fin p, wordFactorX S ℓ * wordFactorY S ℓ) =
      ∑ ℓ : Fin m → Fin p, ∑ φ : Fin m ↪ Fin p, ∑ ψ : Fin m ↪ Fin p,
        ((∏ t : Fin m, modeLeft S (ℓ t)) * (∏ t : Fin m, basisLeft (ℓ t) (φ t))) *
        ((∏ t : Fin m, modeRight S (ℓ t)) * (∏ t : Fin m, basisRight (ℓ t) (ψ t))) := by
      apply sum_congr rfl
      intro ℓ _
      unfold wordFactorX wordFactorY
      rw [mul_sum, mul_sum, Finset.sum_mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro φ _
      rw [sum_comm]

private theorem expMomentOp_phaseAvgPoly_re (S : Finset (ZMod p)) (hS : S.Nonempty) (m : ℕ) :
    let a : (Fin m → Fin p) × (Fin m → Fin p) → ℝ := fun pair =>
      if wordMult pair.1 = wordMult pair.2 then
        (wordFactorX S pair.1 * wordFactorY S pair.2 / ((m.factorial : ℂ) ^ 2)).re
      else 0
    let d : (Fin m → Fin p) × (Fin m → Fin p) → Fin p → ℕ := fun pair c => wordMult pair.1 c
    expMomentOp (monomialSum a d) = rookCoefficient (centeredCirculant S) m := by
  intro a d
  rw [expMomentOp_monomialSum]
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hcomplex :
      (∑ pair : (Fin m → Fin p) × (Fin m → Fin p),
        (if wordMult pair.1 = wordMult pair.2 then
          wordFactorX S pair.1 * wordFactorY S pair.2 / ((m.factorial : ℂ) ^ 2) else 0) *
        (∏ c : Fin p, ((wordMult pair.1 c).factorial : ℂ))) =
      (rookCoefficient (centeredCirculant S) m : ℂ) := by
    rw [Fintype.sum_prod_type]
    have hinner (ℓ₁ : Fin m → Fin p) :
        (∑ ℓ₂ : Fin m → Fin p,
          (if wordMult ℓ₁ = wordMult ℓ₂ then
            wordFactorX S ℓ₁ * wordFactorY S ℓ₂ / ((m.factorial : ℂ) ^ 2) else 0) *
          (∏ c : Fin p, ((wordMult ℓ₁ c).factorial : ℂ))) =
        wordFactorX S ℓ₁ * wordFactorY S ℓ₁ / (m.factorial : ℂ) := by
      have hterm (ℓ₂ : Fin m → Fin p) :
          (if wordMult ℓ₁ = wordMult ℓ₂ then
            wordFactorX S ℓ₁ * wordFactorY S ℓ₂ / ((m.factorial : ℂ) ^ 2) else 0) *
          (∏ c : Fin p, ((wordMult ℓ₁ c).factorial : ℂ)) =
          ((univ.filter fun π : Equiv.Perm (Fin m) => ∀ t, ℓ₁ (π t) = ℓ₂ t).card : ℂ) *
            (wordFactorX S ℓ₁ * wordFactorY S ℓ₂ / ((m.factorial : ℂ) ^ 2)) := by
        rw [card_perm_comp_eq]
        by_cases h : wordMult ℓ₁ = wordMult ℓ₂ <;> simp [h, mul_comm]
      simp_rw [hterm]
      have hfiber :
          (∑ ℓ₂ : Fin m → Fin p,
            ((univ.filter fun π : Equiv.Perm (Fin m) => ∀ t, ℓ₁ (π t) = ℓ₂ t).card : ℂ) *
              (wordFactorX S ℓ₁ * wordFactorY S ℓ₂ / ((m.factorial : ℂ) ^ 2))) =
          ∑ π : Equiv.Perm (Fin m),
            (wordFactorX S ℓ₁ * wordFactorY S (ℓ₁ ∘ π) / ((m.factorial : ℂ) ^ 2)) := by
        symm
        rw [← sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin m) => ℓ₁ ∘ π)
          (t := univ) (fun _ _ => mem_univ _)]
        apply sum_congr rfl
        intro ℓ₂ _
        have hfeq : (univ.filter fun π : Equiv.Perm (Fin m) => (ℓ₁ ∘ π) = ℓ₂) =
            (univ.filter fun π : Equiv.Perm (Fin m) => ∀ t, ℓ₁ (π t) = ℓ₂ t) := by
          ext π
          simp [funext_iff]
        rw [sum_congr rfl fun π hπ => by rw [(mem_filter.mp hπ).2], hfeq, sum_const, nsmul_eq_mul]
      rw [hfiber]
      simp_rw [wordFactorY_comp_perm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, pow_two]
      field_simp
    simp_rw [hinner, ← sum_div]
    exact sum_wordFactor_diagonal_eq_rookCoefficient S hS m
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  rw [← hre]
  apply sum_congr rfl
  intro pair _
  have hnat : (∏ c : Fin p, ((wordMult pair.1 c).factorial : ℂ)) =
      ((∏ c : Fin p, ((wordMult pair.1 c).factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hmul_re (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by simp [Complex.mul_re]
  rw [hnat, hmul_re]
  dsimp only [a, d]
  by_cases h : wordMult pair.1 = wordMult pair.2
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, Complex.zero_re]

private theorem norm_phaseAvgPoly_le {m : ℕ} (hm : m ≤ p) (S : Finset (ZMod p))
    {x : Fin p → ℝ} (hx : ∀ c, 0 ≤ x c) :
    rookNormalization p m * ‖phaseAvgPoly m S x‖ ≤
      (p + 1 : ℝ) * (∑ ℓ : Fin p, modeAmp S ℓ * x ℓ) ^ m / (m.factorial : ℝ) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hNpos : 0 < ((m + 1 : ℕ) : ℝ) ^ p := by positivity
  unfold phaseAvgPoly
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have hsum :
      rookNormalization p m *
        ((((m + 1 : ℕ) : ℝ)⁻¹ ^ p) *
          ‖∑ k : Fin p → ZMod (m + 1),
            (productPolynomial (fourierVecX S x k)).coeff m *
            (productPolynomial (fourierVecY S x k)).coeff m‖) ≤
      (((m + 1 : ℕ) : ℝ)⁻¹ ^ p) *
        ∑ k : Fin p → ZMod (m + 1),
          (p + 1 : ℝ) * (∑ ℓ : Fin p, modeAmp S ℓ * x ℓ) ^ m / (m.factorial : ℝ) := by
    rw [← mul_assoc, mul_comm (rookNormalization p m), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_comm]
    calc
      ‖∑ k : Fin p → ZMod (m + 1),
          (productPolynomial (fourierVecX S x k)).coeff m *
          (productPolynomial (fourierVecY S x k)).coeff m‖ * rookNormalization p m ≤
        (∑ k : Fin p → ZMod (m + 1),
          ‖(productPolynomial (fourierVecX S x k)).coeff m *
            (productPolynomial (fourierVecY S x k)).coeff m‖) * rookNormalization p m :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (rookNormalization_nonneg p m)
      _ = ∑ k : Fin p → ZMod (m + 1),
          rookNormalization p m *
            ‖(productPolynomial (fourierVecX S x k)).coeff m *
              (productPolynomial (fourierVecY S x k)).coeff m‖ := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro k _
        exact weighted_product_coeff_le hp hm (fourierVecX S x k) (fourierVecY S x k)
          (sum_fourierVecX S x k) (sum_fourierVecY S x k)
          (norm_sq_fourierVecX S hx k) (norm_sq_fourierVecY S hx k)
  refine hsum.trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]

private theorem sum_word_mul_fiber_factorials {m p : ℕ} (w : Fin p → ℝ) :
    (∑ h : Fin m → Fin p, (∏ t : Fin m, w (h t)) * ∏ c : Fin p, ((wordMult h c).factorial : ℝ)) =
      (m.factorial : ℝ) * ∑ r : WordMultiplicities (Fin p) (Fintype.card (Fin m)),
        ∏ c : Fin p, w c ^ (r.1 c : ℕ) := by
  have hcard_univ (T : Type) (inst : Fintype T) : (@Finset.univ T inst).card = Nat.card T :=
    (@Finset.card_univ T inst).trans (@Nat.card_eq_fintype_card T inst).symm
  have hweights := sum_fiberPermutationWeights (α := Fin m) (ν := Fin p) w
  refine Eq.trans ?_ (hweights.trans ?_)
  · apply sum_congr rfl
    intro h _
    rw [sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    symm
    exact_mod_cast (by
      refine (hcard_univ (∀ c : Fin p, Equiv.Perm {i : Fin m // h i = c}) _).trans ?_
      rw [Nat.card_pi]
      apply prod_congr rfl
      intro c _
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
      unfold wordMult
      rw [← Nat.card_eq_fintype_card])
  · simp only [Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum]
    congr 1
    congr 1
    ext
    simp

private theorem expMomentOp_rhs_eq_wordMultiplicities (S : Finset (ZMod p)) (m : ℕ) :
    let b : (Fin m → Fin p) → ℝ := fun h =>
      (p + 1 : ℝ) / (m.factorial : ℝ) * ∏ t : Fin m, modeAmp S (h t)
    let e : (Fin m → Fin p) → Fin p → ℕ := fun h c => wordMult h c
    expMomentOp (monomialSum b e) =
      (p + 1 : ℝ) * ∑ μ : WordMultiplicities (ZMod p) m,
        ∏ l : ZMod p, ‖centeredFourier S l‖ ^ (μ.1 l : ℕ) := by
  intro b e
  rw [expMomentOp_monomialSum]
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
  have hpull :
      (∑ h : Fin m → Fin p, b h * ∏ c : Fin p, ((e h c).factorial : ℝ)) =
        ((p + 1 : ℝ) / (m.factorial : ℝ)) *
          ∑ h : Fin m → Fin p,
            (∏ t : Fin m, modeAmp S (h t)) * ∏ c : Fin p, ((wordMult h c).factorial : ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro h _
    dsimp only [b, e]
    ring
  rw [hpull, sum_word_mul_fiber_factorials (modeAmp S)]
  have hcancel : ((p + 1 : ℝ) / (m.factorial : ℝ)) *
      ((m.factorial : ℝ) * ∑ r : WordMultiplicities (Fin p) (Fintype.card (Fin m)),
        ∏ c : Fin p, modeAmp S c ^ (r.1 c : ℕ)) =
      (p + 1 : ℝ) * ∑ r : WordMultiplicities (Fin p) (Fintype.card (Fin m)),
        ∏ c : Fin p, modeAmp S c ^ (r.1 c : ℕ) := by
    field_simp
  rw [hcancel]
  congr 1
  let E : WordMultiplicities (Fin p) (Fintype.card (Fin m)) ≃ WordMultiplicities (ZMod p) m :=
    { toFun := fun r => ⟨fun l =>
          ⟨(r.1 ((finEquivZMod p).symm l)).val,
            (r.1 ((finEquivZMod p).symm l)).isLt.trans_eq (by rw [Fintype.card_fin])⟩, by
        rw [← Equiv.sum_comp (finEquivZMod p) (fun l => ((r.1 ((finEquivZMod p).symm l)) : ℕ))]
        simpa [Fintype.card_fin] using r.2⟩
      invFun := fun r => ⟨fun c =>
          ⟨(r.1 (finEquivZMod p c)).val,
            (r.1 (finEquivZMod p c)).isLt.trans_eq (by rw [Fintype.card_fin])⟩, by
        rw [Equiv.sum_comp (finEquivZMod p) (fun l => (r.1 l : ℕ)), Fintype.card_fin]
        exact r.2⟩
      left_inv := fun r => Subtype.ext (funext fun c => Fin.ext (by simp))
      right_inv := fun r => Subtype.ext (funext fun l => Fin.ext (by simp)) }
  refine Fintype.sum_equiv E _ _ fun r => ?_
  symm
  refine (Equiv.prod_comp (finEquivZMod p)
    (fun l => ‖centeredFourier S l‖ ^ (((E r).1 l) : ℕ))).symm.trans ?_
  apply prod_congr rfl
  intro c _
  simp [E, modeAmp]

/-- For every degree up to `p`, the factorially weighted rook coefficient is bounded
by `(p + 1)` times the complete homogeneous Fourier modulus sum. -/
theorem abs_normalized_rookCoefficient_le_wordMultiplicities (S : Finset (ZMod p))
    (hS : S.Nonempty) {m : ℕ} (hm : m ≤ p) :
    rookNormalization p m * |rookCoefficient (centeredCirculant S) m| ≤
      (p + 1 : ℝ) * ∑ μ : WordMultiplicities (ZMod p) m,
        ∏ l : ZMod p, ‖centeredFourier S l‖ ^ (μ.1 l : ℕ) := by
  let aPos : (Fin m → Fin p) × (Fin m → Fin p) → ℝ := fun pair =>
    rookNormalization p m *
      (if wordMult pair.1 = wordMult pair.2 then
        (wordFactorX S pair.1 * wordFactorY S pair.2 / ((m.factorial : ℂ) ^ 2)).re
      else 0)
  let aNeg : (Fin m → Fin p) × (Fin m → Fin p) → ℝ := fun pair => -aPos pair
  let d : (Fin m → Fin p) × (Fin m → Fin p) → Fin p → ℕ := fun pair c => wordMult pair.1 c
  let b : (Fin m → Fin p) → ℝ := fun h =>
    (p + 1 : ℝ) / (m.factorial : ℝ) * ∏ t : Fin m, modeAmp S (h t)
  let e : (Fin m → Fin p) → Fin p → ℕ := fun h c => wordMult h c
  have hrhs_expand (x : Fin p → ℝ) :
      (p + 1 : ℝ) * (∑ ℓ : Fin p, modeAmp S ℓ * x ℓ) ^ m / (m.factorial : ℝ) =
        monomialSum b e x := by
    have hconst : (∑ ℓ : Fin p, modeAmp S ℓ * x ℓ) ^ m =
        ∏ _ : Fin m, ∑ ℓ : Fin p, modeAmp S ℓ * x ℓ := by simp
    have hpow : (∑ ℓ : Fin p, modeAmp S ℓ * x ℓ) ^ m =
        ∑ h : Fin m → Fin p, (∏ t : Fin m, modeAmp S (h t)) * ∏ c : Fin p, x c ^ wordMult h c := by
      rw [hconst, Fintype.prod_sum]
      apply sum_congr rfl
      intro h _
      rw [Finset.prod_mul_distrib, prod_eq_prod_pow_wordMult h x]
    rw [hpow, mul_div_right_comm, mul_sum]
    unfold monomialSum
    apply sum_congr rfl
    intro h _
    dsimp only [b, e]
    ring
  have hlhs_expand (x : Fin p → ℝ) (hx : ∀ c, 0 ≤ x c) :
      rookNormalization p m * (phaseAvgPoly m S x).re = monomialSum aPos d x := by
    have hmul_re (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by simp [Complex.mul_re]
    rw [phaseAvgPoly_eq_monomials m S hx, Complex.re_sum, mul_sum]
    unfold monomialSum
    apply sum_congr rfl
    intro pair _
    rw [hmul_re]
    dsimp only [aPos, d]
    by_cases h : wordMult pair.1 = wordMult pair.2
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h, Complex.zero_re]
      ring
  have hpos_pt (x : Fin p → ℝ) (hx : ∀ c, 0 ≤ x c) :
      monomialSum aPos d x ≤ monomialSum b e x := by
    rw [← hlhs_expand x hx, ← hrhs_expand x]
    refine (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (rookNormalization_nonneg p m)).trans ?_
    exact norm_phaseAvgPoly_le hm S hx
  have hneg_pt (x : Fin p → ℝ) (hx : ∀ c, 0 ≤ x c) :
      monomialSum aNeg d x ≤ monomialSum b e x := by
    have hneg_eq : monomialSum aNeg d x = -(rookNormalization p m * (phaseAvgPoly m S x).re) := by
      rw [hlhs_expand x hx]
      unfold monomialSum
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro pair _
      dsimp only [aNeg]
      ring
    rw [hneg_eq, ← hrhs_expand x, ← mul_neg]
    have hn : -(phaseAvgPoly m S x).re ≤ ‖phaseAvgPoly m S x‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    exact (mul_le_mul_of_nonneg_left hn (rookNormalization_nonneg p m)).trans
      (norm_phaseAvgPoly_le hm S hx)
  have h1 := expMomentOp_monomialSum_le aPos d b e hpos_pt
  have h2 := expMomentOp_monomialSum_le aNeg d b e hneg_pt
  rw [expMomentOp_rhs_eq_wordMultiplicities S m] at h1 h2
  have hevalPos : expMomentOp (monomialSum aPos d) =
      rookNormalization p m * rookCoefficient (centeredCirculant S) m := by
    rw [expMomentOp_monomialSum, ← expMomentOp_phaseAvgPoly_re S hS m,
      expMomentOp_monomialSum, mul_sum]
    apply sum_congr rfl
    intro pair _
    dsimp only [aPos]
    ring
  have hevalNeg : expMomentOp (monomialSum aNeg d) =
      -(rookNormalization p m * rookCoefficient (centeredCirculant S) m) := by
    rw [expMomentOp_monomialSum, ← hevalPos, expMomentOp_monomialSum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro pair _
    dsimp only [aNeg]
    ring
  rw [hevalPos] at h1
  rw [hevalNeg] at h2
  rw [← abs_of_nonneg (rookNormalization_nonneg p m), ← abs_mul]
  exact abs_le.mpr ⟨by linarith, h1⟩

private theorem inv_one_sub_le_exp_four_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 3 / 4) :
    (1 - u)⁻¹ ≤ Real.exp (4 * u) := by
  have hpos : 0 < 1 - u := by linarith
  have hlin : (1 - u)⁻¹ ≤ 1 + 4 * u := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  exact hlin.trans ((add_comm (1 : ℝ) (4 * u)).trans_le (Real.add_one_le_exp (4 * u)))

private theorem sum_centeredFourier_norm_le (S : Finset (ZMod p)) (hS : S.Nonempty)
    (hdense : (p : ℝ) ≤ 3 * S.card) :
    (∑ l : ZMod p, ‖centeredFourier S l‖) ≤ (3 / 2 : ℝ) * Real.sqrt p := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hk : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  let S₁ := ∑ l : ZMod p, ‖centeredFourier S l‖
  let A := S₁ / (p : ℝ)
  have hcs : 0 ≤ ∑ l : ZMod p, (‖centeredFourier S l‖ - A) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hexp (l : ZMod p) :
      (‖centeredFourier S l‖ - A) ^ 2 =
        ‖centeredFourier S l‖ ^ 2 - 2 * A * ‖centeredFourier S l‖ + A ^ 2 := by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul] at hcs
  rw [centeredFourier_parseval hS] at hcs
  have hdiv0 : (p : ℝ) / S.card ≤ 3 := (div_le_iff₀ hk).2 (by linarith)
  have hdiv : (p : ℝ) / S.card - 1 ≤ 2 := by linarith
  have hsq : S₁ ^ 2 ≤ (p : ℝ) * ((p : ℝ) / S.card - 1) := by
    have hA : 2 * A * S₁ - (p : ℝ) * A ^ 2 = S₁ ^ 2 / (p : ℝ) := by
      dsimp only [A]
      field_simp
      ring
    have hsub : S₁ ^ 2 / (p : ℝ) ≤ (p : ℝ) / S.card - 1 := by
      change 0 ≤ (p : ℝ) / S.card - 1 - 2 * A * S₁ + (p : ℝ) * A ^ 2 at hcs
      linarith
    exact ((div_le_iff₀ hp).mp hsub).trans_eq (mul_comm _ _)
  have hsq' : S₁ ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp.le]
    nlinarith
  exact le_of_sq_le_sq hsq' (by positivity)

private theorem wordMultiplicities_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (hs0 : ∀ l, 0 ≤ s l) (hgap : ∀ l, s l ≤ 1 / 2)
    (B : ℝ) (hsum : (∑ l : ι, s l) ≤ (3 / 2 : ℝ) * B) (L p : ℕ) :
    (∑ m ∈ Ioc L p, (p + 1 : ℝ) * ∑ μ : WordMultiplicities ι m, ∏ l : ι, s l ^ (μ.1 l : ℕ)) ≤
      (p + 1 : ℝ) * (2 / 3 : ℝ) ^ (L + 1) * Real.exp (9 * B) := by
  let x (l : ι) : ℝ := (3 / 2 : ℝ) * s l
  have hx0 (l : ι) : 0 ≤ x l := mul_nonneg (by norm_num) (hs0 l)
  have hx1 (l : ι) : x l < 1 := by
    dsimp [x]
    linarith [hgap l]
  have hgeom := hasSum_wordMultiplicities_geometric x hx0 hx1
  let coeff (m : ℕ) : ℝ := ∑ μ : WordMultiplicities ι m, ∏ l : ι, s l ^ (μ.1 l : ℕ)
  have hcoeff_nonneg (m : ℕ) : 0 ≤ coeff m :=
    sum_nonneg fun _ _ => prod_nonneg fun l _ => pow_nonneg (hs0 l) _
  have hscale (m : ℕ) :
      (∑ μ : WordMultiplicities ι m, ∏ l : ι, x l ^ (μ.1 l : ℕ)) =
        (3 / 2 : ℝ) ^ m * coeff m := by
    dsimp only [x, coeff]
    rw [mul_sum]
    apply sum_congr rfl
    intro μ _
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum univ (fun l => (μ.1 l : ℕ)) (3 / 2 : ℝ), μ.2]
  have hgeom' : HasSum (fun m => (3 / 2 : ℝ) ^ m * coeff m) (∏ l : ι, (1 - x l)⁻¹) := by
    refine hgeom.congr_fun fun m => ?_
    refine (hscale m).symm.trans ?_
    congr 1
    ext
    simp
  have hprod_bound : (∏ l : ι, (1 - x l)⁻¹) ≤ Real.exp (9 * B) := by
    calc
      (∏ l : ι, (1 - x l)⁻¹) ≤ ∏ l : ι, Real.exp (4 * x l) := by
        apply Finset.prod_le_prod₀
        · intro l _
          exact inv_nonneg.mpr (sub_nonneg.mpr (hx1 l).le)
        · intro l _
          have hl : x l ≤ 3 / 4 := by
            dsimp [x]
            linarith [hgap l]
          exact inv_one_sub_le_exp_four_mul (hx0 l) hl
      _ = Real.exp (6 * ∑ l : ι, s l) := by
        rw [← Real.exp_sum, mul_sum]
        congr 1
        apply sum_congr rfl
        intro l _
        dsimp only [x]
        ring
      _ ≤ Real.exp (9 * B) := by
        apply Real.exp_le_exp.mpr
        linarith
  have hcancel : (2 / 3 : ℝ) ^ (L + 1) * (3 / 2 : ℝ) ^ (L + 1) = 1 := by
    rw [← mul_pow, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_pow]
  calc
    (∑ m ∈ Ioc L p, (p + 1 : ℝ) * coeff m) = (p + 1 : ℝ) * ∑ m ∈ Ioc L p, coeff m :=
      (mul_sum _ _ _).symm
    _ ≤ (p + 1 : ℝ) * ((2 / 3 : ℝ) ^ (L + 1) * ∑ m ∈ Ioc L p, (3 / 2 : ℝ) ^ m * coeff m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_sum]
      apply sum_le_sum
      intro m hm
      have hLm : L + 1 ≤ m := (mem_Ioc.mp hm).1
      have hpow : (3 / 2 : ℝ) ^ (L + 1) ≤ (3 / 2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) hLm
      calc
        coeff m = ((2 / 3 : ℝ) ^ (L + 1) * (3 / 2 : ℝ) ^ (L + 1)) * coeff m := by
          rw [hcancel, one_mul]
        _ = (2 / 3 : ℝ) ^ (L + 1) * ((3 / 2 : ℝ) ^ (L + 1) * coeff m) := by ring
        _ ≤ (2 / 3 : ℝ) ^ (L + 1) * ((3 / 2 : ℝ) ^ m * coeff m) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (hcoeff_nonneg m)) (by positivity)
    _ ≤ (p + 1 : ℝ) * ((2 / 3 : ℝ) ^ (L + 1) * (∏ l : ι, (1 - x l)⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hgeom'.summable.sum_le_tsum (Ioc L p) fun m _ =>
        mul_nonneg (by positivity) (hcoeff_nonneg m)).trans_eq hgeom'.tsum_eq
    _ ≤ (p + 1 : ℝ) * ((2 / 3 : ℝ) ^ (L + 1) * Real.exp (9 * B)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hprod_bound (by positivity)
    _ = (p + 1 : ℝ) * (2 / 3 : ℝ) ^ (L + 1) * Real.exp (9 * B) := by ring

/-- High-degree rook tail bound for middle-density circulants with spectral bound `1/2`. -/
theorem normalized_rook_gaussian_tail_le (S : Finset (ZMod p)) (hS : S.Nonempty)
    (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) (L : ℕ) :
    (∑ m ∈ Ioc L p, rookNormalization p m * |rookCoefficient (centeredCirculant S) m|) ≤
      (p + 1 : ℝ) * (2 / 3 : ℝ) ^ (L + 1) * Real.exp (9 * Real.sqrt p) := by
  refine (sum_le_sum fun m hm =>
    abs_normalized_rookCoefficient_le_wordMultiplicities S hS (mem_Ioc.mp hm).2).trans ?_
  exact wordMultiplicities_tail_le (fun l => ‖centeredFourier S l‖)
    (fun _ => norm_nonneg _) hgap (Real.sqrt p) (sum_centeredFourier_norm_le S hS hdense) L p

end CirculantMoments

end

end NemethSeberryShu
