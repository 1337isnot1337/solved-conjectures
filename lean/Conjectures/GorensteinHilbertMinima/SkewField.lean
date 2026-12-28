import Mathlib.Algebra.SkewPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.OreLocalization.OreSet
import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A division ring with many elements and centre `k`

`L k` is the field of rational functions over `k` in variables `t a j n`, with the endomorphism
`σ` that sends `t a j n` to `t a j (n + 1)`. `R k` is the skew polynomial ring over `L k`,
in which `s * c = σ c * s`. It is a left Ore domain. Its division ring of left fractions `E k` is
the coefficient ring used for generic linear matrices. An element of `E k` that commutes with
all of `R k` lies in `k`.
-/

namespace GorensteinHilbertMinima

open MvPolynomial nonZeroDivisors

universe u

variable (k : Type u) [Field k]

/-- Polynomials in the variables `t a j n`. -/
abbrev Pol := MvPolynomial (ℕ × ℕ × ℕ) k

/-- The field of rational functions in the variables `t a j n`. -/
abbrev L := FractionRing (Pol k)

/-- The shift on the indices of the variables. -/
def shiftIdx : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x ↦ (x.1, x.2.1, x.2.2 + 1)

lemma shiftIdx_injective : Function.Injective shiftIdx := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [shiftIdx, Prod.mk.injEq] at h ⊢
  omega

lemma algebraMap_inj : Function.Injective (algebraMap (Pol k) (L k)) :=
  IsFractionRing.injective _ _

/-- The shift of the variables, with values in the field. -/
noncomputable def preσ : Pol k →ₐ[k] L k :=
  (IsScalarTower.toAlgHom k (Pol k) (L k)).comp (rename shiftIdx)

lemma preσ_injective : Function.Injective (preσ k) :=
  (algebraMap_inj k).comp (rename_injective _ shiftIdx_injective)

/-- The endomorphism of `L k` that shifts the last index of each variable. -/
noncomputable def σ : L k →ₐ[k] L k := IsFractionRing.liftAlgHom (preσ_injective k)

lemma σ_algebraMap (p : Pol k) :
    σ k (algebraMap _ _ p) = algebraMap _ _ (rename shiftIdx p) :=
  IsFractionRing.lift_algebraMap (preσ_injective k) p

noncomputable instance : MulSemiringAction (Multiplicative ℕ) (L k) where
  smul n x := (σ k)^[n.toAdd] x
  one_smul _ := rfl
  mul_smul _ _ _ := Function.iterate_add_apply _ _ _ _
  smul_zero _ := iterate_map_zero _ _
  smul_add _ := iterate_map_add _ _
  smul_one _ := iterate_map_one _ _
  smul_mul _ := iterate_map_mul _ _

/-- The generic variables of `L k`. -/
noncomputable def t (a j n : ℕ) : L k := algebraMap (Pol k) (L k) (X (a, j, n))

lemma σ_iterate_t (a j n m : ℕ) : (σ k)^[m] (t k a j n) = t k a j (n + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, t, σ_algebraMap, rename_X]
    rfl

lemma σ_iterate_algebraMap (c : k) (m : ℕ) :
    (σ k)^[m] (algebraMap k _ c) = algebraMap k _ c := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, AlgHom.commutes]

/-- An element of `L k` fixed by the shift is a constant. -/
theorem mem_of_σ_eq {w : L k} (h : σ k w = w) : ∃ c : k, algebraMap k _ c = w := by
  classical
  set P : Pol k := IsFractionRing.num (Pol k) w
  set Q : Pol k := (IsFractionRing.den (Pol k) w : (Pol k)⁰).1
  have hQ : Q ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hw : algebraMap _ (L k) P = w * algebraMap _ _ Q := by
    have := IsFractionRing.mk'_num_den (Pol k) w
    rw [IsLocalization.mk'_eq_iff_eq_mul] at this
    exact this
  have hQ' : rename shiftIdx Q ≠ 0 := by
    rw [Ne, ← map_zero (rename shiftIdx : Pol k →ₐ[k] Pol k)]
    exact fun e ↦ hQ (rename_injective _ shiftIdx_injective e)
  have key : P * rename shiftIdx Q = rename shiftIdx P * Q := by
    apply algebraMap_inj k
    have h1 := congrArg (σ k) hw
    rw [map_mul, h, σ_algebraMap, σ_algebraMap] at h1
    rw [map_mul, map_mul, h1, hw]
    ring
  have hcop : IsRelPrime P Q := IsFractionRing.num_den_reduced _ w
  have hdvd : Q ∣ rename shiftIdx Q :=
    hcop.symm.dvd_of_dvd_mul_left ⟨rename shiftIdx P, by rw [key, mul_comm]⟩
  have hdvd' : P ∣ rename shiftIdx P := hcop.dvd_of_dvd_mul_right ⟨_, key.symm⟩
  have const : ∀ p : Pol k, p ∣ rename shiftIdx p → ∃ c, p = C c := by
    intro p hp
    by_cases h0 : p = 0
    · exact ⟨0, by simp [h0]⟩
    obtain ⟨q, hq⟩ := hp
    have hr : rename shiftIdx p ≠ 0 := by
      rw [Ne, ← map_zero (rename shiftIdx : Pol k →ₐ[k] Pol k)]
      exact fun e ↦ h0 (rename_injective _ shiftIdx_injective e)
    have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at hr
    have hdeg := totalDegree_mul_of_isDomain h0 hq0
    have hle := totalDegree_rename_le shiftIdx p
    rw [hq] at hle
    have : q.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at this
    set c := q.coeff 0
    have hc : c ≠ 0 := by rintro e; rw [e, C_0] at this; exact hq0 this
    have hv : p.vars ⊆ p.vars.image shiftIdx := by
      refine subset_trans (subset_of_eq ?_) (vars_rename shiftIdx p)
      rw [hq, this, mul_comm, vars_C_mul _ hc]
    have hv0 : p.vars = ∅ := by
      by_contra hne
      obtain ⟨x, hx, hmin⟩ := p.vars.exists_min_image (fun x ↦ x.2.2)
        (Finset.nonempty_iff_ne_empty.2 hne)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hv hx)
      have := hmin _ hy
      simp [shiftIdx] at this
    exact ⟨_, vars_eq_empty_iff_eq_C.1 hv0⟩
  obtain ⟨a, ha⟩ := const P hdvd'
  obtain ⟨b, hb⟩ := const Q hdvd
  have hb0 : b ≠ 0 := by rintro rfl; exact hQ (by simp [hb])
  refine ⟨a / b, ?_⟩
  have e : ∀ c, algebraMap (Pol k) (L k) (C c) = algebraMap k (L k) c := fun c ↦
    (IsScalarTower.algebraMap_apply k (Pol k) (L k) c).symm
  rw [ha, hb, e, e] at hw
  rw [map_div₀, hw, mul_div_cancel_right₀]
  simpa using hb0

/-- The skew polynomial ring over `L k` with `s * c = σ c * s`. -/
abbrev R := SkewPolynomial (L k)

namespace R

open SkewPolynomial

variable {k}

/-- The coefficients of a product. -/
theorem coeff_mul (f g : R k) (m : ℕ) :
    coeff (f * g) m =
      ∑ x ∈ Finset.antidiagonal m, coeff f x.1 * (σ k)^[x.1] (coeff g x.2) := by
  classical
  let e : ℕ × ℕ ↪ Multiplicative ℕ × Multiplicative ℕ :=
    ⟨fun x ↦ (.ofAdd x.1, .ofAdd x.2), fun x y h ↦ by
      simpa [Prod.ext_iff] using h⟩
  have := SkewMonoidAlgebra.coeff_mul_antidiagonal_of_finset f g (.ofAdd m)
    ((Finset.antidiagonal m).map e) (by
      rintro ⟨a, b⟩
      simp only [Finset.mem_map, Finset.mem_antidiagonal, Prod.exists]
      constructor
      · rintro ⟨x, y, h, h'⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
        exact congrArg Multiplicative.ofAdd h
      · intro h
        exact ⟨a.toAdd, b.toAdd, congrArg Multiplicative.toAdd h, rfl⟩)
  rw [Finset.sum_map] at this
  exact this

/-- The skew polynomial `f` has degree less than `H`. -/
def DegLT (H : ℕ) (f : R k) : Prop := ∀ n, H ≤ n → coeff f n = 0

lemma DegLT.mono {H H' : ℕ} {f : R k} (hf : DegLT H f) (h : H ≤ H') : DegLT H' f :=
  fun n hn ↦ hf n (h.trans hn)

lemma DegLT.add {H : ℕ} {f g : R k} (hf : DegLT H f) (hg : DegLT H g) : DegLT H (f + g) :=
  fun n hn ↦ by rw [coeff_add, hf n hn, hg n hn, add_zero]

lemma exists_degLT (f : R k) : ∃ H, DegLT H f := by
  classical
  refine ⟨f.support.sup id + 1, fun n hn ↦ ?_⟩
  by_contra h
  have := Finset.le_sup (f := id) (SkewPolynomial.mem_support_iff.2 h)
  simp only [id] at this
  omega

lemma DegLT.mul {f g : R k} {H c : ℕ} (hf : DegLT H f) (hg : DegLT c g) :
    DegLT (H + c) (f * g) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h : H ≤ x.1
  · rw [hf _ h, zero_mul]
  · rw [hg x.2 (by omega), iterate_map_zero, mul_zero]

/-- A coefficient as an additive map. -/
noncomputable def coeffHom (n : ℕ) : R k →+ L k where
  toFun f := coeff f n
  map_zero' := rfl
  map_add' f g := coeff_add f g n

/-- The skew polynomial with given coefficients in degrees less than `H`. -/
noncomputable def ofCoeffs (H : ℕ) (v : Fin H → L k) : R k :=
  ∑ i : Fin H, SkewPolynomial.monomial (i : ℕ) (v i)

lemma coeff_ofCoeffs (H : ℕ) (v : Fin H → L k) (n : ℕ) :
    coeff (ofCoeffs H v) n = if h : n < H then v ⟨n, h⟩ else 0 := by
  have : coeff (ofCoeffs H v) n = ∑ i : Fin H, coeff (SkewPolynomial.monomial (i : ℕ) (v i)) n :=
    map_sum (coeffHom n) _ _
  rw [this]
  simp only [SkewPolynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      rintro rfl
      exact hb rfl
    · simp
  · refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right ?_
    have := i.2
    omega

lemma ofCoeffs_degLT (H : ℕ) (v : Fin H → L k) : DegLT H (ofCoeffs H v) := fun n hn ↦ by
  rw [coeff_ofCoeffs, dite_eq_right (not_lt.2 hn)]

lemma ofCoeffs_coeff {H : ℕ} {f : R k} (hf : DegLT H f) :
    ofCoeffs H (fun i ↦ coeff f i) = f := by
  apply SkewPolynomial.ext
  intro n
  rw [coeff_ofCoeffs]
  split_ifs with h
  · rfl
  · exact (hf n (not_lt.1 h)).symm

lemma ofCoeffs_eq_zero {H : ℕ} {v : Fin H → L k} (h : ofCoeffs H v = 0) : v = 0 := by
  funext i
  have := coeff_ofCoeffs H v i
  rw [h, dite_eq_left i.2] at this
  exact this.symm

lemma ofCoeffs_add (H : ℕ) (v w : Fin H → L k) :
    ofCoeffs H (v + w) = ofCoeffs H v + ofCoeffs H w := by
  simp [ofCoeffs, SkewPolynomial.monomial_add, Finset.sum_add_distrib]

/-- Multiplication on the left by a scalar acts on the coefficients of a product. -/
lemma coeff_ofCoeffs_smul_mul (H : ℕ) (c : L k) (v : Fin H → L k) (g : R k) (n : ℕ) :
    coeff (ofCoeffs H (c • v) * g) n = c * coeff (ofCoeffs H v * g) n := by
  rw [coeff_mul, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_ofCoeffs, coeff_ofCoeffs]
  split_ifs
  · rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  · simp

/-- A nonzero skew polynomial has a leading coefficient. -/
lemma exists_lead {f : R k} (hf : f ≠ 0) : ∃ n, coeff f n ≠ 0 ∧ DegLT (n + 1) f := by
  classical
  have hne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hf
    apply SkewPolynomial.ext
    intro n
    have : n ∉ f.support := by simp [h]
    simpa using this
  obtain ⟨n, hn, hmax⟩ := f.support.exists_max_image id hne
  refine ⟨n, SkewPolynomial.mem_support_iff.1 hn, fun m hm ↦ ?_⟩
  by_contra h
  have := hmax m (SkewPolynomial.mem_support_iff.2 h)
  simp only [id] at this
  omega

lemma σ_iterate_ne_zero {x : L k} (hx : x ≠ 0) (n : ℕ) : (σ k)^[n] x ≠ 0 := by
  rw [← iterate_map_zero (σ k) n]
  exact fun h ↦ hx ((σ k).injective.iterate n h)

instance : NoZeroDivisors (R k) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} h := by
    by_contra! hne
    obtain ⟨n, hn, hf⟩ := exists_lead hne.1
    obtain ⟨m, hm, hg⟩ := exists_lead hne.2
    have h1 := congrArg (fun q ↦ coeff q (n + m)) h
    simp only [coeff_mul] at h1
    rw [Finset.sum_eq_single (n, m)] at h1
    · exact mul_ne_zero hn (σ_iterate_ne_zero hm n) h1
    · rintro ⟨x, y⟩ hx hne
      rw [Finset.mem_antidiagonal] at hx
      simp only at hx ⊢
      by_cases h : n < x
      · rw [hf x h, zero_mul]
      · have : x ≠ n := by rintro rfl; exact hne (by rw [Prod.mk.injEq]; omega)
        rw [hg y (by omega), iterate_map_zero, mul_zero]
    · simp

/-- Any two skew polynomials have a common left multiple, nontrivially. -/
lemma exists_ore (r s : R k) (hs : s ≠ 0) : ∃ a b : R k, a ≠ 0 ∧ a * r = b * s := by
  obtain ⟨c₁, hr⟩ := exists_degLT r
  obtain ⟨c₂, hs'⟩ := exists_degLT s
  set c := max c₁ c₂
  replace hr := hr.mono (le_max_left c₁ c₂)
  replace hs' := hs'.mono (le_max_right c₁ c₂)
  let φ : (Fin (c + 1) → L k) × (Fin (c + 1) → L k) →ₗ[L k] (Fin (c + 1 + c) → L k) :=
    { toFun := fun x i ↦ coeff (ofCoeffs _ x.1 * r) i - coeff (ofCoeffs _ x.2 * s) i
      map_add' := fun x y ↦ by
        funext i
        simp only [Prod.fst_add, Prod.snd_add, ofCoeffs_add, add_mul, coeff_add, Pi.add_apply]
        ring
      map_smul' := fun x y ↦ by
        funext i
        simp only [Prod.smul_fst, Prod.smul_snd, coeff_ofCoeffs_smul_mul, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul]
        ring }
  obtain ⟨⟨a, b⟩, hx, hne⟩ : ∃ x, φ x = 0 ∧ x ≠ 0 := by
    by_contra! h
    have := LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero φ).2 h)
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at this
    omega
  have e : ofCoeffs _ a * r = ofCoeffs _ b * s := by
    apply SkewPolynomial.ext
    intro n
    by_cases hn : n < c + 1 + c
    · exact sub_eq_zero.1 (congrFun hx ⟨n, hn⟩)
    · rw [(ofCoeffs_degLT _ a).mul hr n (not_lt.1 hn), (ofCoeffs_degLT _ b).mul hs' n (not_lt.1 hn)]
  refine ⟨_, _, fun h0 ↦ hne ?_, e⟩
  rw [h0, zero_mul] at e
  have hb := ofCoeffs_eq_zero ((mul_eq_zero.1 e.symm).resolve_right hs)
  exact Prod.ext (ofCoeffs_eq_zero h0) hb

noncomputable instance : OreLocalization.OreSet (R k)⁰ :=
  Classical.choice (OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.2 fun r s ↦ by
    obtain ⟨a, b, ha, h⟩ := exists_ore r s (nonZeroDivisors.ne_zero s.2)
    exact ⟨b, ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, h⟩)

instance : SMulCommClass (Multiplicative ℕ) k (L k) where
  smul_comm n c x := by
    change (σ k)^[n.toAdd] (c • x) = c • (σ k)^[n.toAdd] x
    rw [Algebra.smul_def, iterate_map_mul, σ_iterate_algebraMap, Algebra.smul_def]

end R

/-- The division ring of left fractions of `R k`. -/
def E := OreLocalization (R k)⁰ (R k)

noncomputable instance : DivisionRing (E k) :=
  inferInstanceAs (DivisionRing (OreLocalization (R k)⁰ (R k)))

noncomputable instance : Algebra k (E k) :=
  inferInstanceAs (Algebra k (OreLocalization (R k)⁰ (R k)))

variable {k}

/-- The inclusion of the skew polynomials in their division ring of fractions. -/
noncomputable def ιE : R k →+* E k :=
  OreLocalization.numeratorRingHom (R := R k) (S := (R k)⁰)

lemma ιE_injective : Function.Injective (ιE (k := k)) :=
  OreLocalization.numeratorHom_inj inf_le_left

lemma ιE_algebraMap (c : k) : ιE (SkewPolynomial.C (algebraMap k (L k) c)) = algebraMap k (E k) c :=
  rfl

/-- Every fraction becomes a skew polynomial after multiplication on the left. -/
lemma exists_mul_eq (w : E k) : ∃ q : R k, q ≠ 0 ∧ ∃ g, ιE q * w = ιE g := by
  induction w using OreLocalization.ind with | _ r s
  refine ⟨s, nonZeroDivisors.ne_zero s.2, r, ?_⟩
  exact OreLocalization.mul_cancel

open SkewPolynomial in
/-- If `q * c = σ ^ n c * q` for all scalars `c`, then `q` is a multiple of `s ^ n`. -/
lemma eq_monomial_of_twist {q : R k} {n : ℕ}
    (h : ∀ c : L k, q * SkewPolynomial.C c = SkewPolynomial.C ((σ k)^[n] c) * q) :
    q = SkewPolynomial.monomial n (coeff q n) := by
  apply SkewPolynomial.ext
  intro m
  rw [SkewPolynomial.coeff_monomial]
  split_ifs with hm
  · rw [hm]
  have h1 := congrArg (fun p ↦ coeff p m) (h (t k 0 0 0))
  simp only [R.coeff_mul] at h1
  rw [Finset.sum_eq_single (m, 0), Finset.sum_eq_single (0, m)] at h1
  · simp only [SkewPolynomial.coeff_C, ite_true, Function.iterate_zero, id, σ_iterate_t] at h1
    by_contra hne
    rw [mul_comm] at h1
    have h2 := mul_right_cancel₀ hne h1
    have h3 := X_injective (algebraMap_inj k h2)
    simp only [Prod.mk.injEq, true_and] at h3
    omega
  · rintro ⟨x, y⟩ _ hne
    simp only [SkewPolynomial.coeff_C]
    rw [ite_eq_right, zero_mul]
    rintro rfl
    simp_all
  · simp
  · rintro ⟨x, y⟩ _ hne
    simp only [SkewPolynomial.coeff_C]
    rw [ite_eq_right, iterate_map_zero, mul_zero]
    rintro rfl
    simp_all
  · simp

open SkewPolynomial in
/-- **The centre.** A fraction that commutes with all skew polynomials is a constant. -/
theorem mem_of_commute {w : E k} (hw : ∀ r : R k, ιE r * w = w * ιE r) :
    ∃ c : k, algebraMap k (E k) c = w := by
  classical
  have hex : ∃ n, ∃ q : R k, q ≠ 0 ∧ R.DegLT (n + 1) q ∧ ∃ g, ιE q * w = ιE g := by
    obtain ⟨q, hq, g, hg⟩ := exists_mul_eq w
    obtain ⟨n, -, hn⟩ := R.exists_lead hq
    exact ⟨n, q, hq, hn, g, hg⟩
  obtain ⟨q, hq, hdeg, g, hg⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  have twist : ∀ c : L k, q * SkewPolynomial.C c = SkewPolynomial.C ((σ k)^[n] c) * q := by
    intro c
    by_contra hne
    have hne' := sub_ne_zero.2 hne
    set q' := q * SkewPolynomial.C c - SkewPolynomial.C ((σ k)^[n] c) * q with hq'
    obtain ⟨m, hm, hm'⟩ := R.exists_lead hne'
    refine Nat.find_min hex (m := m) ?_ ⟨q', hne', hm',
      g * SkewPolynomial.C c - SkewPolynomial.C ((σ k)^[n] c) * g, ?_⟩
    · by_contra hle
      rw [← hn, not_lt] at hle
      apply hm
      rw [hq', sub_eq_add_neg, coeff_add, SkewPolynomial.coeff_neg, R.coeff_mul, R.coeff_mul,
        Finset.sum_eq_single (m, 0), Finset.sum_eq_single (0, m)]
      · simp only [SkewPolynomial.coeff_C, ite_true, Function.iterate_zero, id]
        rcases hle.eq_or_lt with h | h
        · rw [h]; ring
        · rw [hdeg m h]; ring
      · rintro ⟨x, y⟩ _ hne
        simp only [SkewPolynomial.coeff_C]
        rw [ite_eq_right, zero_mul]
        rintro rfl
        simp_all
      · simp
      · rintro ⟨x, y⟩ _ hne
        simp only [SkewPolynomial.coeff_C]
        rw [ite_eq_right, iterate_map_zero, mul_zero]
        rintro rfl
        simp_all
      · simp
    · rw [hq', map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, sub_mul, mul_assoc, hw,
        ← mul_assoc, hg, mul_assoc, hg]
  have twist' : ∀ c : L k, g * SkewPolynomial.C c = SkewPolynomial.C ((σ k)^[n] c) * g := by
    intro c
    apply ιE_injective
    rw [map_mul, map_mul, ← hg, mul_assoc, ← hw, ← mul_assoc, ← map_mul, twist, map_mul, mul_assoc]
  have e1 := eq_monomial_of_twist twist
  have e2 := eq_monomial_of_twist twist'
  set a := coeff q n
  set b := coeff g n
  have ha : a ≠ 0 := by
    intro h
    rw [h, SkewPolynomial.monomial_zero_right] at e1
    exact hq e1
  have hpow : ∀ x : L k, SkewPolynomial.monomial n x
      = SkewPolynomial.C x * SkewPolynomial.monomial n 1 := by
    intro x
    rw [SkewPolynomial.C_mul_monomial, mul_one]
  have hmon : ∀ m : ℕ, ιE (k := k) (SkewPolynomial.monomial m 1) ≠ 0 := by
    intro m h
    rw [← map_zero ιE] at h
    have := ιE_injective h
    rw [SkewPolynomial.monomial_eq_zero_iff] at this
    exact one_ne_zero this
  have h1 : ιE (SkewPolynomial.C a) * w = ιE (SkewPolynomial.C b) := by
    apply mul_right_cancel₀ (hmon n)
    rw [← map_mul, ← hpow, ← e2, ← hg]
    nth_rw 1 [e1]
    rw [hpow a, map_mul, mul_assoc, mul_assoc, hw]
  have hwc : w = ιE (SkewPolynomial.C (a⁻¹ * b)) := by
    have ha' : ιE (SkewPolynomial.C a⁻¹) * ιE (SkewPolynomial.C a) = 1 := by
      rw [← map_mul, ← SkewPolynomial.C_mul, inv_mul_cancel₀ ha, SkewPolynomial.C_1, map_one]
    rw [SkewPolynomial.C_mul, map_mul, ← h1, ← mul_assoc, ha', one_mul]
  have hσ : σ k (a⁻¹ * b) = a⁻¹ * b := by
    have h2 := hw (SkewPolynomial.monomial 1 1)
    rw [hwc, ← map_mul, ← map_mul] at h2
    have h3 := ιE_injective h2
    rw [SkewPolynomial.C_mul_monomial, SkewPolynomial.monomial_mul_C] at h3
    have h4 := SkewPolynomial.monomial_injective _ h3
    rw [one_mul, mul_one] at h4
    exact h4
  obtain ⟨c, hc⟩ := mem_of_σ_eq k hσ
  exact ⟨c, by rw [hwc, ← hc, ιE_algebraMap]⟩

end GorensteinHilbertMinima
