import Conjectures.BellSkandera.Arith
import Conjectures.BellSkandera.Complex

/-!
# Bell–Skandera: reduction to irreducible polynomials

`realizable_of_irreducible`: if every `f` with natural number coefficients, constant term `1`,
only real zeros and `toZ f` irreducible over `ℤ` is realizable, then every such `f` is. A
factor `U` of `toZ f` normalized to `U(0) = 1` has only negative real zeros, hence natural
number coefficients, and products of realizable polynomials are realizable (joins).
-/

namespace BellSkandera

open Polynomial Finset

lemma coeff_nonneg_of_prod {s : Multiset ℝ[X]} (hs : ∀ p ∈ s, ∀ k, 0 ≤ p.coeff k) (k : ℕ) :
    0 ≤ s.prod.coeff k := by
  induction s using Multiset.induction_on generalizing k with
  | empty => rw [Multiset.prod_zero, coeff_one]; split_ifs <;> norm_num
  | cons p s ih =>
    rw [Multiset.prod_cons, coeff_mul]
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (hs p (Multiset.mem_cons_self p s) _)
        (ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq)) _)

/-- A factor of `toZ f` with constant term `1` has nonnegative coefficients. -/
lemma coeff_nonneg_of_dvd {f : ℕ[X]} (hf : Good f) {P : ℤ[X]} (hP : P ∣ toZ f)
    (hP0 : P.coeff 0 = 1) (k : ℕ) : 0 ≤ P.coeff k := by
  set Q : ℝ[X] := P.map (algebraMap ℤ ℝ) with hQ
  have hQne : Q ≠ 0 := by
    intro h; have := congrArg (coeff · 0) h
    simp [hQ, hP0] at this
  have hroot : ∀ {K : Type} [Field K] [CharZero K] (z : K),
      aeval z P = 0 → aeval z f = 0 := by
    intro K _ _ z hz
    obtain ⟨W, hW⟩ := hP
    have : aeval z (toZ f) = 0 := by rw [hW, map_mul, hz, zero_mul]
    rwa [aeval_map_algebraMap] at this
  have hreal : ∀ z : ℂ, aeval z Q = 0 → z.im = 0 := by
    intro z hz; rw [hQ, aeval_map_algebraMap] at hz; exact hf.real z (hroot z hz)
  have hcard := card_roots_of_real_zeros _ Q rfl hQne hreal
  have hneg : ∀ r ∈ Q.roots, r < 0 := by
    intro r hr
    have h1 : aeval r P = 0 := by
      have := (mem_roots hQne).1 hr
      rwa [IsRoot, hQ, eval_map_algebraMap] at this
    have h2 := hroot r h1
    by_contra hc
    have := one_le_aeval_of_nonneg f hf.coeff_zero (not_lt.1 hc)
    linarith
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  set s := Q.roots
  -- the constant term gives the sign of the leading coefficient
  have hc0 : Q.leadingCoeff * (s.map fun a => -a).prod = 1 := by
    have := congrArg (coeff · 0) hprod
    simp only [coeff_C_mul] at this
    rw [show Q.coeff 0 = 1 by simp [hQ, hP0], coeff_zero_eq_eval_zero, eval_multiset_prod,
      Multiset.map_map] at this
    simpa [Function.comp_def] using this
  have hpos : 0 < (s.map fun a => -a).prod :=
    Multiset.prod_pos (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx; have := hneg a ha; linarith)
  have hlc : 0 < Q.leadingCoeff := by
    by_contra h; push Not at h; nlinarith
  have hnn : 0 ≤ (s.map fun a => X - C a).prod.coeff k := by
    apply coeff_nonneg_of_prod
    intro p hp j
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
    have := hneg a ha
    rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> linarith
  have : (0 : ℝ) ≤ Q.coeff k := by
    rw [← hprod, coeff_C_mul]; exact mul_nonneg hlc.le hnn
  rw [hQ, coeff_map, algebraMap_int_eq, eq_intCast] at this
  exact_mod_cast this

/-- The natural number polynomial with the same coefficients as `P`. -/
noncomputable def toN (P : ℤ[X]) : ℕ[X] :=
  ∑ k ∈ range (P.natDegree + 1), C (P.coeff k).toNat * X ^ k

lemma toZ_toN {P : ℤ[X]} (hP : ∀ k, 0 ≤ P.coeff k) : toZ (toN P) = P := by
  ext k
  rw [coeff_toZ, toN, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k ≤ P.natDegree
  · rw [Finset.sum_eq_single k (fun j _ hne => by simp [Ne.symm hne])
      (fun h => absurd (mem_range.2 (by omega)) h)]
    simp [Int.toNat_of_nonneg (hP k)]
  · rw [Finset.sum_eq_zero (fun j hj => by
      rw [mem_range] at hj; simp [show k ≠ j by omega])]
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; rfl

lemma toZ_injective : Function.Injective toZ :=
  map_injective _ (fun a b h => by exact_mod_cast h)

lemma realizable_one_of_natDegree_zero {f : ℕ[X]} (hf : Good f) (hd : f.natDegree = 0) :
    Realizable fun j => f.coeff j :=
  realizable_of_minShadow_le _ hf.coeff_zero 0 (fun j hj => coeff_eq_zero_of_natDegree_lt
    (by omega)) (fun j => by
      rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j + 1), minShadow_zero]
      exact Nat.zero_le _)

/-- **Reduction to irreducible polynomials.** -/
theorem realizable_of_irreducible
    (H : ∀ f : ℕ[X], Good f → Irreducible (toZ f) → Realizable fun j => f.coeff j) :
    ∀ f : ℕ[X], Good f → Realizable fun j => f.coeff j := by
  intro f
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
  intro hf
  by_cases hu : IsUnit (toZ f)
  · apply realizable_one_of_natDegree_zero hf
    rw [← natDegree_toZ]; exact natDegree_eq_zero_of_isUnit hu
  by_cases hirr : Irreducible (toZ f)
  · exact H f hf hirr
  obtain ⟨U, V, hUV, hU, hV⟩ : ∃ U V, toZ f = U * V ∧ ¬ IsUnit U ∧ ¬ IsUnit V := by
    rw [irreducible_iff] at hirr
    push Not at hirr
    obtain ⟨U, V, hUV, hU, hV⟩ := hirr hu
    exact ⟨U, V, hUV, hU, hV⟩
  have h0 : U.coeff 0 * V.coeff 0 = 1 := by
    have := congrArg (coeff · 0) hUV
    simp only [coeff_toZ, hf.coeff_zero, mul_coeff_zero] at this
    exact_mod_cast this.symm
  set e := U.coeff 0 with he
  have he2 : e * e = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h0 with h | h <;> rw [h] <;> norm_num
  have hve : V.coeff 0 = e := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h0 with h | h <;> rw [h] at h0 ⊢ <;> omega
  set U' := C e * U
  set V' := C e * V
  have hUV' : toZ f = U' * V' := by
    rw [hUV]
    calc U * V = C (e * e) * (U * V) := by rw [he2, C_1, one_mul]
      _ = U' * V' := by rw [C_mul]; ring
  have hU0 : U'.coeff 0 = 1 := by rw [coeff_C_mul, ← he, he2]
  have hV0 : V'.coeff 0 = 1 := by rw [coeff_C_mul, hve, he2]
  have hUn := coeff_nonneg_of_dvd hf ⟨V', hUV'⟩ hU0
  have hVn := coeff_nonneg_of_dvd hf ⟨U', by rw [hUV', mul_comm]⟩ hV0
  set g := toN U'
  set h := toN V'
  have hgz : toZ g = U' := toZ_toN hUn
  have hhz : toZ h = V' := toZ_toN hVn
  have hfgh : f = g * h := toZ_injective (by rw [hUV', ← hgz, ← hhz, toZ, toZ, toZ, Polynomial.map_mul])
  have hdeg : ∀ (W W' : ℤ[X]), ¬ IsUnit W → W'.coeff 0 = 1 → W' = C e * W → 0 < W'.natDegree := by
    intro W W' hW hW0 hWW
    by_contra hc
    push Not at hc
    have : W' = 1 := by rw [eq_C_of_natDegree_le_zero hc, hW0, C_1]
    apply hW
    have hW'u : IsUnit W' := by rw [this]; exact isUnit_one
    rw [hWW] at hW'u
    exact isUnit_of_mul_isUnit_right hW'u
  have hgd : 0 < g.natDegree := by rw [← natDegree_toZ, hgz]; exact hdeg U U' hU hU0 rfl
  have hhd : 0 < h.natDegree := by rw [← natDegree_toZ, hhz]; exact hdeg V V' hV hV0 rfl
  have hg0 : g ≠ 0 := by rintro hg; rw [hg] at hgd; simp at hgd
  have hh0 : h ≠ 0 := by rintro hh; rw [hh] at hhd; simp at hhd
  have hsum : g.natDegree + h.natDegree = d := by
    rw [← hd, hfgh, natDegree_mul hg0 hh0]
  have hreal : ∀ (k k' : ℕ[X]), f = k * k' → ∀ z : ℂ, aeval z k = 0 → z.im = 0 := by
    intro k k' hk z hz
    apply hf.real z
    rw [hk, map_mul, hz, zero_mul]
  have hgG : Good g := ⟨by
      have := congrArg (coeff · 0) hgz; simp only [coeff_toZ, hU0] at this; exact_mod_cast this,
    hreal g h hfgh⟩
  have hhG : Good h := ⟨by
      have := congrArg (coeff · 0) hhz; simp only [coeff_toZ, hV0] at this; exact_mod_cast this,
    hreal h g (by rw [hfgh, mul_comm])⟩
  have rg := ih _ (by omega) g rfl hgG
  have rh := ih _ (by omega) h rfl hhG
  rw [hfgh]
  have := realizable_join rg rh
  simpa [coeff_mul] using this

end BellSkandera
