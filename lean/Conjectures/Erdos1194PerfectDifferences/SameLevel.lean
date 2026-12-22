import Conjectures.Erdos1194PerfectDifferences.Separation

/-!
# Erdős #1194: exact separation at one level

Four endpoints of primary rows of one level `k` with `x₁ - x₂ = x₃ - x₄`, `x₁ > x₂` and
`r₁ ≠ r₂`, `r₃ ≠ r₄` satisfy `x₁ = x₃` and `x₂ = x₄`.  This holds for every choice of the
free digits `ω`.

The proof follows codes.md §4 for the present three square tests.  Write `U_a` for the
digit polynomial of the signed label `σ_a n_a`, `D = U₁ - U₂ = U₃ - U₄` and
`W = U₁ + U₂ - U₃ - U₄`.  For each test the four-term equality of the stored squares gives
`ℓ(D) (ℓ(W) + 2(σ - τ)T) = 0` (equal signs within the pairs) or `ℓ(W)(σ ℓ(D) + 2T) = 0`
(opposite signs), where `T` carries the tag.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Erdos1194PerfectDifferences

/-! ## Ring identities -/

theorem alg_EE {R : Type*} [CommRing R] (b2 b3 b4 t σ τ : R) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1)
    (h : (σ * (b2 + b3 - b4) + t) ^ 2 + (τ * b4 + t) ^ 2 =
      (σ * b2 + t) ^ 2 + (τ * b3 + t) ^ 2) :
    (b3 - b4) * ((2 * b2 - 2 * b4) + 2 * (σ - τ) * t) = 0 := by
  linear_combination h - (2 * b2 * (b3 - b4) + (b3 - b4) ^ 2) * hσ +
    (b3 - b4) * (b3 + b4) * hτ

theorem alg_OO {R : Type*} [CommRing R] (b2 b3 b4 t σ : R) (hσ : σ ^ 2 = 1)
    (h : (σ * (b2 + b3 - b4) + t) ^ 2 + (-σ * b4 + t) ^ 2 =
      (-σ * b2 + t) ^ 2 + (σ * b3 + t) ^ 2) :
    (2 * b2 - 2 * b4) * (σ * (b3 - b4) + 2 * t) = 0 := by
  linear_combination σ * h - (σ * (b3 - b4) * (2 * b2 - 2 * b4) +
    2 * t * (2 * b2 - 2 * b4)) * hσ

/-! ## The linear part of a test input -/

section Linear

variable {q : ℕ} [hqp : Fact q.Prime]

theorem proj_add (i : ℕ) (P Q : (ZMod q)[X]) : proj q i (P + Q) = proj q i P + proj q i Q :=
  add_modByMonic _ _

/-- The label part of the input as an additive map. -/
noncomputable def vinPHom (i : ℕ) : (ZMod q)[X] →+ (Fin (tM i) → ZMod q) where
  toFun := vinP q i
  map_zero' := by funext j; simp [vinP, proj, zero_modByMonic]
  map_add' P Q := by
    funext j; simp only [vinP, proj_add, coeff_add, Pi.add_apply]; split_ifs <;> simp

/-- `ℓ_i(P)`: the field element of the label part. -/
noncomputable def ell (i : ℕ) : (ZMod q)[X] →+ Fld q i :=
  ((bas q i).equivFun.symm : (Fin (tM i) → ZMod q) →ₗ[ZMod q] Fld q i).toAddMonoidHom.comp
    (vinPHom i)

/-- The shift and tag part as a field element. -/
noncomputable def tg (i k : ℕ) (y : ℕ → ZMod q) : Fld q i := (bas q i).equivFun.symm (vinS q i k y)

theorem sv_eq (i k : ℕ) (y : ℕ → ZMod q) (P : (ZMod q)[X]) :
    sv q i k y P = ell i P + tg i k y := by
  unfold sv ell tg; rw [map_add]; rfl

theorem tag_coord (i k : ℕ) (y : ℕ → ZMod q) (P : (ZMod q)[X]) (c : ℤ) :
    (bas q i).equivFun (ell i P + (c : Fld q i) * tg i k y)
      ⟨tR i, by have := tR_lt_tM i; omega⟩ = (c : ZMod q) := by
  rw [← zsmul_eq_mul, map_add, map_zsmul]
  unfold ell tg
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply]
  simp [vinPHom, vinP, vinS]

theorem ell_add_tag_ne_zero (i k : ℕ) (y : ℕ → ZMod q) (P : (ZMod q)[X]) {c : ℤ}
    (hc : (c : ZMod q) ≠ 0) : ell i P + (c : Fld q i) * tg i k y ≠ 0 := by
  intro h
  have := tag_coord i k y P c
  rw [h, map_zero] at this
  exact hc this.symm

theorem proj_eq_zero_of_ell (i : ℕ) {P : (ZMod q)[X]} (h : ell i P = 0) : proj q i P = 0 := by
  have h1 : vinP q i P = 0 := by
    have : (bas q i).equivFun.symm (vinP q i P) = (bas q i).equivFun.symm 0 := by
      rw [map_zero]; exact h
    exact (bas q i).equivFun.symm.injective this
  have h2 : proj q i P = proj q i 0 := by
    refine modByMonic_eq_of_coeff (Gp_monic i) fun j hj => ?_
    rw [Gp_natDegree] at hj
    have := congrFun h1 ⟨j, by have := tR_lt_tM i; omega⟩
    simpa [vinP, hj, proj] using this
  rw [h2]; exact zero_modByMonic _

theorem ell_zsmul (i : ℕ) (σ : ℤ) (P : (ZMod q)[X]) : ell i (σ • P) = (σ : Fld q i) * ell i P := by
  rw [map_zsmul, zsmul_eq_mul]

theorem sign_sq {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (F : Type*) [CommRing F] : (σ : F) ^ 2 = 1 := by
  rcases hσ with rfl | rfl <;> simp

/-- One test, equal signs within each pair. -/
theorem test_EE (i k : ℕ) (y : ℕ → ZMod q) {σ τ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) (U₁ U₂ U₃ U₄ : (ZMod q)[X]) (hU : U₁ - U₂ = U₃ - U₄)
    (hsq : sv q i k y (σ • U₁) ^ 2 + sv q i k y (τ • U₄) ^ 2 =
      sv q i k y (σ • U₂) ^ 2 + sv q i k y (τ • U₃) ^ 2) :
    ell i (U₁ - U₂) = 0 ∨
      ell i (U₁ + U₂ - U₃ - U₄) + ((2 * (σ - τ) : ℤ) : Fld q i) * tg i k y = 0 := by
  simp only [sv_eq, ell_zsmul] at hsq
  have hB : ell i U₁ = ell i U₂ + ell i U₃ - ell i U₄ := by
    have := congrArg (ell i) hU
    simp only [map_sub] at this
    linear_combination this
  rw [hB] at hsq
  have := alg_EE (ell i U₂) (ell i U₃) (ell i U₄) (tg i k y) (σ : Fld q i) (τ : Fld q i)
    (sign_sq hσ _) (sign_sq hτ _) hsq
  rcases mul_eq_zero.mp this with h | h
  · left; rw [map_sub, hB]; linear_combination h
  · right; simp only [map_sub, map_add, hB]; push_cast; linear_combination h

/-- One test, opposite signs within each pair and the same orientation. -/
theorem test_OO (i k : ℕ) (y : ℕ → ZMod q) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (U₁ U₂ U₃ U₄ : (ZMod q)[X]) (hU : U₁ - U₂ = U₃ - U₄)
    (hsq : sv q i k y (σ • U₁) ^ 2 + sv q i k y ((-σ) • U₄) ^ 2 =
      sv q i k y ((-σ) • U₂) ^ 2 + sv q i k y (σ • U₃) ^ 2) :
    ell i (U₁ + U₂ - U₃ - U₄) = 0 ∨
      ell i (σ • (U₁ - U₂)) + ((2 : ℤ) : Fld q i) * tg i k y = 0 := by
  simp only [sv_eq, ell_zsmul] at hsq
  have hB : ell i U₁ = ell i U₂ + ell i U₃ - ell i U₄ := by
    have := congrArg (ell i) hU
    simp only [map_sub] at this
    linear_combination this
  rw [hB] at hsq
  push_cast at hsq
  have := alg_OO (ell i U₂) (ell i U₃) (ell i U₄) (tg i k y) (σ : Fld q i) (sign_sq hσ _) hsq
  rcases mul_eq_zero.mp this with h | h
  · left; simp only [map_sub, map_add, hB]; linear_combination h
  · right; rw [ell_zsmul, map_sub, hB]; push_cast; linear_combination h

end Linear

section ProjForms

variable {q : ℕ} [hqp : Fact q.Prime]

theorem proj_EE_eq (i k : ℕ) (y : ℕ → ZMod q) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (U₁ U₂ U₃ U₄ : (ZMod q)[X]) (hU : U₁ - U₂ = U₃ - U₄)
    (hsq : sv q i k y (σ • U₁) ^ 2 + sv q i k y (σ • U₄) ^ 2 =
      sv q i k y (σ • U₂) ^ 2 + sv q i k y (σ • U₃) ^ 2) :
    proj q i (U₁ - U₂) = 0 ∨ proj q i (U₁ + U₂ - U₃ - U₄) = 0 := by
  rcases test_EE i k y hσ hσ U₁ U₂ U₃ U₄ hU hsq with a | a
  · exact Or.inl (proj_eq_zero_of_ell _ a)
  · rw [sub_self, mul_zero, Int.cast_zero, zero_mul, add_zero] at a
    exact Or.inr (proj_eq_zero_of_ell _ a)

theorem proj_EE_ne (hodd : q % 2 = 1) (i k : ℕ) (y : ℕ → ZMod q) {σ τ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (hστ : σ ≠ τ) (U₁ U₂ U₃ U₄ : (ZMod q)[X])
    (hU : U₁ - U₂ = U₃ - U₄)
    (hsq : sv q i k y (σ • U₁) ^ 2 + sv q i k y (τ • U₄) ^ 2 =
      sv q i k y (σ • U₂) ^ 2 + sv q i k y (τ • U₃) ^ 2) :
    proj q i (U₁ - U₂) = 0 := by
  have h2 := two_ne_zero_of_odd (q := q) hodd
  have hc : ((2 * (σ - τ) : ℤ) : ZMod q) ≠ 0 := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · exact absurd rfl hστ
    · norm_num; exact mul_ne_zero h2 h2 |> fun h => by
        have : (4 : ZMod q) = 2 * 2 := by norm_num
        rw [this]; exact h
    · norm_num; exact mul_ne_zero h2 h2 |> fun h => by
        have : (4 : ZMod q) = 2 * 2 := by norm_num
        rw [this]; exact h
    · exact absurd rfl hστ
  rcases test_EE i k y hσ hτ U₁ U₂ U₃ U₄ hU hsq with a | a
  · exact proj_eq_zero_of_ell _ a
  · exact absurd a (ell_add_tag_ne_zero _ _ _ _ hc)

theorem proj_OO (hodd : q % 2 = 1) (i k : ℕ) (y : ℕ → ZMod q) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (U₁ U₂ U₃ U₄ : (ZMod q)[X]) (hU : U₁ - U₂ = U₃ - U₄)
    (hsq : sv q i k y (σ • U₁) ^ 2 + sv q i k y ((-σ) • U₄) ^ 2 =
      sv q i k y ((-σ) • U₂) ^ 2 + sv q i k y (σ • U₃) ^ 2) :
    proj q i (U₁ + U₂ - U₃ - U₄) = 0 := by
  have h2 := two_ne_zero_of_odd (q := q) hodd
  rcases test_OO i k y hσ U₁ U₂ U₃ U₄ hU hsq with a | a
  · exact proj_eq_zero_of_ell _ a
  · exact absurd a (ell_add_tag_ne_zero _ _ _ _ (by exact_mod_cast h2))

end ProjForms

/-! ## Combining the three tests of a level -/

section Combine

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

theorem eq_zero_of_letters {k : ℕ} (hk : k0s ≤ k) {P : (ZMod q)[X]}
    (hdeg : P.degree < (kap k : WithBot ℕ)) {L L' : ℕ} (hL : L < 3) (hL' : L' < 3)
    (hLL : L ≠ L') (h1 : proj q (act k L) P = 0) (h2 : proj q (act k L') P = 0) : P = 0 := by
  have m := act_mod hk hL
  have m' := act_mod hk hL'
  have hc := cL_ne (q := q) (q_odd hq) (show act k L % 3 ≠ act k L' % 3 by omega)
  have c := kap_le_two_tR_C hk
  have d := act_tR_C_le hk
  have hsum : kap k ≤ tR (act k L) + tR (act k L') := by
    interval_cases L <;> interval_cases L' <;> omega
  exact eq_zero_of_two_mod hc (lt_of_lt_of_le hdeg (by exact_mod_cast hsum)) h1 h2

theorem dichotomy {k : ℕ} (hk : k0s ≤ k) {D W : (ZMod q)[X]}
    (hD : D.degree < (kap k : WithBot ℕ)) (hW : W.degree < (kap k : WithBot ℕ))
    (h : ∀ L < 3, proj q (act k L) D = 0 ∨ proj q (act k L) W = 0) : D = 0 ∨ W = 0 := by
  rcases h 0 (by norm_num) with a | a <;> rcases h 1 (by norm_num) with b | b
  · exact Or.inl (eq_zero_of_letters hq hk hD (by norm_num) (by norm_num) (by norm_num) a b)
  · rcases h 2 (by norm_num) with c | c
    · exact Or.inl (eq_zero_of_letters hq hk hD (by norm_num) (by norm_num) (by norm_num) a c)
    · exact Or.inr (eq_zero_of_letters hq hk hW (by norm_num) (by norm_num) (by norm_num) b c)
  · rcases h 2 (by norm_num) with c | c
    · exact Or.inl (eq_zero_of_letters hq hk hD (by norm_num) (by norm_num) (by norm_num) b c)
    · exact Or.inr (eq_zero_of_letters hq hk hW (by norm_num) (by norm_num) (by norm_num) a c)
  · exact Or.inr (eq_zero_of_letters hq hk hW (by norm_num) (by norm_num) (by norm_num) a b)

omit hq in
theorem poly_sign {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hq3 : 3 ≤ q) (hodd : q % 2 = 1) (x : ℤ) :
    poly q (σ * x) = σ • poly q x := by
  rcases hσ with rfl | rfl
  · simp
  · rw [neg_one_mul, poly_neg hq3 hodd]; simp

theorem lp_eq_sign {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) :
    lp q n = σ • poly q (σ * n) := by
  rw [poly_sign hσ (three_le_q hq) (q_odd hq), smul_smul]
  unfold lp
  rcases hσ with rfl | rfl <;> simp

theorem degree_signed_lt {k n : ℕ} (hn : n ∈ Lab q k) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    (poly q (σ * n)).degree < (kap k : WithBot ℕ) := by
  apply degree_poly_lt (three_le_q hq) (q_odd hq)
  have := lab_bound hq hn
  rcases hσ with rfl | rfl <;> simpa using this

theorem two_ne_zero_poly : (2 : (ZMod q)[X]) ≠ 0 := by
  have h := two_ne_zero_of_odd (q := q) (q_odd hq)
  intro h2
  apply h
  have := congrArg (fun P => P.coeff 0) h2
  simpa using this

theorem ZMod_four_ne_zero : ((4 : ℤ) : ZMod q) ≠ 0 := by
  have h := two_ne_zero_of_odd (q := q) (q_odd hq)
  have : ((4 : ℤ) : ZMod q) = 2 * 2 := by push_cast; norm_num
  rw [this]; exact mul_ne_zero h h

theorem ZMod_two_ne_zero : ((2 : ℤ) : ZMod q) ≠ 0 := by
  have h := two_ne_zero_of_odd (q := q) (q_odd hq)
  exact_mod_cast h

/-- Two labels in one residue class modulo the identifier modulus `Q = q^{tE (act k L)}` have
equal signs exactly when `Q` divides `σ₁ n₁ - σ₂ n₂`. -/
theorem sign_class {k n₁ n₂ : ℕ} (hk : k0s ≤ k) (hn₁ : n₁ ∈ Lab q k) {L : ℕ}
    (hcl : n₁ % q ^ tE (act k L) = n₂ % q ^ tE (act k L)) {σ₁ σ₂ : ℤ}
    (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) :
    σ₁ = σ₂ ↔ ((q ^ tE (act k L) : ℕ) : ℤ) ∣ σ₁ * n₁ - σ₂ * n₂ := by
  set Q := q ^ tE (act k L)
  have hdiff : (Q : ℤ) ∣ (n₁ : ℤ) - n₂ := by
    exact Nat.modEq_iff_dvd.mp hcl.symm
  have hnd : ¬ (Q : ℤ) ∣ (n₁ : ℤ) := by
    intro hd
    have hd' : Q ∣ n₁ := by exact_mod_cast hd
    have hle : eL k ≤ tE (act k L) := by
      unfold eL tE
      exact Nat.div_le_div_right (Bk_mono (by have := (act_range hk (L := L)).1; omega))
    have : q ^ eL k ∣ n₁ := (pow_dvd_pow q hle).trans hd'
    exact (mem_Lab hq hn₁).2.2 (Nat.mod_eq_zero_of_dvd this)
  have hcop : IsCoprime (Q : ℤ) 2 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime Q 2 := by
      apply Nat.Coprime.pow_left
      exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (q_odd hq))
    exact_mod_cast this
  constructor
  · rintro rfl
    have : σ₁ * n₁ - σ₁ * n₂ = σ₁ * ((n₁ : ℤ) - n₂) := by ring
    rw [this]; exact Dvd.dvd.mul_left hdiff _
  · intro hd
    by_contra hne
    have hσ : σ₂ = -σ₁ := by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp_all
    rw [hσ] at hd
    have h2 : (Q : ℤ) ∣ σ₁ * (2 * n₁) := by
      have : σ₁ * (2 * (n₁ : ℤ)) = (σ₁ * n₁ - -σ₁ * n₂) + σ₁ * ((n₁ : ℤ) - n₂) := by ring
      rw [this]; exact dvd_add hd (Dvd.dvd.mul_left hdiff _)
    have h3 : (Q : ℤ) ∣ 2 * n₁ := by
      rcases h₁ with rfl | rfl
      · simpa using h2
      · rw [neg_one_mul, Int.dvd_neg] at h2; exact h2
    exact hnd (hcop.dvd_of_dvd_mul_left h3)

omit hq in
theorem sign_eq_of_mul {σ σ' : ℤ} (h : σ = 1 ∨ σ = -1) (h' : σ' = 1 ∨ σ' = -1) {n n' : ℕ}
    (hn : 0 < n) (hn' : 0 < n') (he : σ * n = σ' * n') : σ = σ' ∧ n = n' := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;>
    simp only [one_mul, neg_one_mul, neg_inj, Nat.cast_inj] at he <;>
    first | exact ⟨rfl, he⟩ | omega

/-- The core of the same-level argument: both pairs inside one identifier class. -/
theorem core_same {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n₁ n₂ n₃ n₄ : ℕ} (hn₁ : n₁ ∈ Lab q k)
    (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q k) (hn₄ : n₄ ∈ Lab q k) {σ₁ σ₂ σ₃ σ₄ : ℤ}
    (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (hU : poly q (σ₁ * n₁) - poly q (σ₂ * n₂) = poly q (σ₃ * n₃) - poly q (σ₄ * n₄))
    (hint : σ₁ * n₁ - σ₂ * n₂ = σ₃ * n₃ - σ₄ * n₄)
    (hc₁₂ : n₁ % q ^ tE (act k 0) = n₂ % q ^ tE (act k 0))
    (hc₃₄ : n₃ % q ^ tE (act k 0) = n₄ % q ^ tE (act k 0))
    (hsq : ∀ L < 3, sv q (act k L) k (shift q ω L) (lp q n₁) ^ 2 +
      sv q (act k L) k (shift q ω L) (lp q n₄) ^ 2 =
      sv q (act k L) k (shift q ω L) (lp q n₂) ^ 2 + sv q (act k L) k (shift q ω L) (lp q n₃) ^ 2)
    (hne : ¬ (n₁ = n₂ ∧ σ₁ = σ₂)) :
    n₁ = n₃ ∧ σ₁ = σ₃ ∧ n₂ = n₄ ∧ σ₂ = σ₄ := by
  have hq3 := three_le_q hq
  have hodd := q_odd hq
  set U₁ := poly q (σ₁ * n₁)
  set U₂ := poly q (σ₂ * n₂)
  set U₃ := poly q (σ₃ * n₃)
  set U₄ := poly q (σ₄ * n₄)
  have l₁ : lp q n₁ = σ₁ • U₁ := lp_eq_sign hq h₁ n₁
  have l₂ : lp q n₂ = σ₂ • U₂ := lp_eq_sign hq h₂ n₂
  have l₃ : lp q n₃ = σ₃ • U₃ := lp_eq_sign hq h₃ n₃
  have l₄ : lp q n₄ = σ₄ • U₄ := lp_eq_sign hq h₄ n₄
  have d₁ := degree_signed_lt hq hn₁ h₁
  have d₂ := degree_signed_lt hq hn₂ h₂
  have d₃ := degree_signed_lt hq hn₃ h₃
  have d₄ := degree_signed_lt hq hn₄ h₄
  have hDd : (U₁ - U₂).degree < (kap k : WithBot ℕ) :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt d₁ d₂)
  have hWd : (U₁ + U₂ - U₃ - U₄).degree < (kap k : WithBot ℕ) :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt (lt_of_le_of_lt (degree_sub_le _ _)
      (max_lt (lt_of_le_of_lt (degree_add_le _ _) (max_lt d₁ d₂)) d₃)) d₄)
  -- the conclusion from `W = 0`
  have finish : U₁ + U₂ - U₃ - U₄ = 0 → n₁ = n₃ ∧ σ₁ = σ₃ ∧ n₂ = n₄ ∧ σ₂ = σ₄ := by
    intro hW
    have e13 : 2 * (U₁ - U₃) = 0 := by linear_combination hU + hW
    have e24 : 2 * (U₂ - U₄) = 0 := by linear_combination hW - hU
    have f13 := sub_eq_zero.mp ((mul_eq_zero.mp e13).resolve_left (two_ne_zero_poly hq))
    have f24 := sub_eq_zero.mp ((mul_eq_zero.mp e24).resolve_left (two_ne_zero_poly hq))
    have g13 := sign_eq_of_mul h₁ h₃ (lab_pos hq hn₁) (lab_pos hq hn₃)
      (poly_injective hq3 hodd f13)
    have g24 := sign_eq_of_mul h₂ h₄ (lab_pos hq hn₂) (lab_pos hq hn₄)
      (poly_injective hq3 hodd f24)
    exact ⟨g13.2, g13.1, g24.2, g24.1⟩
  have hD0 : U₁ - U₂ = 0 → σ₁ = σ₂ → False := by
    intro hD hs
    have := sign_eq_of_mul h₁ h₂ (lab_pos hq hn₁) (lab_pos hq hn₂)
      (poly_injective hq3 hodd (sub_eq_zero.mp hD))
    exact hne ⟨this.2, hs⟩
  have s12 := sign_class hq hk hn₁ hc₁₂ h₁ h₂
  have s34 := sign_class hq hk hn₃ hc₃₄ h₃ h₄
  rw [← hint] at s34
  by_cases hs : σ₁ = σ₂
  · -- equal signs in both pairs
    have hs' : σ₃ = σ₄ := s34.mpr (s12.mp hs)
    by_cases hστ : σ₁ = σ₃
    · have key' : ∀ L < 3, proj q (act k L) (U₁ - U₂) = 0 ∨
          proj q (act k L) (U₁ + U₂ - U₃ - U₄) = 0 := by
        intro L hL
        have := hsq L hL
        rw [l₁, l₂, l₃, l₄] at this
        subst hs hs' hστ
        exact proj_EE_eq _ _ _ h₁ U₁ U₂ U₃ U₄ hU this
      rcases dichotomy hq hk hDd hWd key' with a | a
      · exact (hD0 a hs).elim
      · exact finish a
    · have kD : ∀ L < 3, proj q (act k L) (U₁ - U₂) = 0 := by
        intro L hL
        have := hsq L hL
        rw [l₁, l₂, l₃, l₄] at this
        subst hs hs'
        exact proj_EE_ne hodd _ _ _ h₁ h₃ hστ U₁ U₂ U₃ U₄ hU this
      exact (hD0 (eq_zero_of_letters hq hk hDd (by norm_num) (by norm_num) (by norm_num)
        (kD 0 (by norm_num)) (kD 1 (by norm_num))) hs).elim
  · -- opposite signs in both pairs
    have hs' : σ₃ ≠ σ₄ := fun h => hs (s12.mpr (s34.mp h))
    have e2 : σ₂ = -σ₁ := by
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp_all
    have e4 : σ₄ = -σ₃ := by
      rcases h₃ with rfl | rfl <;> rcases h₄ with rfl | rfl <;> simp_all
    have e13 : σ₁ = σ₃ := by
      rw [e2, e4] at hint
      have p1 := lab_pos hq hn₁; have p2 := lab_pos hq hn₂
      have p3 := lab_pos hq hn₃; have p4 := lab_pos hq hn₄
      have p1' : (0 : ℤ) < n₁ := by exact_mod_cast p1
      have p2' : (0 : ℤ) < n₂ := by exact_mod_cast p2
      have p3' : (0 : ℤ) < n₃ := by exact_mod_cast p3
      have p4' : (0 : ℤ) < n₄ := by exact_mod_cast p4
      rcases h₁ with rfl | rfl <;> rcases h₃ with rfl | rfl
      · rfl
      · linarith
      · linarith
      · rfl
    have key : ∀ L < 3, proj q (act k L) (U₁ + U₂ - U₃ - U₄) = 0 := by
      intro L hL
      have := hsq L hL
      rw [l₁, l₂, l₃, l₄] at this
      subst e2 e4 e13
      exact proj_OO hodd _ _ _ h₁ U₁ U₂ U₃ U₄ hU this
    exact finish (eq_zero_of_letters hq hk hWd (by norm_num) (by norm_num) (by norm_num)
      (key 0 (by norm_num)) (key 1 (by norm_num)))

end Combine

/-! ## Reading the data off a four-term equality -/

/-- Base-`R` digits: digitwise four-term equality of numbers below `R^m` gives the sums. -/
theorem sum_eq_of_digits {R m A B C D : ℕ} (hA : A < R ^ m) (hB : B < R ^ m) (hC : C < R ^ m)
    (hD : D < R ^ m) (h : ∀ o < m, A / R ^ o % R + D / R ^ o % R = B / R ^ o % R + C / R ^ o % R) :
    A + D = B + C := by
  have e : ∀ Z, Z < R ^ m → Z = ∑ o ∈ range m, Z / R ^ o % R * R ^ o := fun Z hZ => by
    rw [sum_digits_eq_mod, Nat.mod_eq_of_lt hZ]
  rw [e A hA, e B hB, e C hC, e D hD, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun o ho => ?_
  rw [← add_mul, ← add_mul, h o (mem_range.mp ho)]

section Extract

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

/-- The four-term digit equality on all positions. -/
theorem dig_four {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q k) (hn₄ : n₄ ∈ Lab q k)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : pt q ω n₁ σ₁ + pt q ω n₄ σ₄ = pt q ω n₂ σ₂ + pt q ω n₃ σ₃) :
    ∀ i, dig q ω n₁ i + dig q ω n₄ i = dig q ω n₂ i + dig q ω n₃ i := by
  have hB := B0_le_of_k0s hk
  have hp : 8 < 9 * q := by have := q_pos hq; omega
  have hf := four_endpoint_digits_eq (9 * q) k (Hc k) hp _ _ _ _ _ _ _ _
    (lowPart_lt hq hn₁ h₁) (lowPart_lt hq hn₂ h₂) (lowPart_lt hq hn₃ h₃) (lowPart_lt hq hn₄ h₄)
    (dig_lt hq ω n₁) (dig_lt hq ω n₂) (dig_lt hq ω n₃) (dig_lt hq ω n₄) h
  intro i
  by_cases hi : i < Hc k
  · by_cases hi' : k + 2 ≤ i
    · exact hf i hi' hi
    · have hk' : 100000 ≤ k := by unfold B0 at hB; omega
      have hb : i < bnd k := by unfold bnd; omega
      simp [dig_eq_zero_of_lt hk' ω _ hb]
  · push Not at hi
    simp [dig_eq_zero_of_ge ω _ hi]

/-- The low parts satisfy the same four-term equality. -/
theorem low_four {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q k) (hn₄ : n₄ ∈ Lab q k)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : pt q ω n₁ σ₁ + pt q ω n₄ σ₄ = pt q ω n₂ σ₂ + pt q ω n₃ σ₃) :
    lowPart (q : ℤ) (kap k) σ₁ (tdig q n₁) - lowPart (q : ℤ) (kap k) σ₂ (tdig q n₂) =
      lowPart (q : ℤ) (kap k) σ₃ (tdig q n₃) - lowPart (q : ℤ) (kap k) σ₄ (tdig q n₄) := by
  have hd := dig_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h
  have hs : ∑ i ∈ range (Hc k), (dig q ω n₁ i : ℤ) * ((9 * q : ℕ) : ℤ) ^ i +
      ∑ i ∈ range (Hc k), (dig q ω n₄ i : ℤ) * ((9 * q : ℕ) : ℤ) ^ i =
      ∑ i ∈ range (Hc k), (dig q ω n₂ i : ℤ) * ((9 * q : ℕ) : ℤ) ^ i +
      ∑ i ∈ range (Hc k), (dig q ω n₃ i : ℤ) * ((9 * q : ℕ) : ℤ) ^ i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← add_mul]
    have := hd i
    have : (dig q ω n₁ i : ℤ) + dig q ω n₄ i = dig q ω n₂ i + dig q ω n₃ i := by
      exact_mod_cast this
    rw [this]
  unfold pt endpoint at h
  linarith

/-- The test digits satisfy the four-term equality. -/
theorem testDig_four {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q k) (hn₄ : n₄ ∈ Lab q k)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : pt q ω n₁ σ₁ + pt q ω n₄ σ₄ = pt q ω n₂ σ₂ + pt q ω n₃ σ₃) {L : ℕ} (hL : L < 3)
    {o : ℕ} (ho : o < tS (act k L)) :
    testDig q (act k L) k (shift q ω L) n₁ o + testDig q (act k L) k (shift q ω L) n₄ o =
      testDig q (act k L) k (shift q ω L) n₂ o + testDig q (act k L) k (shift q ω L) n₃ o := by
  have hd := dig_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h (slotPos (tA (act k L) + o))
  rwa [dig_test hk hL ω n₁ o ho, dig_test hk hL ω n₂ o ho, dig_test hk hL ω n₃ o ho,
    dig_test hk hL ω n₄ o ho] at hd

/-- The stored squares satisfy the four-term equality. -/
theorem sq_four {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q k) (hn₄ : n₄ ∈ Lab q k)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : pt q ω n₁ σ₁ + pt q ω n₄ σ₄ = pt q ω n₂ σ₂ + pt q ω n₃ σ₃) :
    ∀ L < 3, sv q (act k L) k (shift q ω L) (lp q n₁) ^ 2 +
      sv q (act k L) k (shift q ω L) (lp q n₄) ^ 2 =
      sv q (act k L) k (shift q ω L) (lp q n₂) ^ 2 +
        sv q (act k L) k (shift q ω L) (lp q n₃) ^ 2 := by
  intro L hL
  have : NeZero q := ⟨by have := q_pos hq; omega⟩
  apply (bas q (act k L)).equivFun.injective
  rw [map_add, map_add]
  funext ⟨o, ho⟩
  have := testDig_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h hL (o := o) (by unfold tS; omega)
  unfold testDig at this
  simp only [ho, ↓reduceDIte] at this
  have h' := congrArg (Nat.cast : ℕ → ZMod q) this
  push_cast [ZMod.natCast_zmod_val] at h'
  simpa [crd] using h'

theorem PV_lt (i n : ℕ) : PV q i n < q ^ tPi i := by
  have h1 : PV q i n < 5 ^ kap (Bk (i + 3)) := by
    unfold PV
    apply digitSum_lt 5 (by norm_num)
    intro j; unfold par; omega
  refine lt_of_lt_of_le h1 ?_
  calc 5 ^ kap (Bk (i + 3)) ≤ 8 ^ kap (Bk (i + 3)) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (3 * kap (Bk (i + 3))) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ (Gq * tPi i) := Nat.pow_le_pow_right (by norm_num) (by unfold tPi; rw [Gq_def]; omega)
    _ ≤ q ^ tPi i := two_pow_mul_le hq _

theorem idn_le {k : ℕ} (hk : k0s ≤ k) {L : ℕ} (n : ℕ) :
    idn q (act k L) k n ≤ Jq q (act k L) := by
  have h1 := lt_Bk_act_add_three hk (L := L)
  have hQ : 0 < q ^ tE (act k L) := by have := q_pos hq; positivity
  have h2 := Nat.mod_lt n hQ
  unfold idn Jq
  have : (k - Bk (act k L) + 1) * q ^ tE (act k L) ≤ Bk (act k L + 3) * q ^ tE (act k L) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem cd_lt {k : ℕ} (hk : k0s ≤ k) {L : ℕ} (n : ℕ) :
    cd q (act k L) k n < q ^ tIo (act k L) := by
  set i := act k L
  set J := Jq q i
  set B := Bk (i + 3)
  set Q := q ^ tE i
  have hid := idn_le hq hk (L := L) n
  have hQ : 0 < Q := by have := q_pos hq; positivity
  have hB : 1 ≤ B := le_trans (by unfold B0; norm_num) (B0_le_Bk (i + 3))
  have hJ : 1 ≤ J := by show 1 ≤ B * Q; nlinarith
  have h1 : cd q i k n ≤ 6 * J ^ 3 := by
    unfold cd sidonCode
    have a : (4 * J ^ 2 + 1) * idn q i k n ≤ (4 * J ^ 2 + 1) * J := Nat.mul_le_mul_left _ hid
    have b : idn q i k n ^ 2 ≤ J ^ 2 := Nat.pow_le_pow_left hid 2
    nlinarith
  have hB2 : B < 2 ^ B := Nat.lt_two_pow_self
  have h2 : 6 * B ^ 3 < 2 ^ (3 * B + 3) := by
    have : B ^ 3 < (2 ^ B) ^ 3 := Nat.pow_lt_pow_left hB2 (by norm_num)
    have e : 2 ^ (3 * B + 3) = (2 ^ B) ^ 3 * 8 := by rw [pow_add, mul_comm 3 B, pow_mul]; norm_num
    rw [e]; omega
  have h3 : 2 ^ (3 * B + 3) ≤ q ^ (B / 100000000 + 3) :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by rw [Gq_def]; omega)) (two_pow_mul_le hq _)
  have h4 : q ^ tIo i = Q ^ 3 * q ^ (B / 100000000 + 3) := by
    unfold tIo; rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [h4]
  have h5 : 6 * J ^ 3 = 6 * B ^ 3 * Q ^ 3 := by show 6 * (B * Q) ^ 3 = _; ring
  have hQ3 : 0 < Q ^ 3 := by positivity
  calc cd q i k n ≤ 6 * B ^ 3 * Q ^ 3 := h5 ▸ h1
    _ < q ^ (B / 100000000 + 3) * Q ^ 3 := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h2 h3) hQ3
    _ = Q ^ 3 * q ^ (B / 100000000 + 3) := by ring

end Extract

end Erdos1194PerfectDifferences
