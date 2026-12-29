import Conjectures.CantorMahlerKoksma.HermitePade
import Conjectures.CantorMahlerKoksma.StageAlg

/-!
# Lower degrees than the approximant

A polynomial `G` of degree `m < k` at a fractional linear image of the radical `θ` is, up to a power
of the denominator, an integer linear form in `1, θ, …, θ^m`. The bound for such forms gives a lower
bound for `|G(α)|` whose exponents do not depend on `k`.
-/

namespace CantorMahlerKoksma

open Polynomial

noncomputable section

theorem coeff_linear_mul {p q : ℤ} {R : ℤ[X]} {S K : ℝ} (hS : 0 ≤ S) (hp : |(p : ℝ)| ≤ S)
    (hq : |(q : ℝ)| ≤ S) (hR : ∀ i, |(R.coeff i : ℝ)| ≤ K) (i : ℕ) :
    |(((C p + C q * X) * R).coeff i : ℝ)| ≤ 2 * S * K := by
  have h0 : ((C p + C q * X) * R).coeff i = p * R.coeff i + q * (X * R).coeff i := by
    rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
  have h1 : |((X * R).coeff i : ℝ)| ≤ K := by
    cases i with
    | zero => simpa using (abs_nonneg _).trans (hR 0)
    | succ i => rw [coeff_X_mul]; exact hR i
  rw [h0]; push_cast
  calc _ ≤ |(p : ℝ) * R.coeff i| + |(q : ℝ) * (X * R).coeff i| := abs_add_le _ _
    _ ≤ S * K + S * K := by
      rw [abs_mul, abs_mul]
      have := hR i
      gcongr
    _ = _ := by ring

theorem coeff_linear_pow {p q : ℤ} {R : ℤ[X]} {S K : ℝ} (hS : 0 ≤ S) (hp : |(p : ℝ)| ≤ S)
    (hq : |(q : ℝ)| ≤ S) (hR : ∀ i, |(R.coeff i : ℝ)| ≤ K) (n i : ℕ) :
    |(((C p + C q * X) ^ n * R).coeff i : ℝ)| ≤ (2 * S) ^ n * K := by
  induction n generalizing i with
  | zero => simpa using hR i
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    refine (coeff_linear_mul hS hp hq ih i).trans (le_of_eq (by ring))

theorem natDegree_linear (p q : ℤ) : (C p + C q * X).natDegree ≤ 1 := by
  rw [add_comm]; exact natDegree_linear_le

/-- The integer linear form attached to `G`. -/
theorem exists_form {m : ℕ} {G : ℤ[X]} (hG : G.natDegree ≤ m) {p0 p1 q0 q1 : ℤ} {S θ α : ℝ}
    (hS : 0 ≤ S) (h0 : |(p0 : ℝ)| ≤ S) (h1 : |(p1 : ℝ)| ≤ S) (h2 : |(q0 : ℝ)| ≤ S)
    (h3 : |(q1 : ℝ)| ≤ S) (hα : α * (q0 + q1 * θ) = p0 + p1 * θ) :
    ∃ v : Fin (m + 1) → ℤ, (∀ i, |(v i : ℝ)| ≤ (m + 1) * (height G * (2 * S) ^ m)) ∧
      ∑ i, (v i : ℝ) * θ ^ (i : ℕ) = (q0 + q1 * θ) ^ m * aeval α G := by
  set V : ℤ[X] := ∑ l ∈ Finset.range (m + 1),
    C (G.coeff l) * ((C p0 + C p1 * X) ^ l * (C q0 + C q1 * X) ^ (m - l)) with hV
  refine ⟨fun i => V.coeff i, fun i => ?_, ?_⟩
  · simp only [hV, finsetSum_coeff, coeff_C_mul]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have key : ∀ l ∈ Finset.range (m + 1), |(G.coeff l : ℝ) *
        (((C p0 + C p1 * X) ^ l * (C q0 + C q1 * X) ^ (m - l)).coeff i : ℤ)| ≤
        height G * (2 * S) ^ m := by
      intro l hl
      have hl' : m = l + (m - l) := by simp at hl; omega
      rw [abs_mul]
      refine mul_le_mul (abs_coeff_le_height G l) ?_ (abs_nonneg _) (by positivity)
      have e1 := coeff_linear_pow (R := 1) (K := 1) hS h2 h3 (fun j => by
        rw [coeff_one]; split_ifs <;> simp) (m - l)
      simp only [mul_one] at e1
      have e2 := coeff_linear_pow hS h0 h1 e1 l i
      rwa [← pow_add, ← hl'] at e2
    refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  · have hdV : V.natDegree ≤ m := by
      refine natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
      have hl' : l + (m - l) = m := by simp at hl; omega
      refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      have a1 := natDegree_pow_le_of_le l (natDegree_linear p0 p1)
      have a2 := natDegree_pow_le_of_le (m - l) (natDegree_linear q0 q1)
      omega
    have e1 : ∑ i : Fin (m + 1), (V.coeff i : ℝ) * θ ^ (i : ℕ) = aeval θ V := by
      rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hdV), Finset.sum_range]
      exact Finset.sum_congr rfl fun i _ => by rw [zsmul_eq_mul]
    rw [e1, hV, map_sum, aeval_eq_sum_range' (Nat.lt_succ_of_le hG), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : m = l + (m - l) := by simp at hl; omega
    have hC : ∀ z : ℤ, aeval θ (C z) = (z : ℝ) := fun z => by rw [aeval_C]; rfl
    rw [map_mul, map_mul, map_pow, map_pow, map_add, map_add, map_mul, map_mul, aeval_X, hC, hC, hC,
      hC, hC, ← hα, zsmul_eq_mul, mul_pow]
    have hp : ((q0 : ℝ) + q1 * θ) ^ m = (q0 + q1 * θ) ^ l * (q0 + q1 * θ) ^ (m - l) := by
      rw [← pow_add, ← hl']
    rw [hp]; ring

/-- **Lower degrees.** For `0 < m < k` and heights at most `b^(E x)`, the value `|G(α)|` is at least
a constant times `b^(-(3 m² + 6 m) x) H(G)^(-m)`. -/
theorem form_bound {b k a m : ℕ} (hb : 2 ≤ b) (hm : 0 < m) (hmk : m < k) (ha : 0 < a) {δ : ℝ}
    (hδ : 0 < δ) {κ0 : ℝ} (hκ0 : 0 ≤ κ0) (E : ℝ) :
    ∃ κ' : ℝ, 0 ≤ κ' ∧ ∃ x0 : ℕ, ∀ x y : ℕ, x0 ≤ x →
      (b : ℝ) ^ (δ * x - κ0) ≤ (((b ^ y) ^ k : ℕ) : ℝ) →
      (((b ^ y) ^ k : ℕ) : ℝ) ≤ (b : ℝ) ^ (2 * x : ℝ) →
      ∀ (p0 p1 q0 q1 : ℤ) (α : ℝ), |(p0 : ℝ)| ≤ (b : ℝ) ^ (3 * x + κ0) →
      |(p1 : ℝ)| ≤ (b : ℝ) ^ (3 * x + κ0) → |(q0 : ℝ)| ≤ (b : ℝ) ^ (3 * x + κ0) →
      |(q1 : ℝ)| ≤ (b : ℝ) ^ (3 * x + κ0) →
      α * (q0 + q1 * radical k a (((b ^ y) ^ k : ℕ) : ℝ)) =
        p0 + p1 * radical k a (((b ^ y) ^ k : ℕ) : ℝ) →
      q0 + q1 * radical k a (((b ^ y) ^ k : ℕ) : ℝ) ≠ 0 →
      ∀ G : ℤ[X], G.natDegree = m → aeval α G ≠ 0 → (height G : ℝ) ≤ (b : ℝ) ^ (E * x) →
        (b : ℝ) ^ (-(3 * m ^ 2 + 6 * m : ℝ) * x - κ') ≤ (height G : ℝ) ^ m * |aeval α G| := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  have hk0 : 0 < k := by omega
  choose C0 hC0 hC using fun N => radical_form_lower hm hmk ha N
  obtain ⟨N', hN'⟩ := exists_nat_ge (2 * (E + (3 * m + 1)) / δ)
  set Cc : ℝ := ∑ N ∈ Finset.range (N' + 1), C0 N with hCc
  have hCle : ∀ N ≤ N', C0 N ≤ Cc := fun N hN =>
    Finset.single_le_sum (f := C0) (fun i _ => (hC0 i).le) (by simp; omega)
  have hCc0 : 0 < Cc := (hC0 0).trans_le (hCle 0 (by omega))
  obtain ⟨κ1, k10, h1⟩ := exists_rpow_ge hb1 Cc
  obtain ⟨κ2, k20, h2⟩ := exists_rpow_ge hb1 (2 * Cc * ((m + 1) * 2 ^ m) * (b : ℝ) ^ (κ0 * m))
  obtain ⟨κ3, k30, h3⟩ := exists_rpow_ge hb1 (2 * Cc * (2 + a) ^ m * (b : ℝ) ^ (κ0 * m))
  obtain ⟨x1, hx1⟩ := slope_ge (ε := δ / 2) (by positivity) (κ0 + κ1)
  obtain ⟨x2, hx2⟩ := slope_ge (ε := 1) one_pos κ2
  refine ⟨κ3, k30, max x1 x2, fun x y hx hq1 hq2 p0 p1 q0 q1 α b0 b1 b2 b3 hα hDn0 G hGm hGα hGH => ?_⟩
  set q : ℕ := (b ^ y) ^ k with hq
  have hL1 := hx1 x (by omega)
  have hL2 := hx2 x (by omega)
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hq1' : (1 : ℝ) ≤ q := by
    have : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have hq0 : (0 : ℝ) < q := by linarith
  set θ := radical k a (q : ℝ) with hθ
  have hG0 : G ≠ 0 := by rintro rfl; simp at hGα
  have hH1 := one_le_height hG0
  set H : ℝ := (height G : ℝ) with hH
  have hqC : Cc ≤ q := h1.trans ((mono (by linarith)).trans hq1)
  have hqhalf : (b : ℝ) ^ (δ / 2 * x) ≤ q := (mono (by linarith)).trans hq1
  -- the order of the auxiliary forms
  set T : ℝ := H * (b : ℝ) ^ ((3 * m + 1) * x : ℝ) with hT
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ (b : ℝ) ^ ((3 * m + 1) * x : ℝ) := Real.one_le_rpow hb1.le (by positivity)
    exact one_le_mul_of_one_le_of_one_le hH1 this
  have hex : T ≤ (q : ℝ) ^ N' := by
    calc T ≤ (b : ℝ) ^ (E * x) * (b : ℝ) ^ ((3 * m + 1) * x : ℝ) :=
          mul_le_mul_of_nonneg_right hGH (by positivity)
      _ = (b : ℝ) ^ ((E + (3 * m + 1)) * x) := by rw [← Real.rpow_add hb0]; congr 1; ring
      _ ≤ (b : ℝ) ^ (δ / 2 * x * N') := by
        refine mono ?_
        rw [div_le_iff₀ hδ] at hN'
        nlinarith
      _ = ((b : ℝ) ^ (δ / 2 * x)) ^ N' := by rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
      _ ≤ _ := by gcongr
  classical
  have hex' : ∃ N, T ≤ (q : ℝ) ^ N := ⟨N', hex⟩
  set N := Nat.find hex' with hNdef
  have hN1 : T ≤ (q : ℝ) ^ N := Nat.find_spec hex'
  have hN2 : N ≤ N' := Nat.find_min' hex' hex
  have hN3 : (q : ℝ) ^ N ≤ (b : ℝ) ^ (2 * x : ℝ) * T := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, pow_zero]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hb1.le (by positivity)) hT1
    · have h4 := Nat.find_min hex' (m := N - 1) (by omega)
      rw [not_le] at h4
      have : (q : ℝ) ^ N = q * q ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
      rw [this]; gcongr
  -- the linear form
  set Sc : ℝ := (b : ℝ) ^ (3 * x + κ0) with hSc
  have hSc0 : 0 < Sc := by positivity
  obtain ⟨v, hv1, hv2⟩ := exists_form hGm.le hSc0.le b0 b1 b2 b3 hα
  set Dn : ℝ := q0 + q1 * θ with hDn
  have hθ1 : 1 ≤ θ := one_le_radical a hq0
  have hθ2 : θ ≤ 1 + a := radical_le hk0 a hq1'
  have hDnle : |Dn| ≤ (2 + a) * Sc := by
    calc |Dn| ≤ |(q0 : ℝ)| + |(q1 : ℝ) * θ| := abs_add_le _ _
      _ ≤ Sc + Sc * (1 + a) := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ θ)]; gcongr
      _ = _ := by ring
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0] at hv2
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero] at hv2
    exact mul_ne_zero (pow_ne_zero m hDn0) hGα hv2.symm
  have key := hC N q ((hCle N hN2).trans hqC) v hv0 _ hv1
  rw [hv2, abs_mul, abs_pow] at key
  have hSm : (2 * Sc) ^ m = 2 ^ m * (b : ℝ) ^ (κ0 * m) * (b : ℝ) ^ (3 * m * x : ℝ) := by
    rw [mul_pow, hSc, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_mul hb0.le, mul_assoc,
      ← Real.rpow_add hb0]
    congr 2; ring
  have hsmall : Cc * ((m + 1) * (H * (2 * Sc) ^ m) * ((q : ℝ)⁻¹) ^ N) ≤ 1 / 2 := by
    have e1 : ((q : ℝ)⁻¹) ^ N ≤ T⁻¹ := by rw [inv_pow]; exact inv_anti₀ (by linarith) hN1
    calc _ ≤ Cc * ((m + 1) * (H * (2 * Sc) ^ m) * T⁻¹) := by gcongr
      _ = (2 * Cc * ((m + 1) * 2 ^ m) * (b : ℝ) ^ (κ0 * m)) *
          ((b : ℝ) ^ (3 * m * x : ℝ) / (b : ℝ) ^ ((3 * m + 1) * x : ℝ)) / 2 := by
          rw [hSm, hT]; field_simp
      _ ≤ (b : ℝ) ^ κ2 * ((b : ℝ) ^ (3 * m * x : ℝ) / (b : ℝ) ^ ((3 * m + 1) * x : ℝ)) / 2 := by
          gcongr
      _ = (b : ℝ) ^ (κ2 - x) / 2 := by
          rw [← Real.rpow_sub hb0, ← Real.rpow_add hb0]; congr 2; ring
      _ ≤ 1 / 2 := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos hb1.le (by linarith)
  have hGa : 0 ≤ |aeval α G| := abs_nonneg _
  have key2 : 1 ≤ 2 * Cc * ((q : ℝ) ^ (m * N) * (|Dn| ^ m * |aeval α G|)) := by
    have hVn : 0 ≤ (m + 1) * (H * (2 * Sc) ^ m) * ((q : ℝ)⁻¹) ^ N := by positivity
    have hWn : 0 ≤ (q : ℝ) ^ (m * N) * (|Dn| ^ m * |aeval α G|) := by positivity
    have := hCle N hN2
    have h5 : 1 ≤ Cc * ((q : ℝ) ^ (m * N) * (|Dn| ^ m * |aeval α G|) +
        (m + 1) * (H * (2 * Sc) ^ m) * ((q : ℝ)⁻¹) ^ N) := key.trans (by gcongr)
    rw [mul_add] at h5
    linarith
  have hqmN : (q : ℝ) ^ (m * N) ≤ (b : ℝ) ^ ((3 * m + 3) * m * x : ℝ) * H ^ m := by
    calc (q : ℝ) ^ (m * N) = ((q : ℝ) ^ N) ^ m := by rw [← pow_mul, mul_comm]
      _ ≤ ((b : ℝ) ^ (2 * x : ℝ) * T) ^ m := by gcongr
      _ = _ := by
        rw [hT, mul_left_comm, ← Real.rpow_add hb0, mul_pow, mul_comm, ← Real.rpow_natCast
          ((b : ℝ) ^ _), ← Real.rpow_mul hb0.le]
        congr 2; ring
  have hDm : |Dn| ^ m ≤ (2 + a) ^ m * (b : ℝ) ^ (κ0 * m) * (b : ℝ) ^ (3 * m * x : ℝ) := by
    calc |Dn| ^ m ≤ ((2 + a) * Sc) ^ m := by gcongr
      _ = _ := by
        rw [mul_pow, hSc, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_mul hb0.le, mul_assoc,
          ← Real.rpow_add hb0]
        congr 2; ring
  have key3 : 1 ≤ (b : ℝ) ^ (κ3 + (3 * m ^ 2 + 6 * m : ℝ) * x) * (H ^ m * |aeval α G|) := by
    calc 1 ≤ 2 * Cc * ((q : ℝ) ^ (m * N) * (|Dn| ^ m * |aeval α G|)) := key2
      _ ≤ 2 * Cc * (((b : ℝ) ^ ((3 * m + 3) * m * x : ℝ) * H ^ m) *
          (((2 + a) ^ m * (b : ℝ) ^ (κ0 * m) * (b : ℝ) ^ (3 * m * x : ℝ)) * |aeval α G|)) := by
          gcongr
      _ = (2 * Cc * (2 + a) ^ m * (b : ℝ) ^ (κ0 * m)) * ((b : ℝ) ^ ((3 * m + 3) * m * x : ℝ) *
          (b : ℝ) ^ (3 * m * x : ℝ)) * (H ^ m * |aeval α G|) := by ring
      _ ≤ (b : ℝ) ^ κ3 * ((b : ℝ) ^ ((3 * m + 3) * m * x : ℝ) *
          (b : ℝ) ^ (3 * m * x : ℝ)) * (H ^ m * |aeval α G|) := by gcongr
      _ = _ := by
          rw [← Real.rpow_add hb0, ← Real.rpow_add hb0]; congr 2; ring
  have h6 := mul_le_mul_of_nonneg_left key3
    (by positivity : 0 ≤ (b : ℝ) ^ (-(3 * m ^ 2 + 6 * m : ℝ) * x - κ3))
  rw [mul_one, ← mul_assoc, ← Real.rpow_add hb0] at h6
  refine h6.trans (le_of_eq ?_)
  rw [show -(3 * m ^ 2 + 6 * m : ℝ) * x - κ3 + (κ3 + (3 * m ^ 2 + 6 * m : ℝ) * x) = 0 by ring,
    Real.rpow_zero, one_mul]

end

end CantorMahlerKoksma
