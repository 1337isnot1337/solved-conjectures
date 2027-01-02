-- SPDX-License-Identifier: Apache-2.0
import Conjectures.BksRectangularTableaux.Poly
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Rectangular tableaux: the initial comparisons

`RECTANGLES.md` proves `f_{k-1} ≤ f_k` for `2 ≤ k ≤ L` (with `d ≤ L`) by an injection on colored
partitions: increase a largest part by one.  Here the same injection is expressed through
generating functions in `ℤ⟦X⟧`.  Write `A_m = ∏_{e ≤ m} (1 - X^e)^{-c_e}` for a multiplicity
function `c`.  The partitions with largest part `e` have generating function `A_e - A_{e-1}`, and the
injection gives `X (A_e - A_{e-1}) ≤ A_{e+1} - A_e` coefficientwise when `c_e ≤ c_{e+1}`.
-/

open scoped Classical

namespace BksRectangularTableaux

open PowerSeries

local notation "PS" => PowerSeries ℤ

/-- Nonnegative coefficients. -/
def NN (p : PS) : Prop := ∀ n, 0 ≤ coeff n p

lemma NN_add {p q : PS} (hp : NN p) (hq : NN q) : NN (p + q) := fun n => by
  rw [map_add]; exact add_nonneg (hp n) (hq n)

lemma NN_mul {p q : PS} (hp : NN p) (hq : NN q) : NN (p * q) := fun n => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

lemma NN_one : NN (1 : PS) := fun n => by rw [coeff_one]; split_ifs <;> norm_num

lemma NN_X_pow (m : ℕ) : NN ((X : PS) ^ m) := fun n => by
  rw [coeff_X_pow]; split_ifs <;> norm_num

lemma NN_pow {p : PS} (hp : NN p) (m : ℕ) : NN (p ^ m) := by
  induction m with
  | zero => simpa using NN_one
  | succ m ih => rw [pow_succ]; exact NN_mul ih hp

lemma NN_sum {ι : Type*} (s : Finset ι) (f : ι → PS) (h : ∀ i ∈ s, NN (f i)) :
    NN (∑ i ∈ s, f i) := fun n => by
  rw [map_sum]; exact Finset.sum_nonneg fun i hi => h i hi n

/-- `p - 1` has nonnegative coefficients. -/
def PlusOne (p : PS) : Prop := NN (p - 1)

lemma PlusOne_mul {p q : PS} (hp : PlusOne p) (hq : PlusOne q) : PlusOne (p * q) := by
  have : p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) := by ring
  unfold PlusOne; rw [this]
  exact NN_add (NN_add (NN_mul hp hq) hp) hq

lemma PlusOne_pow {p : PS} (hp : PlusOne p) (m : ℕ) : PlusOne (p ^ m) := by
  induction m with
  | zero => simp [PlusOne, NN, map_zero]
  | succ m ih => rw [pow_succ]; exact PlusOne_mul ih hp

lemma NN_of_PlusOne {p : PS} (hp : PlusOne p) : NN p := by
  have : p = (p - 1) + 1 := by ring
  rw [this]; exact NN_add hp NN_one

/-! ## Geometric series -/

/-- `1 / (1 - X^e) = ∑_k X^{e k}`. -/
def geom (e : ℕ) : PS := mk fun n => if e ∣ n then 1 else 0

lemma geom_eq {e : ℕ} (he : 1 ≤ e) : geom e = 1 + X ^ e * geom e := by
  ext n
  rw [map_add, coeff_one, coeff_X_pow_mul', geom, coeff_mk]
  by_cases hn : e ≤ n
  · have h0 : n ≠ 0 := by omega
    simp only [hn, h0, ↓reduceIte, coeff_mk, zero_add]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + e := ⟨n - e, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.dvd_add_self_right]
  · by_cases h0 : n = 0
    · subst h0; simp; omega
    · have hnd : ¬ e ∣ n := fun h => hn (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)
      simp [hn, h0, hnd]

lemma geom_mul {e : ℕ} (he : 1 ≤ e) : geom e * (1 - X ^ e) = 1 := by
  have h := geom_eq he
  calc geom e * (1 - X ^ e) = geom e - X ^ e * geom e := by ring
    _ = 1 := by rw [sub_eq_iff_eq_add]; exact h

lemma NN_geom (e : ℕ) : NN (geom e) := fun n => by
  rw [geom, coeff_mk]; split_ifs <;> norm_num

lemma PlusOne_geom {e : ℕ} (he : 1 ≤ e) : PlusOne (geom e) := by
  unfold PlusOne
  rw [show geom e - 1 = X ^ e * geom e by rw [sub_eq_iff_eq_add, add_comm]; exact geom_eq he]
  exact NN_mul (NN_X_pow e) (NN_geom e)

/-! ## Agreement of low coefficients -/

/-- `p = 1 + X^m r` for some `r`. -/
def OneAdd (m : ℕ) (p : PS) : Prop := ∃ r, p = 1 + X ^ m * r

lemma OneAdd_mul {m : ℕ} {p q : PS} (hp : OneAdd m p) (hq : OneAdd m q) : OneAdd m (p * q) := by
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨s, rfl⟩ := hq
  exact ⟨r + s + X ^ m * r * s, by ring⟩

lemma OneAdd_one (m : ℕ) : OneAdd m 1 := ⟨0, by ring⟩

lemma OneAdd_pow {m : ℕ} {p : PS} (hp : OneAdd m p) (k : ℕ) : OneAdd m (p ^ k) := by
  induction k with
  | zero => simpa using OneAdd_one m
  | succ k ih => rw [pow_succ]; exact OneAdd_mul ih hp

lemma OneAdd_prod {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → PS) (h : ∀ i ∈ s, OneAdd m (f i)) :
    OneAdd m (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using OneAdd_one m
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact OneAdd_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma OneAdd_of_le {m e : ℕ} (hme : m ≤ e) {r : PS} : OneAdd m (1 + X ^ e * r) :=
  ⟨X ^ (e - m) * r, by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hme]⟩

lemma OneAdd_geom {m e : ℕ} (hme : m ≤ e) (he : 1 ≤ e) : OneAdd m (geom e) := by
  rw [geom_eq he]; exact OneAdd_of_le hme

lemma OneAdd_one_sub {m e : ℕ} (hme : m ≤ e) : OneAdd m (1 - X ^ e) := by
  rw [sub_eq_add_neg, show -(X : PS) ^ e = X ^ e * (-1) by ring]; exact OneAdd_of_le hme

lemma coeff_mul_OneAdd {m : ℕ} {q : PS} (hq : OneAdd m q) (p : PS) {k : ℕ} (hk : k < m) :
    coeff k (p * q) = coeff k p := by
  obtain ⟨r, rfl⟩ := hq
  have hk' : ¬ m ≤ k := by omega
  rw [mul_add, mul_one, map_add, mul_left_comm, coeff_X_pow_mul']
  simp [hk']

/-! ## The injection on colored partitions -/

/-- `A_m = ∏_{e ≤ m} (1 - X^e)^{-c_e}`. -/
noncomputable def A (c : ℕ → ℕ) (m : ℕ) : PS := ∏ e ∈ Finset.range (m + 1), geom e ^ c e

lemma A_succ (c : ℕ → ℕ) (m : ℕ) : A c (m + 1) = A c m * geom (m + 1) ^ c (m + 1) := by
  rw [A, Finset.prod_range_succ, ← A]

lemma A_one {c : ℕ → ℕ} (h0 : c 0 = 0) (h1 : c 1 = 0) : A c 1 = 1 := by
  simp [A, Finset.prod_range_succ, h0, h1]

lemma NN_A (c : ℕ → ℕ) (m : ℕ) : NN (A c m) := by
  unfold A
  induction m with
  | zero => simpa using NN_pow (NN_geom 0) (c 0)
  | succ m ih => rw [Finset.prod_range_succ]; exact NN_mul ih (NN_pow (NN_geom _) _)

lemma bracket {u v : PS} (hu : PlusOne u) (hv : PlusOne v) (c r : ℕ) :
    NN (u ^ c * v * ∑ i ∈ Finset.range (c + r), v ^ i - u * ∑ i ∈ Finset.range c, u ^ i) := by
  have hu0 := NN_of_PlusOne hu
  have hv0 := NN_of_PlusOne hv
  have e1 : u ^ c * v * ∑ i ∈ Finset.range (c + r), v ^ i - u * ∑ i ∈ Finset.range c, u ^ i =
      (∑ i ∈ Finset.range c, u ^ (i + 1) * (u ^ (c - (i + 1)) * v ^ (i + 1) - 1)) +
        u ^ c * v * ∑ i ∈ Finset.range r, v ^ (c + i) := by
    rw [Finset.sum_range_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have : u ^ c = u ^ (i + 1) * u ^ (c - (i + 1)) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
  rw [e1]
  refine NN_add (NN_sum _ _ fun i _ => NN_mul (NN_pow hu0 _) ?_) ?_
  · exact PlusOne_mul (PlusOne_pow hu _) (PlusOne_pow hv _)
  · exact NN_mul (NN_mul (NN_pow hu0 _) hv0) (NN_sum _ _ fun i _ => NN_pow hv0 _)

/-- One step of the injection: `X (A_e - A_{e-1}) ≤ A_{e+1} - A_e` when `c_e ≤ c_{e+1}`. -/
lemma step {e : ℕ} (he : 1 ≤ e) {Y : PS} (hY : NN Y) {c c' : ℕ} (hc : c ≤ c') :
    NN (Y * geom e ^ c * (geom (e + 1) ^ c' - 1) - X * (Y * (geom e ^ c - 1))) := by
  set u := geom e
  set v := geom (e + 1)
  obtain ⟨r, rfl⟩ : ∃ r, c' = c + r := ⟨c' - c, by omega⟩
  have hu1 : u - 1 = X ^ e * u := by
    rw [sub_eq_iff_eq_add, add_comm]; exact geom_eq he
  have hv1 : v - 1 = X ^ (e + 1) * v := by
    rw [sub_eq_iff_eq_add, add_comm]; exact geom_eq (by omega)
  have hu' : u ^ c - 1 = X ^ e * u * ∑ i ∈ Finset.range c, u ^ i := by
    rw [← geom_sum_mul, hu1]; ring
  have hv' : v ^ (c + r) - 1 = X ^ (e + 1) * v * ∑ i ∈ Finset.range (c + r), v ^ i := by
    rw [← geom_sum_mul, hv1]; ring
  have : Y * u ^ c * (v ^ (c + r) - 1) - X * (Y * (u ^ c - 1)) =
      (Y * X ^ (e + 1)) * (u ^ c * v * ∑ i ∈ Finset.range (c + r), v ^ i -
        u * ∑ i ∈ Finset.range c, u ^ i) := by
    rw [hu', hv']; ring
  rw [this]
  exact NN_mul (NN_mul hY (NN_X_pow _)) (bracket (PlusOne_geom he) (PlusOne_geom (by omega)) c r)

lemma telescope {c : ℕ → ℕ} (h0 : c 0 = 0) (h1 : c 1 = 0) :
    ∀ m : ℕ, (∀ e, 2 ≤ e → e < m + 2 → c e ≤ c (e + 1)) →
      NN ((A c (m + 2) - A c 2) - X * (A c (m + 1) - 1)) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [A_one h0 h1, sub_self, sub_self, mul_zero, sub_zero]
    intro n; simp
  | succ m ih =>
    intro hmono
    have hprev := ih fun e he1 he2 => hmono e he1 (by omega)
    have hst := step (e := m + 2) (by omega) (NN_A c (m + 1)) (hmono (m + 2) (by omega) (by omega))
    have : (A c (m + 1 + 2) - A c 2) - X * (A c (m + 1 + 1) - 1) =
        ((A c (m + 2) - A c 2) - X * (A c (m + 1) - 1)) +
          (A c (m + 1) * geom (m + 2) ^ c (m + 2) * (geom (m + 2 + 1) ^ c (m + 2 + 1) - 1) -
            X * (A c (m + 1) * (geom (m + 2) ^ c (m + 2) - 1))) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by ring, A_succ c (m + 2), show m + 1 + 1 = m + 2 by ring,
        A_succ c (m + 1)]
      ring
    rw [this]
    exact NN_add hprev hst

/-- The injection: `a_{k-1} ≤ a_k` for `2 ≤ k ≤ M`, where `a` are the coefficients of `A_M`,
provided the multiplicities are nondecreasing on `[2, M]`. -/
theorem coeff_A_mono {c : ℕ → ℕ} (h0 : c 0 = 0) (h1 : c 1 = 0) {M : ℕ}
    (hmono : ∀ e, 2 ≤ e → e < M → c e ≤ c (e + 1)) {k : ℕ} (hk2 : 2 ≤ k) (hkM : k ≤ M) :
    coeff (k - 1) (A c M) ≤ coeff k (A c M) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  have ht := telescope h0 h1 m hmono k
  have hA2 := NN_A c 2 k
  have hlow : coeff (k - 1) (A c (m + 2)) = coeff (k - 1) (A c (m + 1)) := by
    rw [show m + 2 = (m + 1) + 1 by ring, A_succ]
    exact coeff_mul_OneAdd (OneAdd_pow (OneAdd_geom le_rfl (by omega)) _) _ (by omega)
  have hsh : coeff k (X * (A c (m + 1) - 1)) = coeff (k - 1) (A c (m + 1)) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : j ≠ 0 := by omega
    rw [coeff_succ_X_mul, map_sub, coeff_one]
    simp [hj]
  rw [map_sub, map_sub, hsh] at ht
  rw [hlow]
  linarith

/-! ## Application to rectangles -/

/-- The number of remaining denominator exponents `b = i + j` equal to `e`. -/
noncomputable def mult (d L e : ℕ) : ℕ :=
  ((Finset.range (d - 1) ×ˢ Finset.range (L - 1)).filter fun x => x.1 + x.2 + 2 = e).card

lemma mult_mono (d L : ℕ) {e : ℕ} (he : e < L) : mult d L e ≤ mult d L (e + 1) := by
  unfold mult
  refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2 + 1)) ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
    omega
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)

lemma mult_small (d L : ℕ) {e : ℕ} (he : e < 2) : mult d L e = 0 := by
  unfold mult
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _; omega

/-- The coefficient map from polynomials to power series. -/
noncomputable abbrev toPS : Polynomial ℤ →+* PS := Polynomial.coeToPowerSeries.ringHom

lemma toPS_one_sub (e : ℕ) : toPS (1 - Polynomial.X ^ e) = 1 - X ^ e := by
  simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

lemma coeff_toPS (p : Polynomial ℤ) (n : ℕ) : coeff n (toPS p) = p.coeff n := by
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]

/-- Through degree `L`, the coefficients of `F` are those of `∏_b (1 - X^b)^{-1}` truncated to the
exponents `b ≤ L`. -/
lemma coeff_shifted_eq_A {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {k : ℕ} (hk : k ≤ L) :
    (shifted d L).coeff k = coeff k (A (mult d L) L) := by
  set grid := Finset.range (d - 1) ×ˢ Finset.range (L - 1)
  set Q : PS := ∏ x ∈ grid, geom (x.1 + x.2 + 2)
  have hden : toPS (denProd d L) = ∏ x ∈ grid, (1 - X ^ (x.1 + x.2 + 2)) := by
    rw [denProd, map_prod]
    exact Finset.prod_congr rfl fun x _ => toPS_one_sub _
  have hQ : Q * toPS (denProd d L) = 1 := by
    rw [hden, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun x _ => geom_mul (by omega)
  have hnum : OneAdd (L + d) (toPS (numProd d L)) := by
    rw [numProd, map_prod]
    exact OneAdd_prod _ _ fun a _ => by rw [toPS_one_sub]; exact OneAdd_one_sub (by omega)
  have h1 : toPS (shifted d L) = toPS (numProd d L) * Q := by
    have h := congrArg toPS (shifted_mul_denProd hd hL)
    rw [map_mul] at h
    calc toPS (shifted d L) = toPS (shifted d L) * (toPS (denProd d L) * Q) := by
          rw [mul_comm (toPS _) Q, hQ, mul_one]
      _ = toPS (numProd d L) * Q := by rw [← mul_assoc, h]
  have hQA : Q = A (mult d L) (L + d) := by
    rw [A]
    change ∏ x ∈ grid, geom (x.1 + x.2 + 2) = _
    rw [← Finset.prod_fiberwise_of_maps_to (s := grid) (t := Finset.range (L + d + 1))
      (g := fun x => x.1 + x.2 + 2) (by
        intro x hx
        simp only [grid, Finset.mem_product, Finset.mem_range] at hx ⊢
        omega)]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Finset.prod_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.prod_const]
    rfl
  have hAL : OneAdd (L + 1) (∏ i ∈ Finset.range d, geom (L + 1 + i) ^ mult d L (L + 1 + i)) :=
    OneAdd_prod _ _ fun i _ => OneAdd_pow (OneAdd_geom (by omega) (by omega)) _
  have hsplit : A (mult d L) (L + d) = A (mult d L) L *
      ∏ i ∈ Finset.range d, geom (L + 1 + i) ^ mult d L (L + 1 + i) := by
    rw [A, A, show L + d + 1 = (L + 1) + d by ring, Finset.prod_range_add]
  rw [← coeff_toPS, h1, mul_comm, coeff_mul_OneAdd hnum _ (by omega), hQA, hsplit,
    coeff_mul_OneAdd hAL _ (by omega)]

/-- The initial comparisons `f_{k-1} ≤ f_k` for `2 ≤ k ≤ L`, by the injection on colored
partitions. -/
theorem count_mono_initial {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {k : ℕ} (hk2 : 2 ≤ k)
    (hkL : k ≤ L) : count d L (k - 1) ≤ count d L k := by
  have h := coeff_A_mono (c := mult d L) (mult_small d L (by norm_num))
    (mult_small d L (by norm_num)) (M := L) (fun e _ he => mult_mono d L he) hk2 hkL
  rw [← coeff_shifted_eq_A hd hL (by omega), ← coeff_shifted_eq_A hd hL hkL, coeff_shifted,
    coeff_shifted] at h
  exact_mod_cast h

/-- The initial comparisons up to the longer side. -/
theorem count_mono_initial_max {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {k : ℕ} (hk2 : 2 ≤ k)
    (hk : k ≤ max d L) : count d L (k - 1) ≤ count d L k := by
  rcases le_total d L with h | h
  · exact count_mono_initial hd hL hk2 (by rw [max_eq_right h] at hk; exact hk)
  · rw [count_comm hd hL, count_comm hd hL]
    exact count_mono_initial hL hd hk2 (by rw [max_eq_left h] at hk; exact hk)

end BksRectangularTableaux
