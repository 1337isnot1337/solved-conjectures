import Conjectures.CantorMahlerKoksma.StageAlg
import Conjectures.CantorMahlerKoksma.Digits
import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# The corrections as finite sums of signed powers of the base

Up to an error `O(b^(-R x))` the difference between the algebraic number of a stage and its rational
start is `c` times a finite sum of terms `C b^(e·(x, y, z))` with integers `C`.
-/

namespace CantorMahlerKoksma

open Finset

noncomputable section

/-- The growth rate of `b^(e·(x, y, z))` when `y ≈ p x` and `z ≈ r x`. -/
def rate (p r : ℝ) (e : ℤ × ℤ × ℤ) : ℝ := e.1 + e.2.1 * p + e.2.2 * r

theorem dot_add (e e' v : ℤ × ℤ × ℤ) : dot (e + e') v = dot e v + dot e' v := by
  simp [dot]; ring

theorem rate_add (p r : ℝ) (e e' : ℤ × ℤ × ℤ) : rate p r (e + e') = rate p r e + rate p r e' := by
  simp [rate]; ring

/-- Evaluation of a Laurent polynomial at the powers of `b` given by `v`. -/
def ev (b : ℕ) (hb : b ≠ 0) (v : ℤ × ℤ × ℤ) : AddMonoidAlgebra ℤ (ℤ × ℤ × ℤ) →ₐ[ℤ] ℝ :=
  AddMonoidAlgebra.lift ℤ ℝ (ℤ × ℤ × ℤ)
    { toFun := fun e => (b : ℝ) ^ dot e.toAdd v
      map_one' := by simp [dot]
      map_mul' := fun e e' => by
        rw [toAdd_mul, dot_add, zpow_add₀ (by exact_mod_cast hb)] }

theorem ev_apply {b : ℕ} (hb : b ≠ 0) (v : ℤ × ℤ × ℤ) (Λ : AddMonoidAlgebra ℤ (ℤ × ℤ × ℤ)) :
    ev b hb v Λ = ∑ e ∈ Λ.coeff.support, (Λ.coeff e : ℝ) * (b : ℝ) ^ dot e v := by
  rw [ev, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  exact sum_congr rfl fun e _ => by rw [zsmul_eq_mul]; rfl

/-- `φ` is a Laurent polynomial in powers of `b` all of whose rates are at most `τ`. -/
def IsLau (b : ℕ) (p r τ : ℝ) (φ : ℤ × ℤ × ℤ → ℝ) : Prop :=
  ∃ Λ : AddMonoidAlgebra ℤ (ℤ × ℤ × ℤ), (∀ e ∈ Λ.coeff.support, rate p r e ≤ τ) ∧
    ∀ hb : b ≠ 0, ∀ v, φ v = ev b hb v Λ

variable {b : ℕ} {p r τ σ : ℝ} {φ ψ : ℤ × ℤ × ℤ → ℝ}

theorem IsLau.mono (h : IsLau b p r τ φ) (hτ : τ ≤ σ) : IsLau b p r σ φ := by
  obtain ⟨Λ, h1, h2⟩ := h
  exact ⟨Λ, fun e he => (h1 e he).trans hτ, h2⟩

theorem IsLau.add (h : IsLau b p r τ φ) (h' : IsLau b p r τ ψ) :
    IsLau b p r τ fun v => φ v + ψ v := by
  classical
  obtain ⟨Λ, h1, h2⟩ := h
  obtain ⟨Λ', h1', h2'⟩ := h'
  refine ⟨Λ + Λ', fun e he => ?_, fun hb v => by rw [map_add, ← h2 hb, ← h2' hb]⟩
  have : e ∈ Λ.coeff.support ∪ Λ'.coeff.support := Finsupp.support_add (by simpa using he)
  rcases mem_union.1 this with h | h
  exacts [h1 e h, h1' e h]

theorem IsLau.mul (h : IsLau b p r τ φ) (h' : IsLau b p r σ ψ) :
    IsLau b p r (τ + σ) fun v => φ v * ψ v := by
  classical
  obtain ⟨Λ, h1, h2⟩ := h
  obtain ⟨Λ', h1', h2'⟩ := h'
  refine ⟨Λ * Λ', fun e he => ?_, fun hb v => by rw [map_mul, ← h2 hb, ← h2' hb]⟩
  obtain ⟨e1, he1, e2, he2, rfl⟩ := mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ he)
  rw [rate_add]
  exact add_le_add (h1 _ he1) (h1' _ he2)

theorem isLau_term (C : ℤ) (e : ℤ × ℤ × ℤ) :
    IsLau b p r (rate p r e) fun v => (C : ℝ) * (b : ℝ) ^ dot e v := by
  refine ⟨AddMonoidAlgebra.single e C, fun e' he' => ?_, fun hb v => ?_⟩
  · have := Finsupp.support_single_subset he'
    rw [mem_singleton.1 this]
  · rw [ev, AddMonoidAlgebra.lift_single, zsmul_eq_mul]; rfl

theorem isLau_const (C : ℤ) (hτ : 0 ≤ τ) : IsLau b p r τ fun _ => (C : ℝ) := by
  have := (isLau_term (b := b) (p := p) (r := r) C 0).mono (σ := τ) (by simpa [rate] using hτ)
  simpa [dot] using this

theorem IsLau.sum {ι : Type*} (s : Finset ι) {φ : ι → ℤ × ℤ × ℤ → ℝ}
    (h : ∀ i ∈ s, IsLau b p r τ (φ i)) : IsLau b p r τ fun v => ∑ i ∈ s, φ i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun hb v => by simp⟩
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem IsLau.pow (h : IsLau b p r τ φ) (n : ℕ) : IsLau b p r (n * τ) fun v => φ v ^ n := by
  induction n with
  | zero => simpa using isLau_const (b := b) (p := p) (r := r) 1 (le_refl (0 : ℝ))
  | succ n ih =>
    simp only [pow_succ]
    exact (ih.mul h).mono (by push_cast; linarith)

theorem IsLau.aeval (h : IsLau b p r τ φ) (hτ : τ ≤ 0) (S : Polynomial ℤ) :
    IsLau b p r 0 fun v => Polynomial.aeval (φ v) S := by
  have := IsLau.sum (range (S.natDegree + 1)) (φ := fun i v => (S.coeff i : ℝ) * φ v ^ i)
    (b := b) (p := p) (r := r) (τ := 0) fun i _ =>
      ((isLau_const (S.coeff i) le_rfl).mul (h.pow i)).mono (by
        rw [zero_add]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hτ)
  simpa only [Polynomial.aeval_eq_sum_range, zsmul_eq_mul] using this

/-- `(y, z)` is near `(p x, r x)`. -/
def Near (p r K : ℝ) (x y z : ℕ) : Prop := |(y : ℝ) - p * x| ≤ K ∧ |(z : ℝ) - r * x| ≤ K

theorem dot_near {K : ℝ} {x y z : ℕ} (h : Near p r K x y z) (e : ℤ × ℤ × ℤ) :
    |(dot e (x, y, z) : ℝ) - rate p r e * x| ≤ (|(e.2.1 : ℝ)| + |(e.2.2 : ℝ)|) * K := by
  have : (dot e (x, y, z) : ℝ) - rate p r e * x =
      e.2.1 * (y - p * x) + e.2.2 * (z - r * x) := by simp [dot, rate]; ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))

/-- Dropping the terms of rate at most `-R` changes the value by `O(b^(-R x))`. -/
theorem truncate (hb : 2 ≤ b) (hτ : τ < 0) (R : ℝ) (h : IsLau b p r τ φ) :
    ∃ (T : Finset (ℤ × ℤ × ℤ)) (C : ℤ × ℤ × ℤ → ℤ), (0 : ℤ × ℤ × ℤ) ∉ T ∧
      (∀ e ∈ T, -R < rate p r e ∧ rate p r e ≤ τ) ∧ ∀ K : ℝ, ∃ κ : ℝ, 0 ≤ κ ∧
        ∀ x y z : ℕ, Near p r K x y z →
          |φ (x, y, z) - ∑ e ∈ T, (C e : ℝ) * (b : ℝ) ^ dot e (x, y, z)| ≤ (b : ℝ) ^ (κ - R * x) := by
  classical
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨Λ, h1, h2⟩ := h
  refine ⟨Λ.coeff.support.filter fun e => -R < rate p r e, Λ.coeff, ?_, ?_, fun K => ?_⟩
  · intro h0
    have := h1 0 (mem_filter.1 h0).1
    simp [rate] at this; linarith
  · intro e he
    exact ⟨(mem_filter.1 he).2, h1 e (mem_filter.1 he).1⟩
  obtain ⟨κ, k0, hκ⟩ := exists_rpow_ge hb1 (∑ e ∈ Λ.coeff.support,
    |(Λ.coeff e : ℝ)| * (b : ℝ) ^ ((|(e.2.1 : ℝ)| + |(e.2.2 : ℝ)|) * K))
  refine ⟨κ, k0, fun x y z hn => ?_⟩
  rw [h2 (by omega), ev_apply, ← sum_filter_add_sum_filter_not _ (fun e => -R < rate p r e),
    add_sub_cancel_left]
  calc _ ≤ ∑ e ∈ Λ.coeff.support with ¬ -R < rate p r e,
        |(Λ.coeff e : ℝ)| * (b : ℝ) ^ ((|(e.2.1 : ℝ)| + |(e.2.2 : ℝ)|) * K) * (b : ℝ) ^ (-R * x) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
        have h3 := not_lt.1 (mem_filter.1 he).2
        rw [abs_mul, abs_of_pos (by positivity : 0 < (b : ℝ) ^ dot e (x, y, z)), mul_assoc,
          ← Real.rpow_add hb0, ← Real.rpow_intCast]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1.le ?_) (abs_nonneg _)
        have h4 := (abs_le.1 (dot_near hn e)).2
        have : rate p r e * x ≤ -R * x := mul_le_mul_of_nonneg_right h3 (by positivity)
        linarith
    _ ≤ (∑ e ∈ Λ.coeff.support,
        |(Λ.coeff e : ℝ)| * (b : ℝ) ^ ((|(e.2.1 : ℝ)| + |(e.2.2 : ℝ)|) * K)) * (b : ℝ) ^ (-R * x) := by
        rw [sum_mul]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ (b : ℝ) ^ κ * (b : ℝ) ^ (-R * x) := by gcongr
    _ = _ := by rw [← Real.rpow_add hb0]; congr 1; ring

theorem theta_approx {b k a : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (ha : k ^ 2 ∣ a) {δ : ℝ} (hδ : 0 < δ)
    (r R : ℝ) :
    ∃ S : Polynomial ℤ, S.coeff 0 = 1 ∧ ∀ K : ℝ, ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ, ∀ x y z : ℕ, x0 ≤ x →
      Near (δ / k) r K x y z →
        |Polynomial.aeval ((((b : ℝ) ^ y) ^ k)⁻¹) S - radical k a (((b : ℝ) ^ y) ^ k)| ≤
          (b : ℝ) ^ (κ - R * x) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨n, hn⟩ := exists_nat_ge (R / δ)
  obtain ⟨S, h0, h1, -⟩ := exists_root_series hk (a := (a : ℤ)) (by exact_mod_cast ha) n
  obtain ⟨B, hB0, hB⟩ := series_approx hk h0 h1
  refine ⟨S, h0, fun K => ?_⟩
  obtain ⟨κ1, k10, hκ1⟩ := exists_rpow_ge hb1 B
  obtain ⟨x0, hx0⟩ := slope_ge hδ (κ1 + k * |K|)
  refine ⟨κ1 + (n + 1) * (k * |K|), by positivity, x0, fun x y z hx hn' => ?_⟩
  have hq : ((b : ℝ) ^ y) ^ k = (b : ℝ) ^ ((y : ℝ) * k) := by
    rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
  have hyk : δ * x - k * |K| ≤ (y : ℝ) * k := by
    have h2 := (abs_le.1 hn'.1).1
    have h3 : δ / k * x - |K| ≤ y := by linarith [le_abs_self K]
    have h4 := mul_le_mul_of_nonneg_right h3 hkR.le
    have h5 : (δ / k * x - |K|) * k = δ * x - k * |K| := by field_simp
    linarith
  have hBq : B ≤ ((b : ℝ) ^ y) ^ k := by
    rw [hq]; exact hκ1.trans (mono (by linarith [hx0 x hx]))
  refine (hB _ hBq).trans ?_
  have h6 : ((((b : ℝ) ^ y) ^ k)⁻¹) ≤ (b : ℝ) ^ (k * |K| - δ * x) := by
    rw [hq, ← Real.rpow_neg hb0.le]; exact mono (by linarith)
  calc _ ≤ (b : ℝ) ^ κ1 * ((b : ℝ) ^ (k * |K| - δ * x)) ^ (n + 1) := by gcongr
    _ = (b : ℝ) ^ (κ1 + (k * |K| - δ * x) * (n + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]; push_cast; rfl
    _ ≤ _ := by
        refine mono ?_
        rw [div_le_iff₀ hδ] at hn
        have hx' : (0 : ℝ) ≤ x := by positivity
        have : R * x ≤ (n * δ) * x := by gcongr
        nlinarith [mul_nonneg hδ.le hx']

/-- The size of `B Y θ` for near exponents, with explicit additive constant. -/
theorem size_near {b k a : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (δ K : ℝ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ {x y z : ℕ}, Near (δ / k) ((1 - 1 / k) * δ) K x y z →
      (1 + (b : ℝ) ^ z) * rootZ b k a y ≤ (b : ℝ) ^ (δ * x + κ) := by
  obtain ⟨κ, h0, h⟩ := size_BZ (a := a) hb hk δ K
  refine ⟨κ, h0, fun {x y z} hn => (h (M := 1) (x := x) (t := 0) (P := 1) (u := 0) ⟨hn.1, hn.2, ?_, by simp, by simp⟩).2⟩
  simpa using (abs_nonneg _).trans hn.1

/-- The factor `Y (S(1/q) - 1)` as a Laurent polynomial of rate `δ/k - δ`. -/
theorem isLau_series {b k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) (S : Polynomial ℤ) :
    IsLau b (δ / k) r 0 (fun v => Polynomial.aeval ((b : ℝ) ^ dot (0, -(k : ℤ), 0) v) S) ∧
      (S.coeff 0 = 1 → IsLau b (δ / k) r (-δ)
        (fun v => Polynomial.aeval ((b : ℝ) ^ dot (0, -(k : ℤ), 0) v) S - 1)) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hq : IsLau b (δ / k) r (-δ) fun v => (b : ℝ) ^ dot (0, -(k : ℤ), 0) v := by
    have := isLau_term (b := b) (p := δ / k) (r := r) 1 (0, -(k : ℤ), 0)
    have e : rate (δ / k) r (0, -(k : ℤ), 0) = -δ := by simp [rate]; field_simp
    rw [e] at this
    simpa using this
  refine ⟨hq.aeval (by linarith) S, fun h0 => ?_⟩
  have h1 := hq.mul (hq.aeval (by linarith) S.divX)
  rw [add_zero] at h1
  convert h1 using 2 with v
  conv_lhs => rw [← Polynomial.X_mul_divX_add S, h0]
  simp

theorem lau_term' {b : ℕ} {p r : ℝ} (e : ℤ × ℤ × ℤ) :
    IsLau b p r (rate p r e) fun v => (b : ℝ) ^ dot e v := by
  simpa using isLau_term (b := b) (p := p) (r := r) 1 e

/-- The factor `B Y`. -/
theorem isLau_BY {b k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    IsLau b (δ / k) ((1 - 1 / k) * δ) δ
      fun v => (1 + (b : ℝ) ^ dot (0, 0, 1) v) * (b : ℝ) ^ dot (0, 1, 0) v := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 ≤ (1 - 1 / (k : ℝ)) * δ := by
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk1
    exact mul_nonneg (by linarith) hδ.le
  have h1 := (isLau_const (b := b) (p := δ / k) 1 hr).add ((lau_term' (b := b) (p := δ / k)
    (r := (1 - 1 / k) * δ) (0, 0, 1)).mono (by simp [rate]))
  refine ((by simpa using h1 : IsLau _ _ _ _ _).mul (lau_term' (0, 1, 0))).mono (le_of_eq ?_)
  simp [rate]; field_simp; ring

theorem dots (b x y z k : ℕ) : (b : ℝ) ^ dot (0, 0, 1) (x, y, z) = (b : ℝ) ^ z ∧
    (b : ℝ) ^ dot (0, 1, 0) (x, y, z) = (b : ℝ) ^ y ∧
    (b : ℝ) ^ dot (-1, 0, 0) (x, y, z) = ((b : ℝ) ^ x)⁻¹ ∧
    (b : ℝ) ^ dot (0, -(k : ℤ), 0) (x, y, z) = (((b : ℝ) ^ y) ^ k)⁻¹ := by
  refine ⟨by simp [dot], by simp [dot], by simp [dot], ?_⟩
  simp only [dot, zero_mul, add_zero, zero_add]
  rw [neg_mul, zpow_neg, mul_comm, zpow_mul, zpow_natCast, zpow_natCast]

/-- The correction of the first row. -/
theorem lau_one {b k a : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (ha : k ^ 2 ∣ a) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (R : ℝ) :
    ∃ φ, IsLau b (δ / k) ((1 - 1 / k) * δ) (-1) φ ∧ ∀ K : ℝ, ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ,
      ∀ x y z : ℕ, x0 ≤ x → Near (δ / k) ((1 - 1 / k) * δ) K x y z →
        |(1 + (b : ℝ) ^ z) * (rootZ b k a y - (b : ℝ) ^ y) / (b : ℝ) ^ x - φ (x, y, z)| ≤
          (b : ℝ) ^ (κ - R * x) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨S, h0, hS⟩ := theta_approx hb hk ha hδ ((1 - 1 / k) * δ) R
  refine ⟨_, (((isLau_BY hk hδ).mul ((isLau_series hk hδ _ S).2 h0)).mul
    (lau_term' (-1, 0, 0))).mono (by simp [rate]), fun K => ?_⟩
  obtain ⟨κ1, k1, x0, h1⟩ := hS K
  obtain ⟨κ2, k2, h2⟩ := size_near (a := a) hb hk δ K
  refine ⟨κ1 + κ2, by positivity, x0, fun x y z hx hn => ?_⟩
  obtain ⟨d1, d2, d3, d4⟩ := dots b x y z k
  simp only [d1, d2, d3, d4]
  have hY : (1 + (b : ℝ) ^ z) * (b : ℝ) ^ y ≤ (b : ℝ) ^ (δ * x + κ2) :=
    le_trans (by gcongr; exact (rootZ_bounds (by omega) hk).1) (h2 hn)
  have e : (1 + (b : ℝ) ^ z) * (rootZ b k a y - (b : ℝ) ^ y) / (b : ℝ) ^ x -
      (1 + (b : ℝ) ^ z) * (b : ℝ) ^ y * (Polynomial.aeval ((((b : ℝ) ^ y) ^ k)⁻¹) S - 1) *
        ((b : ℝ) ^ x)⁻¹ = -((1 + (b : ℝ) ^ z) * (b : ℝ) ^ y / (b : ℝ) ^ x *
        (Polynomial.aeval ((((b : ℝ) ^ y) ^ k)⁻¹) S - radical k a (((b : ℝ) ^ y) ^ k))) := by
    rw [rootZ]; ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ (b : ℝ) ^ (δ * x + κ2) / (b : ℝ) ^ (x : ℝ) * (b : ℝ) ^ (κ1 - R * x) := by
        rw [Real.rpow_natCast]; gcongr; exact h1 x y z hx hn
    _ = (b : ℝ) ^ (δ * x + κ2 - x + (κ1 - R * x)) := by
        rw [Real.rpow_add hb0 _ (κ1 - R * x), Real.rpow_sub hb0 _ (x : ℝ)]
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
        have : δ * x ≤ 1 * x := by gcongr
        linarith

theorem abs_pow_sub_pow_le {s t M : ℝ} (hs : |s| ≤ M) (ht : |t| ≤ M) (h : ℕ) :
    |s ^ h - t ^ h| ≤ h * M ^ (h - 1) * |s - t| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hs
  rw [← geom_sum₂_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ i ∈ range h, M ^ (h - 1) := by
        refine sum_le_sum fun i hi => ?_
        have : h - 1 = i + (h - 1 - i) := by simp at hi; omega
        rw [abs_mul, abs_pow, abs_pow]
        conv_rhs => rw [this, pow_add]
        gcongr
    _ = _ := by simp

/-- The correction of the second row. -/
theorem lau_two {b k a : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (ha : k ^ 2 ∣ a) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (R : ℝ) :
    ∃ φ, IsLau b (δ / k) ((1 - 1 / k) * δ) (-1) φ ∧ ∀ K : ℝ, ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ,
      ∀ x y z : ℕ, x0 ≤ x → Near (δ / k) ((1 - 1 / k) * δ) K x y z →
        |1 / ((b : ℝ) ^ x - (1 + (b : ℝ) ^ z) * rootZ b k a y) - φ (x, y, z)| ≤
          (b : ℝ) ^ (κ - R * x) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  obtain ⟨S, h0, hS⟩ := theta_approx hb hk ha hδ ((1 - 1 / k) * δ) (|R|)
  obtain ⟨n, hn⟩ := exists_nat_ge (R / (1 - δ))
  have hw := (isLau_BY (b := b) hk hδ).mul (isLau_series hk hδ ((1 - 1 / k) * δ) S).1
  have hXi : IsLau b (δ / k) ((1 - 1 / k) * δ) (-1) fun v => (b : ℝ) ^ dot (-1, 0, 0) v :=
    (lau_term' (-1, 0, 0)).mono (by simp [rate])
  refine ⟨_, IsLau.sum (range n) (τ := -1) fun h _ => ((hXi.mul (hw.pow h)).mul (hXi.pow h)).mono (by
    rw [add_zero]; nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]), fun K => ?_⟩
  obtain ⟨κ1, k1, x1, h1⟩ := hS K
  obtain ⟨κ2, k2, h2⟩ := size_near (a := a) hb hk δ K
  obtain ⟨κ3, k3, h3⟩ := exists_rpow_ge hb1 (2 + n * n : ℝ)
  obtain ⟨x2, hx2⟩ := slope_ge (ε := 1 - δ) (by linarith) (κ1 + κ2 + 2)
  refine ⟨κ1 + (n + 1) * κ2 + κ3, by positivity, max x1 x2, fun x y z hx hnr => ?_⟩
  obtain ⟨d1, d2, d3, d4⟩ := dots b x y z k
  simp only [d1, d2, d3, d4]
  set X : ℝ := (b : ℝ) ^ x with hX
  have hXr : X = (b : ℝ) ^ (x : ℝ) := (Real.rpow_natCast _ _).symm
  have hX0 : 0 < X := by positivity
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  set BY : ℝ := (1 + (b : ℝ) ^ z) * (b : ℝ) ^ y with hBY
  have hBY0 : 0 ≤ BY := by positivity
  set θ := radical k a (((b : ℝ) ^ y) ^ k) with hθ
  set σ := Polynomial.aeval ((((b : ℝ) ^ y) ^ k)⁻¹) S with hσ
  have hw0 : (1 + (b : ℝ) ^ z) * rootZ b k a y = BY * θ := by rw [rootZ]; ring
  have hsz := h2 hnr
  have hY : BY ≤ (b : ℝ) ^ (δ * x + κ2) :=
    le_trans (by rw [hBY]; gcongr; exact (rootZ_bounds (by omega) hk).1) hsz
  rw [hw0] at hsz ⊢
  have hL := hx2 x (by omega)
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hwn : 0 ≤ BY * θ := by
    rw [← hw0]
    exact mul_nonneg (by positivity)
      (le_trans (by positivity) (rootZ_bounds (by omega : 0 < b) hk).1)
  have hhalf : BY * θ ≤ X / 4 := by
    calc _ ≤ (b : ℝ) ^ ((x : ℝ) - 2) := hsz.trans (mono (by linarith))
      _ = X / b ^ 2 := by rw [Real.rpow_sub hb0, ← hXr]; norm_num
      _ ≤ X / 4 := by gcongr; nlinarith
  have hdiff : |BY * σ - BY * θ| ≤ (b : ℝ) ^ (δ * x + κ2 + (κ1 - |R| * x)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hBY0, Real.rpow_add hb0]
    gcongr; exact h1 x y z (by omega) hnr
  have hdiff4 : |BY * σ - BY * θ| ≤ X / 4 := by
    calc _ ≤ (b : ℝ) ^ ((x : ℝ) - 2) := hdiff.trans (mono (by
          have : 0 ≤ |R| * x := by positivity
          linarith))
      _ = X / b ^ 2 := by rw [Real.rpow_sub hb0, ← hXr]; norm_num
      _ ≤ X / 4 := by gcongr; nlinarith
  have hs1 : |BY * σ| ≤ X := by
    have := abs_add_le (BY * σ - BY * θ) (BY * θ)
    rw [sub_add_cancel, abs_of_nonneg hwn] at this; linarith
  have hs2 : |BY * θ| ≤ X := by rw [abs_of_nonneg hwn]; linarith
  -- the geometric series
  have hgeo : 1 / (X - BY * θ) = ∑ h ∈ range n, X⁻¹ * (BY * θ) ^ h * (X⁻¹) ^ h +
      (BY * θ / X) ^ n / (X - BY * θ) := by
    have hne : X - BY * θ ≠ 0 := by linarith
    have hr1 : BY * θ / X ≠ 1 := by rw [Ne, div_eq_one_iff_eq hX0.ne']; linarith
    have e1 : ∀ h ∈ range n, X⁻¹ * (BY * θ) ^ h * (X⁻¹) ^ h = X⁻¹ * (BY * θ / X) ^ h := by
      intro h _; rw [div_eq_mul_inv, mul_pow (BY * θ)]; ring
    rw [sum_congr rfl e1, ← mul_sum, geom_sum_eq hr1]
    have : BY * θ / X - 1 = -((X - BY * θ) / X) := by field_simp; ring
    rw [this]; field_simp; ring
  rw [hgeo, add_sub_right_comm, ← sum_sub_distrib]
  have part1 : |∑ h ∈ range n, (X⁻¹ * (BY * θ) ^ h * (X⁻¹) ^ h - X⁻¹ * (BY * σ) ^ h * (X⁻¹) ^ h)| ≤
      (n * n) * (b : ℝ) ^ (κ1 + κ2 - R * x) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ h ∈ range n, n * (b : ℝ) ^ (κ1 + κ2 - R * x) := by
          refine sum_le_sum fun h hh => ?_
          rcases Nat.eq_zero_or_pos h with rfl | hpos
          · simp; positivity
          have hhn : (h : ℝ) ≤ n := by exact_mod_cast (mem_range.1 hh).le
          rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < X⁻¹),
            abs_of_pos (by positivity : 0 < (X⁻¹) ^ h)]
          have e2 := abs_pow_sub_pow_le hs2 hs1 h
          rw [abs_sub_comm (BY * θ)] at e2
          have e3 : X ^ h = X * X ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
          calc _ ≤ X⁻¹ * (h * X ^ (h - 1) * (b : ℝ) ^ (δ * x + κ2 + (κ1 - |R| * x))) * (X⁻¹) ^ h := by
                gcongr; exact e2.trans (by gcongr)
            _ = h * ((b : ℝ) ^ (δ * x + κ2 + (κ1 - |R| * x)) / X / X) := by
                rw [inv_pow, e3]; field_simp
            _ ≤ n * ((b : ℝ) ^ (δ * x + κ2 + (κ1 - |R| * x)) / X) := by
                gcongr; exact div_le_self (by positivity) hX1
            _ = n * (b : ℝ) ^ (δ * x + κ2 + (κ1 - |R| * x) - x) := by
                rw [Real.rpow_sub hb0 _ (x : ℝ), ← hXr]
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_left (mono ?_) (by positivity)
                have : R * x ≤ |R| * x := by gcongr; exact le_abs_self R
                have : δ * x ≤ 1 * x := by gcongr
                linarith
      _ = _ := by simp; ring
  have part2 : |(BY * θ / X) ^ n / (X - BY * θ)| ≤ 2 * (b : ℝ) ^ (n * κ2 - R * x) := by
    have hp : 1 / 2 ≤ X - BY * θ := by linarith
    have hp0 : 0 < X - BY * θ := by linarith
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ ((b : ℝ) ^ (δ * x + κ2) / X) ^ n / (1 / 2) := by gcongr
      _ = 2 * (b : ℝ) ^ ((δ * x + κ2 - x) * n) := by
          rw [hXr, ← Real.rpow_sub hb0, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; ring
      _ ≤ _ := by
          gcongr
          · exact hb1.le
          · rw [div_le_iff₀ (by linarith)] at hn
            have : R * x ≤ n * (1 - δ) * x := by gcongr
            linarith
  calc _ ≤ (n * n) * (b : ℝ) ^ (κ1 + κ2 - R * x) + 2 * (b : ℝ) ^ (n * κ2 - R * x) :=
        (abs_add_le _ _).trans (add_le_add part1 part2)
    _ ≤ (n * n) * (b : ℝ) ^ (κ1 + (n + 1) * κ2 - R * x) +
        2 * (b : ℝ) ^ (κ1 + (n + 1) * κ2 - R * x) := by
        have hnk : 0 ≤ n * κ2 := by positivity
        gcongr
        · exact hb1.le
        · linarith
        · exact hb1.le
        · linarith
    _ = (2 + n * n) * (b : ℝ) ^ (κ1 + (n + 1) * κ2 - R * x) := by ring
    _ ≤ (b : ℝ) ^ κ3 * (b : ℝ) ^ (κ1 + (n + 1) * κ2 - R * x) := by gcongr
    _ = _ := by rw [← Real.rpow_add hb0]; congr 1; ring

end

end CantorMahlerKoksma
