import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Bukh independent distances: the finite Fourier test

The exponential `e t = exp(2πit)`, finite orthogonality on `(ℤ/M)^ι`, and the Hoffman-type
Fourier test of Section 1 of `finite.md`.
-/

namespace BukhIndependentDistances

open Complex Finset

noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

lemma ite_pos' {P : Prop} [Decidable P] {α : Type*} (a b : α) (h : P) :
    (if P then a else b) = a := by simp [h]

lemma ite_neg' {P : Prop} [Decidable P] {α : Type*} (a b : α) (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

lemma e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have : (2 * Real.pi * Complex.I * t) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma e_int (n : ℤ) : e n = 1 := by
  unfold e; rw [Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩

lemma e_sub (a b : ℝ) : e (a - b) = e a * (starRingEnd ℂ) (e b) := by
  have h1 : e (a - b) * e b = e a := by rw [← e_add]; ring_nf
  have h2 : e b * (starRingEnd ℂ) (e b) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e]; simp
  calc e (a - b) = e (a - b) * (e b * (starRingEnd ℂ) (e b)) := by rw [h2, mul_one]
    _ = e a * (starRingEnd ℂ) (e b) := by rw [← mul_assoc, h1]

lemma e_neg (t : ℝ) : e (-t) = (starRingEnd ℂ) (e t) := by
  have := e_sub 0 t; rwa [zero_sub, e_zero, one_mul] at this

lemma e_nat_mul (k : ℕ) (t : ℝ) : e (k * t) = e t ^ k := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma e_sum {α : Type*} (s : Finset α) (f : α → ℝ) : e (∑ a ∈ s, f a) = ∏ a ∈ s, e (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, e_add, ih]

lemma e_add_int (t : ℝ) (n : ℤ) : e (t + n) = e t := by rw [e_add, e_int, mul_one]

lemma e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ n : ℤ, t = n := by
  constructor
  · intro h
    unfold e at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((t : ℂ)) = (n : ℂ) := by
      have h2 : (2 * Real.pi * Complex.I) * (t : ℂ) = (2 * Real.pi * Complex.I) * (n : ℂ) := by
        rw [hn]; ring
      exact mul_left_cancel₀ hpi h2
    exact_mod_cast this
  · rintro ⟨n, rfl⟩; exact e_int n

/-- One-dimensional orthogonality. -/
lemma sum_e_fin (M : ℕ) (hM : 0 < M) (n : ℤ) (hn : |n| < M) :
    ∑ k : Fin M, e ((k : ℝ) / M * n) = if n = 0 then (M : ℂ) else 0 := by
  split_ifs with h0
  · subst h0; simp [e_zero]
  · have hrw : ∀ k : Fin M, e ((k : ℝ) / M * n) = e ((n : ℝ) / M) ^ (k : ℕ) := by
      intro k; rw [← e_nat_mul]; congr 1; ring
    simp_rw [hrw]
    rw [Fin.sum_univ_eq_sum_range (fun k => e ((n : ℝ) / M) ^ k) M]
    have hne : e ((n : ℝ) / M) ≠ 1 := by
      intro h
      obtain ⟨j, hj⟩ := (e_eq_one_iff _).1 h
      have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      have : (n : ℝ) = j * M := by field_simp at hj; linarith
      have hz : n = j * M := by exact_mod_cast this
      have : j = 0 := by
        by_contra hj0
        have : (M : ℤ) ≤ |n| := by
          rw [hz, abs_mul]
          have : (1 : ℤ) ≤ |j| := Int.one_le_abs hj0
          have hM0 : (0 : ℤ) ≤ |(M : ℤ)| := abs_nonneg _
          calc (M : ℤ) = 1 * |(M : ℤ)| := by simp
            _ ≤ |j| * |(M : ℤ)| := by gcongr
        omega
      apply h0; rw [hz, this, zero_mul]
    rw [geom_sum_eq hne]
    have : e ((n : ℝ) / M) ^ M = 1 := by
      rw [← e_nat_mul]
      have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      have : (M : ℝ) * ((n : ℝ) / M) = (n : ℝ) := by field_simp
      rw [this, e_int]
    rw [this]; simp

/-- Multi-dimensional orthogonality. -/
lemma sum_e_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (hM : 0 < M) (n : ι → ℤ)
    (hn : ∀ l, |n l| < M) :
    ∑ k : ι → Fin M, e (∑ l, (k l : ℝ) / M * n l) =
      if n = 0 then (M : ℂ) ^ (Fintype.card ι) else 0 := by
  simp_rw [e_sum]
  rw [← Fintype.prod_sum (fun l (j : Fin M) => e ((j : ℝ) / M * n l))]
  simp_rw [sum_e_fin M hM _ (hn _)]
  split_ifs with h
  · subst h; simp
  · obtain ⟨l, hl⟩ : ∃ l, n l ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

section Hoffman

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Discrete Fourier transform on `(ℤ/M)^ι` of `f` restricted to `B`. -/
noncomputable def fhat (M : ℕ) (B : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) (k : ι → Fin M) : ℂ :=
  ∑ v ∈ B, (f v : ℂ) * e (∑ l, (k l : ℝ) / M * v l)

lemma fhat_identity (M : ℕ) (hM : 0 < M) (B : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) (n : ι → ℤ)
    (hB : ∀ v ∈ B, ∀ w ∈ B, ∀ l, |v l - w l + n l| < M) :
    ∑ k : ι → Fin M, (Complex.normSq (fhat M B f k) : ℂ) * e (∑ l, (k l : ℝ) / M * n l) =
      (M : ℂ) ^ Fintype.card ι *
        ((∑ v ∈ B, ∑ w ∈ B, if w = v + n then f v * f w else 0 : ℝ) : ℂ) := by
  have key : ∀ k : ι → Fin M,
      (Complex.normSq (fhat M B f k) : ℂ) * e (∑ l, (k l : ℝ) / M * n l)
        = ∑ v ∈ B, ∑ w ∈ B, ((f v * f w : ℝ) : ℂ) *
            e (∑ l, (k l : ℝ) / M * ((v l - w l + n l : ℤ) : ℝ)) := by
    intro k
    rw [← Complex.mul_conj, fhat, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [map_mul, Complex.conj_ofReal, ← e_neg]
    have : ∑ l, (k l : ℝ) / M * ((v l - w l + n l : ℤ) : ℝ) =
        (∑ l, (k l : ℝ) / M * v l) + -(∑ l, (k l : ℝ) / M * w l) +
          ∑ l, (k l : ℝ) / M * n l := by
      push_cast
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [this, e_add, e_add]; push_cast; ring
  simp_rw [key]
  rw [Finset.sum_comm, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.sum_comm, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  rw [← Finset.mul_sum]
  rw [sum_e_pi M hM (fun l => v l - w l + n l) (hB v hv w hw)]
  have hiff : (fun l => v l - w l + n l) = 0 ↔ w = v + n := by
    constructor
    · intro h; funext l; have := congrFun h l; simp at this; simp; linarith
    · intro h; subst h; funext l; simp
  by_cases h : w = v + n
  · rw [ite_pos' _ _ (hiff.2 h), ite_pos' _ _ h]
    push_cast; ring
  · have h' : ¬ (fun l => v l - w l + n l) = 0 := fun h' => h (hiff.1 h')
    simp only [h', h, ↓reduceIte]; simp

lemma hoffman {Ω : Type*} [Fintype Ω] (g : Ω → ι → ℤ) (δ : ℝ)
    (h : ∀ θ : ι → ℝ, -(δ * Fintype.card Ω) ≤ (∑ ω, e (∑ l, θ l * g ω l)).re)
    (M : ℕ) (hM : 0 < M) (B : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ)
    (hB0 : ∀ v ∈ B, ∀ w ∈ B, ∀ l, |v l - w l + 0| < M)
    (hB : ∀ v ∈ B, ∀ w ∈ B, ∀ ω l, |v l - w l + g ω l| < M) :
    -(δ * Fintype.card Ω) * ∑ v ∈ B, f v ^ 2 ≤
      ∑ ω, ∑ v ∈ B, ∑ w ∈ B, if w = v + g ω then f v * f w else 0 := by
  set r : (ι → Fin M) → ℝ := fun k => Complex.normSq (fhat M B f k) with hr
  have hr0 : ∀ k, 0 ≤ r k := fun k => Complex.normSq_nonneg _
  have hMpos : (0 : ℝ) < (M : ℝ) ^ Fintype.card ι := by positivity
  -- real identity for a shift
  have hid : ∀ n : ι → ℤ, (∀ v ∈ B, ∀ w ∈ B, ∀ l, |v l - w l + n l| < M) →
      (M : ℝ) ^ Fintype.card ι * (∑ v ∈ B, ∑ w ∈ B, if w = v + n then f v * f w else 0) =
        ∑ k : ι → Fin M, r k * (e (∑ l, (k l : ℝ) / M * n l)).re := by
    intro n hn
    have := congrArg Complex.re (fhat_identity M hM B f n hn)
    rw [Complex.re_sum] at this
    simp only [Complex.re_ofReal_mul] at this
    rw [this]
    have : ((M : ℂ) ^ Fintype.card ι) = (((M : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul, Complex.ofReal_re]
  have h0 := hid 0 hB0
  simp only [add_zero, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
    e_zero, Complex.one_re, mul_one] at h0
  have hsq : (∑ v ∈ B, ∑ w ∈ B, if w = v then f v * f w else 0) = ∑ v ∈ B, f v ^ 2 := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [Finset.sum_ite_eq' B v (fun w => f v * f w)]; simp only [hv, ↓reduceIte]; ring
  rw [hsq] at h0
  have hsum : (M : ℝ) ^ Fintype.card ι *
      (∑ ω, ∑ v ∈ B, ∑ w ∈ B, if w = v + g ω then f v * f w else 0) =
        ∑ k : ι → Fin M, r k * (∑ ω, e (∑ l, (k l : ℝ) / M * g ω l)).re := by
    rw [Finset.mul_sum]
    have hω := fun ω => hid (g ω) (fun v hv w hw l => hB v hv w hw ω l)
    simp_rw [hω]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Complex.re_sum, Finset.mul_sum]
  have hlow : ∑ k : ι → Fin M, r k * (-(δ * Fintype.card Ω)) ≤
      ∑ k : ι → Fin M, r k * (∑ ω, e (∑ l, (k l : ℝ) / M * g ω l)).re := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact mul_le_mul_of_nonneg_left (h (fun l => (k l : ℝ) / M)) (hr0 k)
  rw [← Finset.sum_mul, ← h0, ← hsum] at hlow
  have : (M : ℝ) ^ Fintype.card ι * (-(δ * Fintype.card Ω) * ∑ v ∈ B, f v ^ 2) ≤
      (M : ℝ) ^ Fintype.card ι *
        (∑ ω, ∑ v ∈ B, ∑ w ∈ B, if w = v + g ω then f v * f w else 0) := by
    linarith
  exact le_of_mul_le_mul_left this hMpos

end Hoffman

lemma colour_gram {q : ℕ} (hq : 0 < q) (x y : Fin q) :
    ∑ a : Fin q, ((if x = a then (1 : ℝ) else 0) - 1 / q) * ((if y = a then (1 : ℝ) else 0) - 1 / q)
      = (if x = y then 1 else 0) - 1 / q := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have : ∀ a : Fin q, ((if x = a then (1 : ℝ) else 0) - 1 / q) *
      ((if y = a then (1 : ℝ) else 0) - 1 / q) =
      (if x = a then (if y = a then 1 else 0) else 0) - (1 / q) * (if x = a then 1 else 0)
        - (1 / q) * (if y = a then 1 else 0) + 1 / q ^ 2 := by
    intro a; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]; field_simp; ring
  · have hyx : ¬ y = x := fun h => hxy h.symm
    simp only [hxy, hyx, ↓reduceIte]; field_simp; ring

theorem fourier_test {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] (g : Ω → ι → ℤ) (q : ℕ) (hq : 0 < q)
    (h : ∀ θ : ι → ℝ, -((1 / (2 * q) : ℝ) * Fintype.card Ω) ≤ (∑ ω, e (∑ l, θ l * g ω l)).re) :
    ∃ B : Finset (ι → ℤ), ∀ c : (ι → ℤ) → Fin q,
      ∃ v ∈ B, ∃ ω, v + g ω ∈ B ∧ c v = c (v + g ω) := by
  classical
  set G : ℤ := ∑ ω, ∑ l, |g ω l| with hGdef
  have hG : ∀ ω l, |g ω l| ≤ G := by
    intro ω l
    calc |g ω l| ≤ ∑ l', |g ω l'| :=
          Finset.single_le_sum (f := fun l' => |g ω l'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ l)
      _ ≤ G := Finset.single_le_sum (f := fun ω' => ∑ l', |g ω' l'|)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ ω)
  have hG0 : 0 ≤ G := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  set a := Fintype.card ι with ha
  set N : ℤ := 4 * (a + 1) * G + 1 with hN
  have hN1 : 1 ≤ N := by
    have : 0 ≤ 4 * ((a : ℤ) + 1) * G := by positivity
    omega
  set B : Finset (ι → ℤ) := Fintype.piFinset (fun _ : ι => Finset.Ico (0 : ℤ) N) with hBdef
  have memB : ∀ v : ι → ℤ, v ∈ B ↔ ∀ l, 0 ≤ v l ∧ v l < N := by
    intro v; simp [hBdef, Fintype.mem_piFinset]
  refine ⟨B, fun c => ?_⟩
  by_contra hcon
  push Not at hcon
  set M : ℕ := (N + G).toNat with hMdef
  have hMz : (M : ℤ) = N + G := Int.toNat_of_nonneg (by omega)
  have hM : 0 < M := by omega
  have hB : ∀ v ∈ B, ∀ w ∈ B, ∀ ω l, |v l - w l + g ω l| < M := by
    intro v hv w hw ω l
    have h1 := (memB v).1 hv l; have h2 := (memB w).1 hw l
    have h3 := abs_le.1 (hG ω l)
    rw [hMz, abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hB0 : ∀ v ∈ B, ∀ w ∈ B, ∀ l, |v l - w l + 0| < M := by
    intro v hv w hw l
    have h1 := (memB v).1 hv l; have h2 := (memB w).1 hw l
    rw [hMz, abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  set δ : ℝ := 1 / (2 * q) with hδ
  let f : Fin q → (ι → ℤ) → ℝ := fun col v => (if c v = col then 1 else 0) - 1 / q
  have H := fun col : Fin q => hoffman g δ h M hM B (f col) hB0 hB
  have Hsum := Finset.sum_le_sum (fun col (_ : col ∈ (Finset.univ : Finset (Fin q))) => H col)
  -- left side
  have hL : ∑ col : Fin q, -(δ * Fintype.card Ω) * ∑ v ∈ B, f col v ^ 2 =
      -(δ * Fintype.card Ω) * (B.card * (1 - 1 / q)) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    have : ∀ v ∈ B, ∑ col : Fin q, f col v ^ 2 = 1 - 1 / q := by
      intro v _
      have := colour_gram hq (c v) (c v)
      simp only [↓reduceIte] at this
      rw [← this]; refine Finset.sum_congr rfl (fun col _ => ?_); simp only [f]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  -- right side
  have hR : ∑ col : Fin q, ∑ ω, ∑ v ∈ B, ∑ w ∈ B,
      (if w = v + g ω then f col v * f col w else 0) =
      ∑ ω, ∑ v ∈ B, (if v + g ω ∈ B then -(1 / (q : ℝ)) else 0) := by
    calc ∑ col : Fin q, ∑ ω, ∑ v ∈ B, ∑ w ∈ B,
          (if w = v + g ω then f col v * f col w else 0)
        = ∑ ω, ∑ col : Fin q, ∑ v ∈ B, ∑ w ∈ B,
          (if w = v + g ω then f col v * f col w else 0) := Finset.sum_comm
      _ = ∑ ω, ∑ v ∈ B, ∑ col : Fin q, ∑ w ∈ B,
          (if w = v + g ω then f col v * f col w else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ ω, ∑ v ∈ B, ∑ w ∈ B, ∑ col : Fin q,
          (if w = v + g ω then f col v * f col w else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ ω, ∑ v ∈ B, ∑ w ∈ B,
          (if w = v + g ω then ((if c v = c w then 1 else 0) - 1 / (q : ℝ)) else 0) := by
            refine Finset.sum_congr rfl (fun ω _ => Finset.sum_congr rfl (fun v _ =>
              Finset.sum_congr rfl (fun w _ => ?_)))
            by_cases hw : w = v + g ω
            · simp only [hw, ↓reduceIte]
              rw [← colour_gram hq (c v) (c (v + g ω))]
            · simp only [hw, ↓reduceIte, Finset.sum_const_zero]
      _ = ∑ ω, ∑ v ∈ B, (if v + g ω ∈ B then -(1 / (q : ℝ)) else 0) := by
            refine Finset.sum_congr rfl (fun ω _ => Finset.sum_congr rfl (fun v hv => ?_))
            rw [Finset.sum_ite_eq' B (v + g ω)
              (fun w => (if c v = c w then (1 : ℝ) else 0) - 1 / (q : ℝ))]
            by_cases hm : v + g ω ∈ B
            · simp only [hm, ↓reduceIte, hcon v hv ω hm]; ring
            · simp only [hm, ↓reduceIte]
  rw [hL, hR] at Hsum
  -- overlap lower bound
  set B' : Finset (ι → ℤ) := Fintype.piFinset (fun _ : ι => Finset.Ico G (N - G)) with hB'def
  have hB'card : (B'.card : ℝ) = ((N : ℝ) - 2 * G) ^ a := by
    rw [hB'def, Fintype.card_piFinset]
    simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ]
    have : (N - G - G) = N - 2 * G := by ring
    rw [this]
    have hnn : 0 ≤ N - 2 * G := by
      have : 0 ≤ (a : ℤ) * G := by positivity
      nlinarith
    have hc : (((N - 2 * G).toNat : ℕ) : ℝ) = ((N - 2 * G : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    rw [Nat.cast_pow, hc]; push_cast; rfl
  have hBcard : (B.card : ℝ) = (N : ℝ) ^ a := by
    rw [hBdef, Fintype.card_piFinset]
    simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ, sub_zero]
    have hc : (((N).toNat : ℕ) : ℝ) = ((N : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [Nat.cast_pow, hc]
  have hov : ∀ ω, (B'.card : ℝ) ≤ ∑ v ∈ B, (if v + g ω ∈ B then (1 : ℝ) else 0) := by
    intro ω
    rw [Finset.sum_boole]
    have : B' ⊆ B.filter (fun v => v + g ω ∈ B) := by
      intro v hv
      rw [hB'def, Fintype.mem_piFinset] at hv
      simp only [Finset.mem_Ico] at hv
      rw [Finset.mem_filter, memB, memB]
      have hGa : 0 ≤ G := hG0
      refine ⟨fun l => ⟨by linarith [(hv l).1], by linarith [(hv l).2]⟩, fun l => ?_⟩
      have h3 := abs_le.1 (hG ω l)
      simp only [Pi.add_apply]
      constructor <;> linarith [(hv l).1, (hv l).2, h3.1, h3.2]
    exact_mod_cast Finset.card_le_card this
  -- Bernoulli
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : (0:ℤ) < N)
  have hbern : (N : ℝ) ^ a < 2 * ((N : ℝ) - 2 * G) ^ a := by
    have hx : (-2 : ℝ) ≤ -(2 * G) / N := by
      rw [le_div_iff₀ hNpos]
      have : (0 : ℝ) ≤ (a : ℝ) * G := by positivity
      have hG0' : (0 : ℝ) ≤ G := by exact_mod_cast hG0
      have hNr : (N : ℝ) = 4 * (a + 1) * G + 1 := by rw [hN]; push_cast; ring
      rw [hNr]; nlinarith
    have hb := one_add_mul_le_pow hx a
    have hfac : ((N : ℝ) - 2 * G) ^ a = (N : ℝ) ^ a * (1 + -(2 * G) / N) ^ a := by
      rw [← mul_pow]; congr 1; field_simp; ring
    rw [hfac]
    have hNa : (0 : ℝ) < (N : ℝ) ^ a := by positivity
    have : (1 : ℝ) < 2 * (1 + a * (-(2 * G) / N)) := by
      have hNr : (N : ℝ) = 4 * (a + 1) * G + 1 := by rw [hN]; push_cast; ring
      have hG0' : (0 : ℝ) ≤ G := by exact_mod_cast hG0
      have : (0 : ℝ) ≤ (a : ℝ) * G := by positivity
      have e1 : (a : ℝ) * (-(2 * G) / N) = -(2 * a * G / N) := by ring
      have e2 : 2 * a * (G : ℝ) / N < 1 / 2 := by
        rw [div_lt_iff₀ hNpos, hNr]; linarith
      rw [e1]; linarith
    nlinarith
  -- conclude
  have hΩ : (1 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hsumov : (Fintype.card Ω : ℝ) * B'.card ≤
      ∑ ω, ∑ v ∈ B, (if v + g ω ∈ B then (1 : ℝ) else 0) := by
    have := Finset.sum_le_sum (fun ω (_ : ω ∈ (Finset.univ : Finset Ω)) => hov ω)
    simpa using this
  have hneg : ∑ ω, ∑ v ∈ B, (if v + g ω ∈ B then -(1 / (q : ℝ)) else 0) =
      -(1 / (q : ℝ)) * ∑ ω, ∑ v ∈ B, (if v + g ω ∈ B then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs <;> ring
  rw [hneg] at Hsum
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set S := ∑ ω, ∑ v ∈ B, (if v + g ω ∈ B then (1 : ℝ) else 0)
  have hS : S ≤ (1 / 2) * Fintype.card Ω * B.card := by
    have h1 : -(δ * Fintype.card Ω) * (B.card * (1 - 1 / q)) ≤ -(1 / (q : ℝ)) * S := Hsum
    rw [hδ] at h1
    have hBc : (0 : ℝ) ≤ B.card := by positivity
    have h2 : S ≤ (1 / 2) * Fintype.card Ω * (B.card * (1 - 1 / q)) := by
      have h4 : (1 / (q : ℝ)) * S ≤ (1 / (q : ℝ)) * ((1 / 2) * Fintype.card Ω *
          (B.card * (1 - 1 / q))) := by
        have : -(1 / (2 * (q : ℝ)) * Fintype.card Ω) * (B.card * (1 - 1 / q)) =
            -((1 / (q : ℝ)) * ((1 / 2) * Fintype.card Ω * (B.card * (1 - 1 / q)))) := by ring
        linarith
      exact le_of_mul_le_mul_left h4 (by positivity)
    have h3 : (1 / 2 : ℝ) * Fintype.card Ω * (B.card * (1 - 1 / q)) ≤
        (1 / 2 : ℝ) * Fintype.card Ω * B.card := by
      have : 0 ≤ (1 / 2) * (Fintype.card Ω : ℝ) * B.card * (1 / q) := by positivity
      have e : (1 / 2) * Fintype.card Ω * (B.card * (1 - 1 / (q : ℝ))) =
        (1 / 2) * Fintype.card Ω * B.card - (1 / 2) * (Fintype.card Ω : ℝ) * B.card * (1 / q) := by
        ring
      linarith
    linarith
  rw [hBcard] at hS
  rw [hB'card] at hsumov
  nlinarith

end BukhIndependentDistances
