import Conjectures.TaylorSeriesCentre.Kernel
import Conjectures.TaylorSeriesCentre.LogSums

/-!
# Moments of exponential sums

The logarithmic means of the second and fourth powers of an exponential sum with slowly varying
amplitudes give a lower bound for the logarithmic mean of the absolute values. This is a part of
the proof of Lemma 4.
-/

namespace TaylorSeriesCentre

open MeasureTheory ComplexConjugate Filter Topology
open scoped Real

noncomputable section

/-! ### Moments -/

/-- The logarithmic mean of the squares of an exponential sum. -/
lemma sum_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ] {v : κ → ℝ → ℂ} (hv : ∀ k, Tame (v k))
    {η : κ → ℂ} (hη : ∀ k, ‖η k‖ = 1) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∀ N : ℕ,
      ‖∑ n ∈ Finset.range N, ω / (n + 1) *
        ((‖∑ k, v k (frz ω s (n + 1)) * η k ^ (n + 1)‖ ^ 2 : ℝ) -
          ∑ p : κ × κ with η p.1 = η p.2, v p.1 (frz ω s (n + 1)) *
            conj (v p.2 (frz ω s (n + 1))))‖ ≤ C * ω := by
  classical
  obtain ⟨C, hC, h⟩ := sum_chars_le (κ := κ × κ) (g := fun p t => v p.1 t * conj (v p.2 t))
    (fun p => (hv p.1).mul (hv p.2).conj) (χ := fun p => η p.1 * conj (η p.2))
    (fun p => by rw [norm_mul, Complex.norm_conj, hη, hη, one_mul]) s
  refine ⟨C, hC, fun ω hω hω1 N => ?_⟩
  refine le_trans (le_of_eq ?_) (h ω hω hω1 N)
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 2
  · rw [Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      map_sum, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul, map_pow]; ring
  · refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
    have h1 := conj_mul_self (hη p.2)
    constructor
    · intro h2; rw [h2, h1]
    · intro h2
      calc η p.1 = η p.1 * conj (η p.2) * η p.2 := by linear_combination -(η p.1) * h1
        _ = η p.2 := by rw [h2, one_mul]

/-- The logarithmic mean of the absolute values. -/
lemma sum_abs_ge {ι : Type*} [Fintype ι] {η : ι → ℂ} (hη : ∀ i, ‖η i‖ = 1)
    (hres : ∀ i₁ i₂ i₃ i₄, η i₁ * η i₂ = η i₃ * η i₄ → (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃))
    {v : ι → ℝ → ℂ} (hv : ∀ i, Tame (v i)) {V : ℝ} (hV : 0.64 ≤ V)
    (h1 : ∀ t, 0.9801 * V ≤ ∑ i, ‖v i t‖ ^ 2) (h2 : ∀ t, ∑ i, ‖v i t‖ ^ 2 ≤ 1.0201 * V) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∀ N : ℕ, 1 ≤ ω * (harmonic N : ℝ) →
      0.5595 - C * ω ≤ ∑ n ∈ Finset.range N,
        ω / (n + 1) * ‖∑ i, v i (frz ω s (n + 1)) * η i ^ (n + 1)‖ := by
  classical
  have hinj : ∀ i k, η i = η k → i = k := fun i k h => by
    rcases hres i i k k (by rw [h]) with h | h <;> exact h.1
  obtain ⟨C2, hC2, m2⟩ := sum_sq_le hv hη s
  obtain ⟨C4, hC4, m4⟩ := sum_sq_le (κ := ι × ι) (v := fun p t => v p.1 t * v p.2 t)
    (fun p => (hv p.1).mul (hv p.2)) (η := fun p => η p.1 * η p.2)
    (fun p => by rw [norm_mul, hη, hη, one_mul]) s
  set τ := √(2 * V) with hτ
  have hτ2 : τ ^ 2 = 2 * V := Real.sq_sqrt (by linarith)
  have hτ1 : 1.1313 ≤ τ := Real.le_sqrt_of_sq_le (by linarith)
  have hτ0 : 0 < τ := by linarith
  set α := 3 / (2 * τ) with hα
  set β := 1 / (2 * τ ^ 3) with hβ
  have hα0 : 0 < α := by positivity
  have hβ0 : 0 < β := by positivity
  refine ⟨α * C2 + β * C4, by positivity, fun ω hω hω1 N hN => ?_⟩
  set t : ℕ → ℝ := fun n => frz ω s (n + 1) with ht
  set q : ℕ → ℝ := fun n => ‖∑ i, v i (t n) * η i ^ (n + 1)‖ with hq
  set U : ℕ → ℝ := fun n => ∑ i, ‖v i (t n)‖ ^ 2 with hU
  have hw : ∀ n : ℕ, 0 ≤ ω / ((n : ℝ) + 1) := fun n => by positivity
  -- the second moment
  have e2 : ∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * U n - C2 * ω ≤
      ∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * q n ^ 2 := by
    have h := m2 ω hω hω1 N
    have e : ∑ n ∈ Finset.range N, (ω : ℂ) / (n + 1) *
        ((‖∑ k, v k (frz ω s (n + 1)) * η k ^ (n + 1)‖ ^ 2 : ℝ) -
          ∑ p : ι × ι with η p.1 = η p.2, v p.1 (frz ω s (n + 1)) *
            conj (v p.2 (frz ω s (n + 1)))) =
        ((∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * (q n ^ 2 - U n) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have : ∑ p : ι × ι with η p.1 = η p.2, v p.1 (frz ω s (n + 1)) *
            conj (v p.2 (frz ω s (n + 1))) = (U n : ℂ) := by
        rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product, hU,
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [ite_eq_left rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro k _ hk; rw [ite_eq_right]; exact fun h => hk (hinj _ _ h).symm
        · simp
      rw [this]; push_cast; rfl
    rw [e, Complex.norm_real] at h
    have := (abs_le.1 h).1
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    linarith
  -- the fourth moment
  have e4 : ∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * q n ^ 4 ≤
      ∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * (2 * U n ^ 2) + C4 * ω := by
    have h := m4 ω hω hω1 N
    set R : ℕ → ℂ := fun n => ∑ p : (ι × ι) × (ι × ι) with η p.1.1 * η p.1.2 = η p.2.1 * η p.2.2,
      v p.1.1 (t n) * v p.1.2 (t n) * conj (v p.2.1 (t n) * v p.2.2 (t n)) with hR
    have hRn : ∀ n, ‖R n‖ ≤ 2 * U n ^ 2 := by
      intro n
      set f : ι → ℝ := fun i => ‖v i (t n)‖
      have g1 : ‖R n‖ ≤ ∑ p : (ι × ι) × (ι × ι), ((if p.2 = p.1 then (f p.1.1 * f p.1.2) ^ 2 else 0) +
          if p.2 = p.1.swap then (f p.1.1 * f p.1.2) ^ 2 else 0) := by
        rw [hR]; simp only
        rw [Finset.sum_filter]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        obtain ⟨⟨i, k⟩, ⟨l, m⟩⟩ := p
        simp only [Prod.swap_prod_mk, Prod.mk.injEq]
        split_ifs with a1 a2 a3 a4 a5 a6
        all_goals try simp only [norm_zero]
        all_goals try positivity
        · rw [a2.1, a2.2]
          simp only [norm_mul, Complex.norm_conj, f]
          nlinarith [sq_nonneg (‖v i (t n)‖ * ‖v k (t n)‖)]
        · rw [a2.1, a2.2]
          simp only [norm_mul, Complex.norm_conj, f]
          exact le_of_eq (by ring)
        · rw [a4.1, a4.2]
          simp only [norm_mul, Complex.norm_conj, f]
          exact le_of_eq (by ring)
        · rcases hres _ _ _ _ a1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd ⟨rfl, rfl⟩ a2
          · exact absurd ⟨rfl, rfl⟩ a4
      refine g1.trans (le_of_eq ?_)
      rw [← Finset.univ_product_univ, Finset.sum_product]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← two_mul, ← Finset.univ_product_univ, Finset.sum_product, hU]
      simp only
      rw [sq (∑ i, _), Finset.sum_mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have e : ∀ n : ℕ, (‖∑ k : ι × ι, v k.1 (frz ω s (n + 1)) * v k.2 (frz ω s (n + 1)) *
        (η k.1 * η k.2) ^ (n + 1)‖ ^ 2 : ℝ) = q n ^ 4 := by
      intro n
      have : ∑ k : ι × ι, v k.1 (frz ω s (n + 1)) * v k.2 (frz ω s (n + 1)) *
        (η k.1 * η k.2) ^ (n + 1) = (∑ i, v i (t n) * η i ^ (n + 1)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
          simp only [ht]; ring
      rw [this, norm_pow, ← pow_mul]
    simp only [e] at h
    have h' : ‖∑ n ∈ Finset.range N, (ω : ℂ) / (n + 1) * ((q n ^ 4 : ℝ) - R n)‖ ≤ C4 * ω := h
    have h3 := (Complex.re_le_norm _).trans h'
    rw [Complex.re_sum] at h3
    have h4 : ∀ n : ℕ, ((ω : ℂ) / (n + 1) * ((q n ^ 4 : ℝ) - R n)).re =
        ω / ((n : ℝ) + 1) * (q n ^ 4 - (R n).re) := by
      intro n
      have : (ω : ℂ) / (n + 1) = ((ω / ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
    simp_rw [h4] at h3
    simp only [mul_sub, Finset.sum_sub_distrib] at h3
    have h5 : ∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * (R n).re ≤
        ∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * (2 * U n ^ 2) :=
      Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        ((Complex.re_le_norm _).trans (hRn n)) (hw n)
    linarith
  -- the pointwise inequality
  have hpt : ∀ x : ℝ, 0 ≤ x → α * x ^ 2 - β * x ^ 4 ≤ x := by
    intro x hx
    have h3 : 0 ≤ x * (x - τ) ^ 2 * (x + 2 * τ) := by positivity
    have h4 : x - (α * x ^ 2 - β * x ^ 4) = x * (x - τ) ^ 2 * (x + 2 * τ) / (2 * τ ^ 3) := by
      rw [hα, hβ]; field_simp; ring
    have : 0 ≤ x * (x - τ) ^ 2 * (x + 2 * τ) / (2 * τ ^ 3) := by positivity
    linarith
  have hmain : ∀ n, 0.5595 ≤ α * U n - β * (2 * U n ^ 2) := by
    intro n
    set u := U n / V with hu
    have hV0 : 0 < V := by linarith
    have u1 : 0.9801 ≤ u := by rw [hu, le_div_iff₀ hV0]; exact h1 _
    have u2 : u ≤ 1.0201 := by rw [hu, div_le_iff₀ hV0]; exact h2 _
    have hUu : U n = u * τ ^ 2 / 2 := by rw [hτ2, hu]; field_simp
    have e : α * U n - β * (2 * U n ^ 2) = τ * (u * (3 - u) / 4) := by
      rw [hUu, hα, hβ]; field_simp; ring
    rw [e]
    have : 0.4949 ≤ u * (3 - u) / 4 := by nlinarith
    calc (0.5595 : ℝ) ≤ 1.1313 * 0.4949 := by norm_num
      _ ≤ _ := by gcongr
  calc 0.5595 - (α * C2 + β * C4) * ω
      ≤ ω * (harmonic N : ℝ) * 0.5595 - (α * C2 + β * C4) * ω := by linarith
    _ = ∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * 0.5595 - (α * C2 + β * C4) * ω := by
        rw [← Finset.sum_mul, ← sum_inv_eq, Finset.mul_sum]
        simp only [mul_one_div]
    _ ≤ ∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * (α * U n - β * (2 * U n ^ 2)) -
          (α * C2 + β * C4) * ω := by
        refine sub_le_sub_right (Finset.sum_le_sum fun n _ => ?_) _
        exact mul_le_mul_of_nonneg_left (hmain n) (hw n)
    _ = α * (∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * U n - C2 * ω) -
          β * (∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * (2 * U n ^ 2) + C4 * ω) := by
        rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
        have : ∀ x y z w : ℝ, x - y - (z + w) = (x - z) - (y + w) := fun x y z w => by ring
        rw [this, ← Finset.sum_sub_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun n _ => by ring
        · ring
    _ ≤ α * ∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * q n ^ 2 -
          β * ∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * q n ^ 4 := by gcongr
    _ = ∑ n ∈ Finset.range N, ω / ((n : ℝ) + 1) * (α * q n ^ 2 - β * q n ^ 4) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (hpt _ (norm_nonneg _)) (hw n)

end

end TaylorSeriesCentre
