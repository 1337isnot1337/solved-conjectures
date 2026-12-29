import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Vandermonde
import Conjectures.DiscriminantsAndCapacity.Determinant

/-!
# The discriminant and the capacity of a compact plane set

`discriminant E n` is the largest value of `∏_{i ≠ j} |w i - w j|` for `n` points of `E`, and
`capacity E` is the transfinite diameter, that is the infimum of the `n(n-1)`-th roots of the
discriminants. This file contains the comparison of the capacity with polynomials on `E`: the
maximum of a monic polynomial of degree `a` on `E` is at least `capacity E ^ a`, and there are
monic polynomials with zeros in `E` for which this is nearly an equality.
-/

open Finset Filter Topology

namespace DiscriminantsAndCapacity

noncomputable section

/-- The product `∏_{i ≠ j} |w i - w j|` with its `n(n-1)` factors. -/
def pairProduct {n : ℕ} (w : Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j ∈ univ.erase i, ‖w i - w j‖

/-- `Δ_n(E)`, the supremum of `∏_{i ≠ j} |w i - w j|` over all `n`-tuples of points of `E`. -/
def discriminant (E : Set ℂ) (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ w : Fin n → ℂ, (∀ i, w i ∈ E) ∧ x = pairProduct w}

/-- `d_n(E) = Δ_n(E) ^ (1 / (n(n-1)))`. -/
def diameter (E : Set ℂ) (n : ℕ) : ℝ :=
  discriminant E n ^ (1 / ((n : ℝ) * (n - 1)))

/-- The capacity of `E`, defined as its transfinite diameter `inf_{n ≥ 2} d_n(E)`. For compact `E`
it is the logarithmic capacity defined by the energy, see `logCapacity_eq` in `Energy`. -/
def capacity (E : Set ℂ) : ℝ :=
  sInf {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = diameter E n}

lemma pairProduct_nonneg {n : ℕ} (w : Fin n → ℂ) : 0 ≤ pairProduct w := by
  unfold pairProduct; positivity

lemma continuous_pairProduct {n : ℕ} : Continuous (pairProduct (n := n)) := by
  unfold pairProduct; fun_prop

lemma discriminant_nonneg (E : Set ℂ) (n : ℕ) : 0 ≤ discriminant E n := by
  apply Real.sSup_nonneg
  rintro x ⟨w, -, rfl⟩
  exact pairProduct_nonneg w

/-- For compact `E` the set of values of the product is bounded. -/
lemma bddAbove_pairProduct {E : Set ℂ} (hE : IsCompact E) (n : ℕ) :
    BddAbove {x : ℝ | ∃ w : Fin n → ℂ, (∀ i, w i ∈ E) ∧ x = pairProduct w} := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin n => E) := isCompact_univ_pi fun _ => hE
  refine (hK.image continuous_pairProduct).bddAbove.mono ?_
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, fun i _ => hw i, rfl⟩

lemma pairProduct_le {E : Set ℂ} (hE : IsCompact E) {n : ℕ} (w : Fin n → ℂ) (hw : ∀ i, w i ∈ E) :
    pairProduct w ≤ discriminant E n :=
  le_csSup (bddAbove_pairProduct hE n) ⟨w, hw, rfl⟩

/-- The maximum in the definition of `Δ_n(E)` is attained. -/
theorem exists_pairProduct_eq {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (n : ℕ) :
    ∃ w : Fin n → ℂ, (∀ i, w i ∈ E) ∧ pairProduct w = discriminant E n := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin n => E) := isCompact_univ_pi fun _ => hE
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn (Set.univ_pi_nonempty_iff.2 fun _ => hne)
    continuous_pairProduct.continuousOn
  refine ⟨w, fun i => hw i trivial, le_antisymm (pairProduct_le hE w fun i => hw i trivial) ?_⟩
  refine csSup_le ⟨_, w, fun i => hw i trivial, rfl⟩ ?_
  rintro x ⟨v, hv, rfl⟩
  exact hmax (fun i _ => hv i : v ∈ Set.univ.pi fun _ : Fin n => E)

lemma discriminant_le {E : Set ℂ} {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ w : Fin n → ℂ, (∀ i, w i ∈ E) → pairProduct w ≤ M) : discriminant E n ≤ M := by
  apply Real.sSup_le _ hM
  rintro x ⟨w, hw, rfl⟩
  exact h w hw

lemma diameter_nonneg (E : Set ℂ) (n : ℕ) : 0 ≤ diameter E n :=
  Real.rpow_nonneg (discriminant_nonneg E n) _

lemma capacity_nonneg (E : Set ℂ) : 0 ≤ capacity E := by
  apply Real.sInf_nonneg
  rintro x ⟨n, -, rfl⟩
  exact diameter_nonneg E n

lemma capacity_le_diameter (E : Set ℂ) {n : ℕ} (hn : 2 ≤ n) : capacity E ≤ diameter E n :=
  csInf_le ⟨0, by rintro x ⟨n, -, rfl⟩; exact diameter_nonneg E n⟩ ⟨n, hn, rfl⟩

lemma diameter_pow (E : Set ℂ) {n : ℕ} (hn : 2 ≤ n) :
    diameter E n ^ (n * (n - 1)) = discriminant E n := by
  unfold diameter
  have h : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * (n - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← h, one_div, Real.rpow_inv_natCast_pow (discriminant_nonneg E n)]
  exact Nat.mul_ne_zero (by omega) (by omega)

lemma capacity_pow_le (E : Set ℂ) {n : ℕ} (hn : 2 ≤ n) :
    capacity E ^ (n * (n - 1)) ≤ discriminant E n := by
  rw [← diameter_pow E hn]
  exact pow_le_pow_left₀ (capacity_nonneg E) (capacity_le_diameter E hn) _

/-- There are `n ≥ 2` with `d_n(E)` as close to the capacity as we like. -/
lemma exists_diameter_lt (E : Set ℂ) {R : ℝ} (hR : capacity E < R) :
    ∃ n : ℕ, 2 ≤ n ∧ diameter E n < R := by
  have h : (({x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = diameter E n})).Nonempty := ⟨_, 2, le_rfl, rfl⟩
  obtain ⟨x, ⟨n, hn, rfl⟩, hx⟩ := exists_lt_of_csInf_lt h hR
  exact ⟨n, hn, hx⟩

/-! ### The square of the Vandermonde determinant -/

/-- `∏_{i ≠ j} |w i - w j|` is the square of the modulus of the Vandermonde determinant. -/
theorem pairProduct_eq_vandermonde {n : ℕ} (w : Fin n → ℂ) :
    pairProduct w = ‖(Matrix.vandermonde w).det‖ ^ 2 := by
  have h1 : pairProduct w =
      (∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖) * ∏ i, ∏ j ∈ Finset.Iio i, ‖w i - w j‖ := by
    unfold pairProduct
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_union]
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      exact ne_iff_lt_or_gt.trans or_comm
    · rw [Finset.disjoint_left]
      intro j hj hj'
      simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj hj'
      exact lt_asymm hj hj'
  have h2 : ∏ i, ∏ j ∈ Finset.Iio i, ‖w i - w j‖ = ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ := by
    rw [Finset.prod_comm' (t' := univ) (s' := fun j => Finset.Ioi j) (by simp)]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => norm_sub_rev _ _
  rw [h1, h2, Matrix.det_vandermonde, norm_prod, sq]
  simp_rw [norm_prod]
  congr 1 <;>
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => norm_sub_rev _ _

/-- The Vandermonde determinant can be formed with any monic polynomials of degrees
`0, …, n - 1`. -/
theorem pairProduct_eq_det {n : ℕ} (w : Fin n → ℂ) (p : Fin n → Polynomial ℂ)
    (hd : ∀ i, (p i).natDegree = i) (hm : ∀ i, (p i).Monic) :
    pairProduct w = ‖(Matrix.of fun i j => (p j).eval (w i)).det‖ ^ 2 := by
  rw [pairProduct_eq_vandermonde, Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde w p hd hm]

/-! ### Polynomials on `E` -/

private lemma sum_div_range (a s : ℕ) (ha : 0 < a) :
    2 * ∑ j ∈ range (a * s), j / a = a * (s * (s - 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, mul_add, ih]
    have : ∀ x ∈ range a, (a * s + x) / a = s := by
      intro x hx
      rw [Nat.mul_add_div ha, Nat.div_eq_of_lt (mem_range.1 hx), add_zero]
    rw [Finset.sum_congr rfl this]
    simp only [sum_const, card_range, smul_eq_mul, Nat.add_sub_cancel]
    cases s with
    | zero => simp
    | succ t => simp only [Nat.add_sub_cancel]; ring

/-- The estimate for `n = a s` points that leads to `capacity_pow_le_of_monic`. -/
private lemma capacity_step {E : Set ℂ} {p : Polynomial ℂ} (hp : p.Monic) {a : ℕ}
    (ha : 0 < a) (hdeg : p.natDegree = a) {M B : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B)
    (hpM : ∀ z ∈ E, ‖p.eval z‖ ≤ M) (hEB : ∀ z ∈ E, ‖z‖ ≤ B) (s : ℕ) :
    capacity E ^ ((a * (s + 2)) * (a * (s + 2) - 1)) ≤
      ((a * (s + 2) : ℕ) * B ^ (2 * a) * M ^ (s + 1)) ^ (a * (s + 2)) := by
  set N := a * (s + 2) with hN
  have hN2 : 2 ≤ N := by rw [hN]; nlinarith
  refine (capacity_pow_le E hN2).trans (discriminant_le (by positivity) fun w hw => ?_)
  let q : Fin N → Polynomial ℂ := fun j => p ^ ((j : ℕ) / a) * Polynomial.X ^ ((j : ℕ) % a)
  have hqm : ∀ j, (q j).Monic := fun j => (hp.pow _).mul (Polynomial.monic_X_pow _)
  have hqd : ∀ j, (q j).natDegree = j := by
    intro j
    rw [(hp.pow _).natDegree_mul (Polynomial.monic_X_pow _), hp.natDegree_pow, hdeg,
      Polynomial.natDegree_X_pow, mul_comm]
    exact Nat.div_add_mod _ _
  rw [pairProduct_eq_det w q hqd hqm, ← Matrix.det_transpose]
  have hrow : ∀ i : Fin N, ∑ j, ‖(Matrix.of fun i j => (q j).eval (w i)).transpose i j‖ ^ 2 ≤
      N * (M ^ (2 * ((i : ℕ) / a)) * B ^ (2 * a)) := by
    intro i
    calc _ ≤ ∑ _j : Fin N, M ^ (2 * ((i : ℕ) / a)) * B ^ (2 * a) := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [Matrix.transpose_apply, Matrix.of_apply, q, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow, mul_pow]
          rw [← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 2]
          have h1 := hpM _ (hw j)
          have h2 := hEB _ (hw j)
          have h3 : ‖w j‖ ^ (2 * ((i : ℕ) % a)) ≤ B ^ (2 * a) :=
            (pow_le_pow_left₀ (norm_nonneg _) h2 _).trans
              (pow_le_pow_right₀ hB (by have := Nat.mod_lt (i : ℕ) ha; omega))
          gcongr
      _ = _ := by simp
  refine (norm_det_sq_le_of_le _ _ hrow).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun j => j / a) N, hN, sum_div_range a (s + 2) ha,
    mul_pow, mul_pow, ← pow_mul M]
  rw [show (s + 1) * (a * (s + 2)) = a * ((s + 2) * (s + 2 - 1)) by
    rw [show s + 2 - 1 = s + 1 by omega]; ring]
  ring

/-- **Chebyshev's inequality for the capacity**: if a monic polynomial of degree `a` is bounded by
`M` on `E`, then `capacity E ^ a ≤ M`. -/
theorem capacity_pow_le_of_monic {E : Set ℂ} (hE : IsCompact E) {p : Polynomial ℂ} (hp : p.Monic)
    {M : ℝ} (hM : 0 ≤ M) (hpM : ∀ z ∈ E, ‖p.eval z‖ ≤ M) (hne : E.Nonempty) :
    capacity E ^ p.natDegree ≤ M := by
  set a := p.natDegree with hadef
  rcases Nat.eq_zero_or_pos a with ha | ha
  · obtain ⟨z, hz⟩ := hne
    have h1 : p = 1 := hp.natDegree_eq_zero.1 ha
    have := hpM z hz
    rw [h1] at this
    simpa [ha] using this
  obtain ⟨B₀, hB₀⟩ := hE.isBounded.exists_norm_le
  set B := max 1 B₀ with hBdef
  have hB : 1 ≤ B := le_max_left _ _
  have hEB : ∀ z ∈ E, ‖z‖ ≤ B := fun z hz => (hB₀ z hz).trans (le_max_right _ _)
  set κ := capacity E with hκ
  have hκ0 : 0 ≤ κ := capacity_nonneg E
  by_contra hcon
  push Not at hcon
  have hκpos : 0 < κ := by
    rcases hκ0.eq_or_lt with h | h
    · rw [← h, zero_pow ha.ne'] at hcon; linarith
    · exact h
  -- the estimate for `a (s + 2)` points after taking roots
  have hstep : ∀ s : ℕ, κ ^ (a * (s + 2) - 1) ≤ (a * (s + 2) : ℕ) * B ^ (2 * a) * M ^ (s + 1) := by
    intro s
    have h := capacity_step hp ha hadef.symm hM hB hpM hEB s
    rw [mul_comm (a * (s + 2)) (a * (s + 2) - 1), pow_mul] at h
    exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) h
  set q := M / κ ^ a with hq
  have hq1 : q < 1 := (div_lt_one (by positivity)).2 hcon
  have hq0 : 0 ≤ q := by positivity
  have hstep' : ∀ s : ℕ, κ ^ (a - 1) ≤ (a * B ^ (2 * a)) * (((s + 1 : ℕ) + 1) * q ^ (s + 1)) := by
    intro s
    have h := hstep s
    have he : a * (s + 2) - 1 = (a - 1) + a * (s + 1) := by
      have : a * (s + 2) = a * (s + 1) + a := by ring
      omega
    rw [he, pow_add, pow_mul] at h
    rw [hq, div_pow]
    have hpos : 0 < (κ ^ a) ^ (s + 1) := by positivity
    rw [show (a * B ^ (2 * a)) * (((s + 1 : ℕ) + 1 : ℝ) * (M ^ (s + 1) / (κ ^ a) ^ (s + 1))) =
      ((a * (s + 2) : ℕ) * B ^ (2 * a) * M ^ (s + 1)) / (κ ^ a) ^ (s + 1) by push_cast; ring]
    rwa [le_div_iff₀ hpos]
  have hlim : Tendsto (fun s : ℕ => (a * B ^ (2 * a)) * (((s : ℕ) + 1 : ℝ) * q ^ s)) atTop
      (𝓝 ((a * B ^ (2 * a)) * (0 + 0))) := by
    refine Tendsto.const_mul _ ?_
    simp_rw [add_mul, one_mul]
    exact (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  have hle := ge_of_tendsto (hlim.comp (tendsto_add_atTop_nat 1))
    (Filter.Eventually.of_forall hstep')
  have : 0 < κ ^ (a - 1) := by positivity
  simp at hle
  linarith

/-- Splitting off one point from the product. -/
lemma pairProduct_insertNth {m : ℕ} (i : Fin (m + 1)) (z : ℂ) (x : Fin m → ℂ) :
    pairProduct (i.insertNth z x : Fin (m + 1) → ℂ) = (∏ k, ‖z - x k‖) ^ 2 * pairProduct x := by
  have hE : ∀ {n : ℕ} (w : Fin n → ℂ),
      pairProduct w = ∏ a, ∏ b, if b = a then 1 else ‖w a - w b‖ := by
    intro n w
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.mul_prod_erase univ _ (mem_univ a), ite_eq_left rfl, one_mul]
    exact Finset.prod_congr rfl fun b hb => (ite_eq_right (Finset.ne_of_mem_erase hb)).symm
  rw [hE, hE, Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
  simp_rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ite_true,
    Fin.succAbove_ne, (Fin.succAbove_ne i _).symm, ite_false, one_mul,
    Fin.succAbove_right_injective.eq_iff, Finset.prod_mul_distrib]
  rw [sq, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun k _ => norm_sub_rev _ _

/-- The product of the distances from one point to the others, with the index left out. -/
lemma prod_erase_eq {m : ℕ} (i : Fin (m + 1)) (y : Fin (m + 1) → ℂ) :
    ∏ j ∈ univ.erase i, ‖y i - y j‖ = ∏ k, ‖y i - y (i.succAbove k)‖ := by
  have := Finset.mul_prod_erase univ (fun j => if j = i then 1 else ‖y i - y j‖) (mem_univ i)
  rw [Fin.prod_univ_succAbove _ i] at this
  simp only [ite_true, Fin.succAbove_ne, ite_false, one_mul] at this
  rw [← this]
  exact Finset.prod_congr rfl fun b hb => (ite_eq_right (Finset.ne_of_mem_erase hb)).symm

/-- The extremal property of Fekete points: the product of the distances to the other points has
its maximum over `E` at the remaining point. -/
theorem fekete_max {E : Set ℂ} (hE : IsCompact E) {m : ℕ} (hpos : 0 < discriminant E (m + 1))
    {y : Fin (m + 1) → ℂ} (hy : ∀ i, y i ∈ E) (hmax : pairProduct y = discriminant E (m + 1))
    (i : Fin (m + 1)) {z : ℂ} (hz : z ∈ E) :
    ∏ k, ‖z - y (i.succAbove k)‖ ≤ ∏ k, ‖y i - y (i.succAbove k)‖ := by
  have hyi : (i.insertNth (y i) (fun k => y (i.succAbove k)) : Fin (m + 1) → ℂ) = y :=
    Fin.insertNth_self_removeNth i y
  have hrest := pairProduct_insertNth i (y i) (fun k => y (i.succAbove k))
  rw [hyi, hmax] at hrest
  have hz' := pairProduct_le hE (i.insertNth z (fun k => y (i.succAbove k)) : Fin (m + 1) → ℂ)
    (Fin.forall_iff_succAbove i |>.2 ⟨by simpa using hz, fun k => by simpa using hy _⟩)
  rw [pairProduct_insertNth, hrest] at hz'
  have hQ : 0 < pairProduct (fun k => y (i.succAbove k)) := by
    refine lt_of_le_of_ne (pairProduct_nonneg _) fun h => ?_
    rw [hrest, ← h, mul_zero] at hpos
    exact lt_irrefl _ hpos
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_of_mul_le_mul_right hz' hQ)

/-- If `Δ_{m+1}(E) > 0`, then there are `m` points of `E` such that the monic polynomial with these
zeros is at most `d_{m+1}(E) ^ m` on `E`. -/
theorem exists_zeros {E : Set ℂ} (hE : IsCompact E) (m : ℕ) (hm : 1 ≤ m)
    (hpos : 0 < discriminant E (m + 1)) (hne : E.Nonempty) :
    ∃ x : Fin m → ℂ, (∀ i, x i ∈ E) ∧
      ∀ z ∈ E, ∏ i, ‖z - x i‖ ≤ diameter E (m + 1) ^ m := by
  obtain ⟨y, hy, hmax⟩ := exists_pairProduct_eq hE hne (m + 1)
  set d := diameter E (m + 1) with hd
  have hprod : ∏ i, ∏ j ∈ univ.erase i, ‖y i - y j‖ = (d ^ m) ^ (m + 1) := by
    have := diameter_pow E (n := m + 1) (by omega)
    rw [← hmax, ← hd, Nat.add_sub_cancel, mul_comm, pow_mul] at this
    exact this.symm
  have hd0 : 0 < d ^ m := by
    refine lt_of_le_of_ne (pow_nonneg (diameter_nonneg _ _) _) fun h => ?_
    rw [← hmax] at hpos
    unfold pairProduct at hpos
    rw [hprod, ← h] at hpos
    simp at hpos
  obtain ⟨i, hi⟩ : ∃ i, ∏ j ∈ univ.erase i, ‖y i - y j‖ ≤ d ^ m := by
    by_contra h
    push Not at h
    have : ∏ _i : Fin (m + 1), d ^ m < ∏ i, ∏ j ∈ univ.erase i, ‖y i - y j‖ :=
      Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => hd0) (fun i _ => h i) univ_nonempty
    rw [hprod] at this
    simp at this
  rw [prod_erase_eq] at hi
  exact ⟨fun k => y (i.succAbove k), fun k => hy _,
    fun z hz => (fekete_max hE hpos hy hmax i hz).trans hi⟩

end

end DiscriminantsAndCapacity
