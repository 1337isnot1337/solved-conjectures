import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Topology.Algebra.MvPolynomial
import Conjectures.DiscriminantsAndCapacity.Basic

/-!
# The lower bound for polynomials in several variables, and Theorem 1

The written proof of Theorem 3 uses lemniscates and subharmonic functions. The proof here is
different and shorter. For each `a` the leading coefficient functional on the polynomials of degree
at most `a` in one variable is a combination of the values at `a + 1` Fekete points of `E`, with
weights of modulus at most `capacity E ^ (-a)`. Products of these functionals bound every
coefficient of top degree of a polynomial in several variables. The loss is polynomial in the
degree and disappears when the bound is applied to high powers of the polynomial.
-/

open Finset Filter Topology

namespace DiscriminantsAndCapacity

noncomputable section

lemma nonempty_of_capacity_pos {E : Set ℂ} (h : 0 < capacity E) : E.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  have h2 := capacity_pow_le (∅ : Set ℂ) (le_refl 2)
  have : discriminant ∅ 2 ≤ 0 := discriminant_le le_rfl fun w hw => absurd (hw 0) (by simp)
  have h3 : 0 < capacity ∅ ^ (2 * (2 - 1)) := by positivity
  linarith

/-- The functional which gives the coefficient of `z ^ a` of a polynomial of degree at most `a`, as
a combination of `a + 1` values on `E` with weights of modulus at most `capacity E ^ (-a)`. -/
theorem exists_weights {E : Set ℂ} (hE : IsCompact E) (hκ : 0 < capacity E) (a : ℕ) :
    ∃ (y : Fin (a + 1) → ℂ) (v : Fin (a + 1) → ℂ), (∀ i, y i ∈ E) ∧
      (∀ i, ‖v i‖ ≤ (capacity E ^ a)⁻¹) ∧
      ∀ b ≤ a, ∑ i, v i * y i ^ b = if b = a then 1 else 0 := by
  have hne := nonempty_of_capacity_pos hκ
  have hpos : 0 < discriminant E (a + 1) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · obtain ⟨z, hz⟩ := hne
      refine lt_of_lt_of_le one_pos (le_trans (le_of_eq ?_) (pairProduct_le hE (fun _ => z)
        fun _ => hz))
      simp [pairProduct]
    · exact lt_of_lt_of_le (by positivity) (capacity_pow_le E (n := a + 1) (by omega))
  obtain ⟨y, hy, hmax⟩ := exists_pairProduct_eq hE hne (a + 1)
  have hinj : Function.Injective y := by
    intro i j hij
    by_contra h
    rw [← hmax] at hpos
    refine hpos.ne' (Finset.prod_eq_zero (mem_univ i) (Finset.prod_eq_zero (i := j) ?_ ?_))
    · simpa using Ne.symm h
    · simp [hij]
  refine ⟨y, fun i => (∏ j ∈ univ.erase i, (y i - y j))⁻¹, hy, fun i => ?_, fun b hb => ?_⟩
  · rw [norm_inv, norm_prod]
    refine inv_anti₀ (by positivity) ?_
    rw [prod_erase_eq]
    have hp := Polynomial.monic_prod_of_monic univ
      (fun k => Polynomial.X - Polynomial.C (y (i.succAbove k)))
      fun k _ => Polynomial.monic_X_sub_C _
    have h := capacity_pow_le_of_monic hE hp
      (M := ∏ k, ‖y i - y (i.succAbove k)‖) (by positivity)
      (fun z hz => by
        simpa [Polynomial.eval_prod, norm_prod] using fekete_max hE hpos hy hmax i hz) hne
    rwa [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _,
      Finset.sum_congr rfl fun k _ => Polynomial.natDegree_X_sub_C _, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  · have h := Lagrange.coeff_eq_sum (s := univ) (v := y) hinj.injOn
      (P := (Polynomial.X ^ b : Polynomial ℂ)) (by
        rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast Nat.lt_succ_of_le hb)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, Polynomial.coeff_X_pow,
      Polynomial.eval_pow, Polynomial.eval_X] at h
    simp only [eq_comm (a := b), h]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_comm]

/-- Every coefficient of top degree of a polynomial `P` of degree at most `K` in `n` variables is
at most `(K + 1) ^ n * capacity E ^ (-K)` times a bound for `P` on `E ^ n`. -/
theorem norm_coeff_le {E : Set ℂ} (hE : IsCompact E) (hκ : 0 < capacity E) {n K : ℕ}
    (P : MvPolynomial (Fin n) ℂ) (hP : P.totalDegree ≤ K) {M : ℝ}
    (hM : ∀ z : Fin n → ℂ, (∀ i, z i ∈ E) → ‖MvPolynomial.eval z P‖ ≤ M)
    (α : Fin n →₀ ℕ) (hα : α.degree = K) :
    ‖P.coeff α‖ ≤ (K + 1 : ℝ) ^ n * (capacity E ^ K)⁻¹ * M := by
  choose y v hy hv hyv using exists_weights hE hκ
  have hsum : ∑ i, α i = K := by rw [← hα, Finsupp.degree_eq_sum]
  have hle : ∀ j, α j ≤ K := fun j => hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_univ j)
  have key : ∑ I ∈ Fintype.piFinset (fun j => (univ : Finset (Fin (α j + 1)))),
      (∏ j, v (α j) (I j)) * MvPolynomial.eval (fun j => y (α j) (I j)) P = P.coeff α := by
    simp_rw [MvPolynomial.eval_eq', Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ β ∈ P.support,
        ∑ I ∈ Fintype.piFinset (fun j => (univ : Finset (Fin (α j + 1)))),
          (∏ j, v (α j) (I j)) * (P.coeff β * ∏ j, y (α j) (I j) ^ β j) =
        if β = α then P.coeff α else 0 := by
      intro β hβ
      have h1 : ∀ I : (j : Fin n) → Fin (α j + 1),
          (∏ j, v (α j) (I j)) * (P.coeff β * ∏ j, y (α j) (I j) ^ β j) =
          P.coeff β * ∏ j, (v (α j) (I j) * y (α j) (I j) ^ β j) := by
        intro I; rw [Finset.prod_mul_distrib]; ring
      simp_rw [h1]
      rw [← Finset.mul_sum, ← Finset.prod_univ_sum
        (fun j => (univ : Finset (Fin (α j + 1)))) (fun j i => v (α j) i * y (α j) i ^ β j)]
      split_ifs with h
      · subst h
        rw [Finset.prod_eq_one fun j _ => by rw [hyv _ _ le_rfl, ite_eq_left rfl], mul_one]
      · have hβK : ∑ j, β j ≤ K := by
          rw [← Finsupp.degree_eq_sum]
          exact (MvPolynomial.le_totalDegree hβ).trans hP
        obtain ⟨j, hj⟩ : ∃ j, β j < α j := by
          by_contra hcon
          push Not at hcon
          apply h
          have hall := (Finset.sum_eq_sum_iff_of_le (s := univ) (fun j _ => hcon j)).1
            (le_antisymm (Finset.sum_le_sum fun j _ => hcon j) (hβK.trans hsum.ge))
          ext j
          exact (hall j (mem_univ j)).symm
        rw [Finset.prod_eq_zero (mem_univ j), mul_zero]
        rw [hyv _ _ hj.le, ite_eq_right hj.ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (MvPolynomial.notMem_support_iff.1 h).symm
  have hM0 : 0 ≤ M := by
    obtain ⟨z, hz⟩ := nonempty_of_capacity_pos hκ
    exact (norm_nonneg _).trans (hM (fun _ => z) fun _ => hz)
  rw [← key]
  calc _ ≤ ∑ I ∈ Fintype.piFinset (fun j => (univ : Finset (Fin (α j + 1)))),
        (capacity E ^ K)⁻¹ * M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
        rw [norm_mul, norm_prod]
        refine mul_le_mul ?_ (hM _ fun j => hy _ _) (norm_nonneg _) (by positivity)
        calc _ ≤ ∏ j, (capacity E ^ α j)⁻¹ :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hv _ _
          _ = _ := by rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hsum]
    _ = (∏ j, (α j + 1 : ℝ)) * ((capacity E ^ K)⁻¹ * M) := by
        rw [Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul]
        simp
    _ ≤ (K + 1 : ℝ) ^ n * ((capacity E ^ K)⁻¹ * M) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc _ ≤ ∏ _j : Fin n, (K + 1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by
                have : (α j : ℝ) ≤ K := by exact_mod_cast hle j
                linarith
          _ = _ := by simp
    _ = _ := by ring

/-- The value of the part of degree `K` at a point of the torus, bounded with a loss that is
polynomial in `K`. -/
lemma norm_eval_homogeneousComponent_le {E : Set ℂ} (hE : IsCompact E) (hκ : 0 < capacity E)
    {n K : ℕ} (P : MvPolynomial (Fin n) ℂ) (hP : P.totalDegree ≤ K) {M : ℝ}
    (hM : ∀ z : Fin n → ℂ, (∀ i, z i ∈ E) → ‖MvPolynomial.eval z P‖ ≤ M)
    (c : Fin n → ℂ) (hc : ∀ i, ‖c i‖ = 1) :
    ‖MvPolynomial.eval c (MvPolynomial.homogeneousComponent K P)‖ ≤
      (K + 1 : ℝ) ^ (2 * n) * (capacity E ^ K)⁻¹ * M := by
  have hM0 : 0 ≤ M := by
    obtain ⟨z, hz⟩ := nonempty_of_capacity_pos hκ
    exact (norm_nonneg _).trans (hM (fun _ => z) fun _ => hz)
  rw [MvPolynomial.homogeneousComponent_apply, map_sum]
  have hcard : (#{d ∈ P.support | d.degree = K} : ℝ) ≤ (K + 1 : ℝ) ^ n := by
    have h : #{d ∈ P.support | d.degree = K} ≤
        #(Fintype.piFinset fun _ : Fin n => range (K + 1)) := by
      refine Finset.card_le_card_of_injOn (fun d => (d : Fin n → ℕ)) ?_ ?_
      · intro d hd
        have hd' := (Finset.mem_filter.1 hd).2
        rw [Finsupp.degree_eq_sum] at hd'
        refine Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
        exact hd' ▸ Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _)
          (mem_univ j)
      · exact fun a _ b _ h => DFunLike.coe_injective h
    rw [Fintype.card_piFinset] at h
    simp only [card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  calc _ ≤ ∑ d ∈ P.support with d.degree = K, (K + 1 : ℝ) ^ n * (capacity E ^ K)⁻¹ * M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        rw [MvPolynomial.eval_monomial, norm_mul, Finsupp.prod, norm_prod,
          Finset.prod_eq_one fun j _ => by rw [norm_pow, hc, one_pow], mul_one]
        exact norm_coeff_le hE hκ P hP hM d (Finset.mem_filter.1 hd).2
    _ = #{d ∈ P.support | d.degree = K} * ((K + 1 : ℝ) ^ n * (capacity E ^ K)⁻¹ * M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K + 1 : ℝ) ^ n * ((K + 1 : ℝ) ^ n * (capacity E ^ K)⁻¹ * M) := by gcongr
    _ = _ := by rw [two_mul, pow_add]; ring

/-- The value at `c` of the part of degree `K` is a coefficient of the restriction to the line
through `0` and `c`. -/
lemma eval_homogeneousComponent {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (c : Fin n → ℂ) (K : ℕ) :
    MvPolynomial.eval c (MvPolynomial.homogeneousComponent K P) =
      (MvPolynomial.aeval (fun i => Polynomial.C (c i) * Polynomial.X) P).coeff K := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    simp_rw [mul_pow, ← Polynomial.C_pow]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [show (algebraMap ℂ (Polynomial ℂ)) a = Polynomial.C a from rfl, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial a rfl)]
    have : d.degree = ∑ i ∈ d.support, d i := rfl
    rw [← this]
    split_ifs
    · rw [MvPolynomial.eval_monomial, Finsupp.prod]
    · simp
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]

/-- If `P` has degree at most `k`, then the part of degree `k N` of `P ^ N` is the `N`-th power of
the part of degree `k`, here for the values at a point. -/
lemma eval_homogeneousComponent_pow {n k : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (hP : P.totalDegree ≤ k) (c : Fin n → ℂ) (N : ℕ) :
    MvPolynomial.eval c (MvPolynomial.homogeneousComponent (N * k) (P ^ N)) =
      MvPolynomial.eval c (MvPolynomial.homogeneousComponent k P) ^ N := by
  rw [eval_homogeneousComponent, eval_homogeneousComponent, map_pow]
  refine Polynomial.coeff_pow_of_natDegree_le ?_
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [← eval_homogeneousComponent,
    MvPolynomial.homogeneousComponent_eq_zero _ _ (lt_of_le_of_lt hP hj), map_zero]

private lemma le_of_pow_le {A M : ℝ} (hM : 0 ≤ M) (k p : ℕ)
    (h : ∀ N : ℕ, A ^ N ≤ (N * k + 1 : ℝ) ^ p * M ^ N) : A ≤ M := by
  by_contra hcon
  push Not at hcon
  have hApos : 0 < A := lt_of_le_of_lt hM hcon
  set q := M / A with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hApos).2 hcon
  have hlim : Tendsto (fun N : ℕ => (k + 1 : ℝ) ^ p * ((N : ℝ) ^ p * q ^ N)) atTop
      (𝓝 ((k + 1 : ℝ) ^ p * 0)) :=
    (tendsto_pow_const_mul_const_pow_of_lt_one p hq0 hq1).const_mul _
  rw [mul_zero] at hlim
  have : (1 : ℝ) ≤ 0 := by
    refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : (N * k + 1 : ℝ) ^ p ≤ ((k + 1) * N) ^ p := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith
    have h2 := (h N).trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    rw [hq, div_pow, ← mul_assoc, ← mul_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    exact h2
  linarith

/-- **Theorem 3.** Let `Q` be a complex polynomial in `n` variables of degree at most `k`, and let
`E` be compact with positive capacity. Then `|Q|` has a maximum on `E ^ n`, and this maximum is at
least `capacity E ^ k` times the modulus of the homogeneous part of degree `k` at every point of
the torus. -/
theorem theorem_three {E : Set ℂ} (hE : IsCompact E) (hκ : 0 < capacity E) {n k : ℕ}
    (Q : MvPolynomial (Fin n) ℂ) (hQ : Q.totalDegree ≤ k) :
    ∃ z : Fin n → ℂ, (∀ i, z i ∈ E) ∧
      (∀ w : Fin n → ℂ, (∀ i, w i ∈ E) → ‖MvPolynomial.eval w Q‖ ≤ ‖MvPolynomial.eval z Q‖) ∧
      ∀ c : Fin n → ℂ, (∀ i, ‖c i‖ = 1) →
        capacity E ^ k * ‖MvPolynomial.eval c (MvPolynomial.homogeneousComponent k Q)‖ ≤
          ‖MvPolynomial.eval z Q‖ := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin n => E) := isCompact_univ_pi fun _ => hE
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn
    (Set.univ_pi_nonempty_iff.2 fun _ => nonempty_of_capacity_pos hκ)
    (f := fun z => ‖MvPolynomial.eval z Q‖) (MvPolynomial.continuous_eval Q).norm.continuousOn
  have hmax' : ∀ w : Fin n → ℂ, (∀ i, w i ∈ E) →
      ‖MvPolynomial.eval w Q‖ ≤ ‖MvPolynomial.eval z Q‖ :=
    fun w hw => hmax (fun i _ => hw i : w ∈ Set.univ.pi fun _ : Fin n => E)
  refine ⟨z, fun i => hz i trivial, hmax', fun c hc => ?_⟩
  refine le_of_pow_le (norm_nonneg _) k (2 * n) fun N => ?_
  have h := norm_eval_homogeneousComponent_le hE hκ (Q ^ N)
    ((MvPolynomial.totalDegree_pow Q N).trans (Nat.mul_le_mul_left N hQ))
    (M := ‖MvPolynomial.eval z Q‖ ^ N)
    (fun w hw => by rw [map_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hmax' w hw) _)
    c hc
  rw [eval_homogeneousComponent_pow Q hQ, norm_pow] at h
  have hpos : 0 < capacity E ^ (N * k) := by positivity
  rw [mul_pow, ← pow_mul, mul_comm k N]
  calc _ ≤ capacity E ^ (N * k) * (((N * k : ℕ) + 1 : ℝ) ^ (2 * n) * (capacity E ^ (N * k))⁻¹ *
        ‖MvPolynomial.eval z Q‖ ^ N) := by gcongr
    _ = _ := by push_cast; field_simp

/-- For the `n`-th roots of unity the product of the distances is `n ^ n`. -/
theorem pairProduct_roots {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : Fin n → ℂ, (∀ i, ‖c i‖ = 1) ∧ (∀ i, c i ^ n = 1) ∧ pairProduct c = (n : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set μ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m + 1 : ℕ)) with hμdef
  have hμ : IsPrimitiveRoot μ (m + 1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hμ1 : ‖μ‖ = 1 := hμ.norm'_eq_one (by omega)
  refine ⟨fun i => μ ^ (i : ℕ), fun i => by rw [norm_pow, hμ1, one_pow],
    fun i => by rw [← pow_mul, mul_comm, pow_mul, hμ.pow_eq_one, one_pow], ?_⟩
  have hadd : ∀ i k : Fin (m + 1), μ ^ ((i + k : Fin (m + 1)) : ℕ) = μ ^ (i : ℕ) * μ ^ (k : ℕ) := by
    intro i k
    rw [Fin.val_add, ← pow_add]
    conv_rhs => rw [← pow_mod_orderOf, ← hμ.eq_orderOf]
  have hrow : ∀ i : Fin (m + 1), ∏ j ∈ univ.erase i, ‖μ ^ (i : ℕ) - μ ^ (j : ℕ)‖ = (m + 1 : ℕ) := by
    intro i
    have h1 : ∏ j ∈ univ.erase i, ‖μ ^ (i : ℕ) - μ ^ (j : ℕ)‖ =
        ∏ k ∈ univ.erase (0 : Fin (m + 1)), ‖1 - μ ^ (k : ℕ)‖ := by
      symm
      refine Finset.prod_bij (fun k _ => i + k) ?_ ?_ ?_ ?_
      · intro k hk
        simpa using hk
      · intro a _ b _ h
        exact add_left_cancel h
      · intro j hj
        exact ⟨-i + j, by simpa [neg_add_eq_zero, eq_comm] using hj, by simp⟩
      · intro k _
        rw [hadd, show μ ^ (i : ℕ) - μ ^ (i : ℕ) * μ ^ (k : ℕ) = μ ^ (i : ℕ) * (1 - μ ^ (k : ℕ))
          by ring, norm_mul, norm_pow, hμ1, one_pow, one_mul]
    have h2 := prod_erase_eq (0 : Fin (m + 1)) (fun k => μ ^ (k : ℕ))
    simp only [Fin.val_zero, pow_zero, Fin.zero_succAbove, Fin.val_succ] at h2
    rw [h1, h2, ← norm_prod, Fin.prod_univ_eq_prod_range (fun k => 1 - μ ^ (k + 1)) m,
      hμ.prod_one_sub_pow_eq_order]
    exact_mod_cast Complex.norm_natCast (m + 1)
  unfold pairProduct
  rw [Finset.prod_congr rfl fun i _ => hrow i]
  simp

/-- **Theorem 1.** For every compact set `E` in the plane and every `n ≥ 2` we have
`Δ_n(E) ≥ n ^ n * capacity E ^ (n (n - 1))`. -/
theorem theorem_one {E : Set ℂ} (hE : IsCompact E) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ n * capacity E ^ (n * (n - 1)) ≤ discriminant E n := by
  rcases (capacity_nonneg E).eq_or_lt with h0 | hκ
  · rw [← h0, zero_pow (Nat.mul_ne_zero (by omega) (by omega)), mul_zero]
    exact discriminant_nonneg E n
  let Q : MvPolynomial (Fin n) ℂ := ∏ i, ∏ j ∈ univ.erase i, (MvPolynomial.X i - MvPolynomial.X j)
  have hQhom : Q.IsHomogeneous (n * (n - 1)) := by
    have h := MvPolynomial.IsHomogeneous.prod univ
      (fun i : Fin n => ∏ j ∈ univ.erase i, (MvPolynomial.X i - MvPolynomial.X j :
        MvPolynomial (Fin n) ℂ)) (fun i => ∑ _j ∈ univ.erase i, 1) (fun i _ =>
        MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ =>
          (MvPolynomial.isHomogeneous_X ℂ i).sub (MvPolynomial.isHomogeneous_X ℂ j))
    simpa using h
  have hQeval : ∀ w : Fin n → ℂ, ‖MvPolynomial.eval w Q‖ = pairProduct w := by
    intro w
    simp [Q, pairProduct, norm_prod]
  obtain ⟨z, hz, -, h⟩ := theorem_three hE hκ Q hQhom.totalDegree_le
  obtain ⟨c, hc, -, hcprod⟩ := pairProduct_roots (n := n) (by omega)
  have h1 := h c hc
  rw [MvPolynomial.homogeneousComponent_of_mem hQhom, ite_eq_left rfl, hQeval, hQeval, hcprod,
    mul_comm] at h1
  exact h1.trans (pairProduct_le hE z hz)

end

end DiscriminantsAndCapacity
