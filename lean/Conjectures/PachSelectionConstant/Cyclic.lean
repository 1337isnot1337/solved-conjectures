import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-!
# Cyclic products of matrix entries and principal minors

`cyclic_product_le` is Lemma 3 of the written proof and `cyclic_product_le_of_minors` is
Corollary 4.  The induction for Lemma 3 eliminates the first row and column.  In place of mean
values of logarithms it uses the maximum modulus principle: on the circle `‖θ‖ = t` the factor
`g + θ b` has the same absolute value as `t conj b + conj g θ / t`.
-/

namespace PachSelectionConstant

open Matrix Finset

/-- `det (1 - V diag θ) ≠ 0` for all `θ` in the open unit polydisc, stated for kernels. -/
def NoKernel {ι : Type*} [Fintype ι] (V : Matrix ι ι ℂ) : Prop :=
  ∀ θ : ι → ℂ, (∀ i, ‖θ i‖ < 1) → ∀ x : ι → ℂ, (∀ i, x i = ∑ j, V i j * θ j * x j) → x = 0

theorem NoKernel.diag {n : ℕ} {V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : NoKernel V) :
    ‖V 0 0‖ ≤ 1 := by
  by_contra hc
  push Not at hc
  have h0 : V 0 0 ≠ 0 := by intro h; simp [h] at hc; linarith
  have := h (Pi.single 0 (V 0 0)⁻¹) (fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using inv_lt_one_of_one_lt₀ hc
    · simp) (fun i => V i 0 * (V 0 0)⁻¹) (fun i => by
      rw [Fin.sum_univ_succ]
      simp [h0])
  simpa [h0] using congrFun this 0

/-- The Schur complement of the first diagonal entry of `1 - V diag (θ, …)`. -/
noncomputable def schur {n : ℕ} (V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) (t : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun j k => V j.succ k.succ + t * V j.succ 0 * V 0 k.succ / (1 - t * V 0 0)

theorem one_sub_ne {a t : ℂ} (ha : ‖a‖ ≤ 1) (ht : ‖t‖ < 1) : 1 - t * a ≠ 0 := by
  intro h
  have h1 : ‖t * a‖ = 1 := by rw [← sub_eq_zero.1 h]; simp
  rw [norm_mul] at h1
  nlinarith [norm_nonneg t, norm_nonneg a]

theorem NoKernel.schur {n : ℕ} {V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ} (h : NoKernel V)
    {t : ℂ} (ht : ‖t‖ < 1) : NoKernel (schur V t) := by
  intro θ hθ y hy
  have hd := one_sub_ne h.diag ht
  set c := (∑ k, V 0 k.succ * θ k * y k) / (1 - t * V 0 0) with hc
  have hc' : c * (1 - t * V 0 0) = ∑ k, V 0 k.succ * θ k * y k := by
    rw [hc, div_mul_cancel₀ _ hd]
  have := h (Fin.cons t θ) (fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp [ht, hθ])
    (Fin.cons c y) (fun i => by
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, Fin.cons_succ]
        linear_combination hc'
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hy j]
        simp only [PachSelectionConstant.schur, add_mul, Finset.sum_add_distrib]
        rw [add_comm, hc, Finset.sum_div, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring)
  funext j
  simpa using congrFun this j.succ

theorem prod_step {n : ℕ} {V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ} (ha : ‖V 0 0‖ ≤ 1)
    {B : ℝ} (hB : ∀ t : ℂ, ‖t‖ < 1 →
      ‖(∏ i : Fin n, schur V t i.succ i.castSucc) * schur V t 0 (Fin.last n)‖ ≤ B) :
    ‖(∏ i : Fin (n + 1), V i.succ i.castSucc) * V 0 (Fin.last (n + 1))‖ ≤ 2 * B := by
  set a := V 0 0 with ha'
  set g := V (Fin.succ 0) (Fin.last (n + 1)) with hg
  set e := V (Fin.succ 0) 0 * V 0 (Fin.last (n + 1)) with he
  set P := ∏ i : Fin n, V i.succ.succ i.succ.castSucc with hP
  set b := e - g * a with hb
  have hP0 : ∏ i : Fin n, schur V 0 i.succ i.castSucc = P := by
    simp [schur, hP]
  have hlast : ∀ t : ℂ, ‖t‖ < 1 → schur V t 0 (Fin.last n) = (g + t * b) / (1 - t * a) := by
    intro t ht
    have hd := one_sub_ne ha ht
    simp only [schur, Fin.succ_last]
    rw [eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd, hb, he, hg]
    ring
  have h1 : ‖P‖ * ‖g‖ ≤ B := by
    have := hB 0 (by simp)
    rwa [hP0, hlast 0 (by simp), zero_mul, zero_mul, add_zero, sub_zero, div_one, norm_mul]
      at this
  have h2 : ∀ t : ℝ, 0 < t → t < 1 → t * (‖P‖ * ‖b‖) ≤ B := by
    intro t ht0 ht1
    let H : ℂ → ℂ := fun z => (∏ i : Fin n, schur V z i.succ i.castSucc) *
      ((t * (starRingEnd ℂ) b + (starRingEnd ℂ) g * z / t) / (1 - z * a))
    have hball : ∀ z ∈ Metric.closedBall (0 : ℂ) t, 1 - z * a ≠ 0 := fun z hz =>
      one_sub_ne ha (lt_of_le_of_lt (by simpa using hz) ht1)
    have hdiff : DifferentiableOn ℂ H (Metric.closedBall 0 t) := by
      refine DifferentiableOn.mul ?_ ?_
      · refine DifferentiableOn.fun_finsetProd fun i _ => ?_
        unfold schur
        refine DifferentiableOn.add (by fun_prop) (DifferentiableOn.div (by fun_prop)
          (by fun_prop) hball)
      · exact DifferentiableOn.div (by fun_prop) (by fun_prop) hball
    have key := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) t)
      (f := H) (C := B) Metric.isBounded_ball
      (hdiff.diffContOnCl_ball subset_rfl) (fun z hz => by
        rw [frontier_ball _ ht0.ne'] at hz
        have hz' : ‖z‖ = t := by simpa using hz
        have hz1 : ‖z‖ < 1 := hz' ▸ ht1
        have := hB z hz1
        rw [hlast z hz1] at this
        refine le_trans (le_of_eq ?_) this
        simp only [H]
        rw [norm_mul, norm_mul, norm_div, norm_div]
        congr 2
        have hzz : z * (starRingEnd ℂ) z = (t : ℂ) ^ 2 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz']; push_cast; rfl
        have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
        have : (t : ℂ) * (t * (starRingEnd ℂ) b + (starRingEnd ℂ) g * z / t) =
            z * (starRingEnd ℂ) (g + z * b) := by
          rw [map_add, map_mul]
          field_simp
          linear_combination -(starRingEnd ℂ) b * hzz
        have h3 := congrArg norm this
        rw [norm_mul, norm_mul, hz', RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht0] at h3
        exact mul_left_cancel₀ ht0.ne' h3)
      (z := 0) (subset_closure (Metric.mem_ball_self ht0))
    simp only [H, hP0] at key
    simp only [mul_zero, zero_div, add_zero, zero_mul, sub_zero, div_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, RCLike.norm_conj] at key
    linarith
  have h3 : ‖P‖ * ‖b‖ ≤ B := by
    by_contra hc
    push Not at hc
    have hB0 : 0 ≤ B := le_trans (by positivity) h1
    have hpos : 0 < ‖P‖ * ‖b‖ := lt_of_le_of_lt hB0 hc
    have := h2 ((B / (‖P‖ * ‖b‖) + 1) / 2) (by positivity) (by
      have := (div_lt_one hpos).2 hc
      linarith)
    have h4 : (B / (‖P‖ * ‖b‖) + 1) / 2 * (‖P‖ * ‖b‖) = (B + ‖P‖ * ‖b‖) / 2 := by
      field_simp [hpos.ne']
      rw [mul_add, mul_one, mul_div_cancel₀ _ hpos.ne']
    linarith
  have h5 : (∏ i : Fin (n + 1), V i.succ i.castSucc) * V 0 (Fin.last (n + 1)) =
      P * b + P * g * a := by
    rw [Fin.prod_univ_succ, hb, he, hP]
    simp only [Fin.castSucc_zero]
    ring
  rw [h5]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  nlinarith [mul_nonneg (norm_nonneg P) (norm_nonneg g), norm_nonneg a]

theorem NoKernel.cyclic : ∀ {n : ℕ} {V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}, NoKernel V →
    ‖(∏ i : Fin n, V i.succ i.castSucc) * V 0 (Fin.last n)‖ ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => intro V h; simpa using h.diag
  | succ n ih =>
    intro V h
    rw [pow_succ']
    exact prod_step h.diag fun t ht => ih (h.schur ht)

/-- **Lemma 3.**  If `det (1 - V diag θ) ≠ 0` whenever all `‖θ i‖ < r`, then the cyclic product
`V 1 0 * V 2 1 * ⋯ * V n (n - 1) * V 0 n` of a matrix of order `L = n + 1` has absolute value at
most `2 ^ (L - 1) / r ^ L`. -/
theorem cyclic_product_le {n : ℕ} (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ θ : Fin (n + 1) → ℂ, (∀ i, ‖θ i‖ < r) → (1 - V * diagonal θ).det ≠ 0) :
    ‖(∏ i : Fin n, V i.succ i.castSucc) * V 0 (Fin.last n)‖ ≤ 2 ^ n / r ^ (n + 1) := by
  have hN : NoKernel ((r : ℂ) • V) := by
    intro θ hθ x hx
    by_contra hx0
    refine h (fun i => r * θ i) (fun i => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith [hθ i]) (exists_mulVec_eq_zero_iff.1 ⟨x, hx0, ?_⟩)
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    funext i
    rw [hx i]
    simp only [mulVec, dotProduct, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have := hN.cyclic
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at this
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) this
  have e : (r : ℂ) ^ n * (∏ i : Fin n, V i.succ i.castSucc) * (r * V 0 (Fin.last n)) =
      (r : ℂ) ^ (n + 1) * ((∏ i : Fin n, V i.succ i.castSucc) * V 0 (Fin.last n)) := by ring
  have e2 : ‖(r : ℂ) ^ (n + 1)‖ = r ^ (n + 1) := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  refine Eq.trans ?_ (congrArg norm e).symm
  exact (mul_comm _ _).trans ((congrArg (· * _) e2.symm).trans (norm_mul _ _).symm)

/-- The determinant of `1 - V diag θ` is an alternating sum of principal minors. -/
theorem det_one_sub_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ)
    (θ : ι → ℂ) : (1 - V * diagonal θ).det =
      ∑ s : Finset ι, (∏ i ∈ s, -θ i) *
        (V.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  rw [← det_transpose]
  have h1 : (1 - V * diagonal θ)ᵀ = (fun i => (-θ i) • Vᵀ i) + (fun i => (1 : Matrix ι ι ℂ) i) := by
    ext i j
    simp [mul_diagonal, one_apply, eq_comm]
    ring
  rw [h1]
  change (detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ) _ = _
  rw [AlternatingMap.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h2 := MultilinearMap.map_piecewise_smul
    (detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ).toMultilinearMap (fun i => -θ i)
    (s.piecewise Vᵀ.row (1 : Matrix ι ι ℂ).row) s
  have h3 : s.piecewise (fun i => (-θ i) • (s.piecewise Vᵀ.row (1 : Matrix ι ι ℂ).row) i)
      (s.piecewise Vᵀ.row (1 : Matrix ι ι ℂ).row) =
      s.piecewise (fun i => (-θ i) • Vᵀ i) (fun i => (1 : Matrix ι ι ℂ) i) := by
    funext i
    by_cases h : i ∈ s
    · simp only [Finset.piecewise_eq_of_mem _ _ _ h]; rfl
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ h]; rfl
  rw [h3] at h2
  refine h2.trans ?_
  rw [smul_eq_mul]
  congr 1
  refine (det_piecewise_one_eq_submatrix_det Vᵀ s).trans ?_
  rw [← det_transpose]
  rfl

/-- **Corollary 4.**  If all principal minors of a matrix of order `L = n + 1` have absolute value
at most `6 / 5`, then the cyclic product has absolute value at most `(4 * L) ^ L`. -/
theorem cyclic_product_le_of_minors {n : ℕ} (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (h : ∀ s : Finset (Fin (n + 1)),
      ‖(V.submatrix (Subtype.val : s → Fin (n + 1)) (Subtype.val : s → Fin (n + 1))).det‖ ≤
        6 / 5) :
    ‖(∏ i : Fin n, V i.succ i.castSucc) * V 0 (Fin.last n)‖ ≤
      (4 * ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
  have hL : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set L : ℝ := ((n + 1 : ℕ) : ℝ) with hLdef
  have hr : 0 < 3 / (5 * L) := by positivity
  have hexp : (1 + 3 / (5 * L)) ^ (n + 1) < 11 / 6 := by
    have h1 : (1 + 3 / (5 * L)) ^ (n + 1) ≤ Real.exp (3 / 5) := by
      have h2 := Real.add_one_le_exp (3 / (5 * L))
      calc (1 + 3 / (5 * L)) ^ (n + 1) ≤ Real.exp (3 / (5 * L)) ^ (n + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = Real.exp (3 / 5) := by
            rw [← Real.exp_nat_mul]
            congr 1
            rw [← hLdef]
            field_simp
    refine lt_of_le_of_lt h1 (lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_)
    rw [← Real.exp_nat_mul]
    have h3 : ((5 : ℕ) : ℝ) * (3 / 5) = ((3 : ℕ) : ℝ) * 1 := by norm_num
    rw [h3, Real.exp_nat_mul]
    calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
      _ < _ := by norm_num
  refine (cyclic_product_le V hr fun θ hθ h0 => ?_).trans ?_
  · rw [det_one_sub_mul_diagonal, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at h0
    have hempty : (∏ i ∈ (∅ : Finset (Fin (n + 1))), -θ i) *
        (V.submatrix (Subtype.val : (∅ : Finset (Fin (n + 1))) → Fin (n + 1))
          (Subtype.val : (∅ : Finset (Fin (n + 1))) → Fin (n + 1))).det = 1 := by
      rw [Finset.prod_empty, one_mul]
      exact det_isEmpty
    rw [hempty] at h0
    have h1 : ∀ s : Finset (Fin (n + 1)), ‖(∏ i ∈ s, -θ i) *
        (V.submatrix (Subtype.val : s → Fin (n + 1)) (Subtype.val : s → Fin (n + 1))).det‖ ≤
        (3 / (5 * L)) ^ s.card * (6 / 5) := by
      intro s
      rw [norm_mul]
      refine mul_le_mul ?_ (h s) (norm_nonneg _) (by positivity)
      rw [norm_prod]
      simp only [norm_neg]
      exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => (hθ i).le).trans
        (Finset.prod_const _).le
    have h2 : ∑ s : Finset (Fin (n + 1)), (3 / (5 * L)) ^ s.card = (1 + 3 / (5 * L)) ^ (n + 1) := by
      have := Finset.sum_pow_mul_eq_add_pow (3 / (5 * L)) 1 (Finset.univ : Finset (Fin (n + 1)))
      simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ]
        at this
      rw [this, add_comm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), Finset.card_empty, pow_zero] at h2
    have h3 := eq_neg_of_add_eq_zero_right h0
    have h4 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun s (_ : s ∈ Finset.univ.erase ∅) =>
      h1 s)
    rw [h3, norm_neg, norm_one, ← Finset.sum_mul] at h4
    linarith
  · rw [div_pow, div_div_eq_mul_div, div_le_iff₀ (by positivity), mul_pow, mul_pow]
    have h5 : (2 : ℝ) ^ n * 5 ^ (n + 1) ≤ 4 ^ (n + 1) * 3 ^ (n + 1) := by
      rw [← mul_pow]
      calc (2 : ℝ) ^ n * 5 ^ (n + 1) ≤ 2 ^ (n + 1) * 5 ^ (n + 1) := by
            gcongr <;> norm_num
        _ = 10 ^ (n + 1) := by rw [← mul_pow]; norm_num
        _ ≤ _ := by gcongr; norm_num
    calc (2 : ℝ) ^ n * (5 ^ (n + 1) * L ^ (n + 1)) = (2 ^ n * 5 ^ (n + 1)) * L ^ (n + 1) := by ring
      _ ≤ (4 ^ (n + 1) * 3 ^ (n + 1)) * L ^ (n + 1) := by gcongr
      _ = _ := by ring

/-- The product of the weights `a j i` over consecutive pairs `j, i` of a list. -/
def walk {ι : Type*} (a : ι → ι → ℝ) : List ι → ℝ
  | [] => 1
  | [_] => 1
  | j :: i :: l => a j i * walk a (i :: l)

theorem walk_ofFn {ι : Type*} (a : ι → ι → ℝ) : ∀ {n : ℕ} (f : Fin (n + 1) → ι),
    walk a (List.ofFn f) = ∏ i : Fin n, a (f i.castSucc) (f i.succ) := by
  intro n
  induction n with
  | zero => intro f; simp [walk]
  | succ n ih =>
    intro f
    have h := ih fun i => f i.succ
    rw [List.ofFn_succ] at h ⊢
    rw [List.ofFn_succ, walk, h, Fin.prod_univ_succ]
    simp

theorem walk_append {ι : Type*} (a : ι → ι → ℝ) (j : ι) (q : List ι) : ∀ p : List ι,
    walk a (p ++ j :: q) = walk a (p ++ [j]) * walk a (j :: q)
  | [] => by simp [walk]
  | [x] => by simp [walk]
  | x :: y :: p => by
    have := walk_append a j q (y :: p)
    simp only [List.cons_append, walk] at this ⊢
    rw [this]; ring

theorem walk_nonneg {ι : Type*} {a : ι → ι → ℝ} (ha : ∀ j i, 0 ≤ a j i) : ∀ l, 0 ≤ walk a l
  | [] => zero_le_one
  | [_] => zero_le_one
  | j :: i :: l => mul_nonneg (ha j i) (walk_nonneg ha (i :: l))

/-- **Claim 6**, in abstract form.  If no directed cycle has weight above `1`, then there is a
positive potential. -/
theorem exists_potential {ι : Type*} [Fintype ι] {a : ι → ι → ℝ} (ha : ∀ j i, 0 ≤ a j i)
    (hc : ∀ (n : ℕ) (f : Fin (n + 1) → ι), Function.Injective f →
      (∏ i : Fin n, a (f i.succ) (f i.castSucc)) * a (f 0) (f (Fin.last n)) ≤ 1) :
    ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ ∀ j i, a j i * s i ≤ s j := by
  classical
  have hfin : ∀ j : ι, ({l : List ι | l.Nodup ∧ ∃ q, l = j :: q}).Finite := fun j =>
    (show ({l : List ι | l.Nodup}).Finite from
      Finite.of_fintype {l : List ι // l.Nodup}).subset fun l hl => hl.1
  have hmax : ∀ j : ι, ∃ l : List ι, (l.Nodup ∧ ∃ q, l = j :: q) ∧
      ∀ l' : List ι, (l'.Nodup ∧ ∃ q, l' = j :: q) → walk a l' ≤ walk a l := fun j =>
    Set.exists_max_image _ (walk a) (hfin j)
      ⟨[j], List.nodup_singleton j, [], rfl⟩
  choose l hl hmax using hmax
  refine ⟨fun j => walk a (l j), fun j => ?_, fun j i => ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (hmax j [j] ⟨List.nodup_singleton j, [], rfl⟩)
  · obtain ⟨hnd, q, hq⟩ := hl i
    by_cases hj : j ∈ l i
    · obtain ⟨p, r, hpr⟩ := List.append_of_mem hj
      have h1 : a j i * walk a (p ++ [j]) ≤ 1 := by
        have hnd' : (p ++ [j]).Nodup := by
          rw [hpr] at hnd
          exact hnd.sublist (by simp)
        obtain ⟨n, hn⟩ : ∃ n, (p ++ [j]).length = n + 1 := ⟨p.length, by simp⟩
        let f : Fin (n + 1) → ι := fun k => (p ++ [j]).get (k.cast hn.symm)
        have hf : List.ofFn f = p ++ [j] := by
          refine List.ext_get (by simp [hn]) fun m h1 h2 => ?_
          rw [List.get_ofFn]
          rfl
        have hfi : Function.Injective f := fun x y hxy => by
          have := hnd'.injective_get hxy
          simpa [Fin.ext_iff] using this
        have hlast : f (Fin.last n) = j := by
          have : n = p.length := by simpa using hn.symm
          simp [f, this]
        have hzero : f 0 = i := by
          have h3 : (p ++ [j]).head? = some i := by
            have : (l i).head? = some i := by rw [hq]; rfl
            rw [hpr] at this
            cases p <;> simpa using this
          rw [← hf, List.ofFn_succ] at h3
          simpa using h3
        have h2 := hc n (f ∘ Fin.rev) (hfi.comp Fin.rev_injective)
        rw [← hf, walk_ofFn]
        simp only [Function.comp, Fin.rev_zero, Fin.rev_last, hlast, hzero, Fin.rev_succ,
          Fin.rev_castSucc] at h2
        rw [mul_comm]
        rwa [Fintype.prod_equiv Fin.revPerm (fun i : Fin n => a (f i.rev.castSucc) (f i.rev.succ))
          (fun i : Fin n => a (f i.castSucc) (f i.succ)) fun _ => rfl] at h2
      have h4 : walk a (l i) = walk a (p ++ [j]) * walk a (j :: r) := by
        rw [hpr, walk_append]
      have h5 : walk a (j :: r) ≤ walk a (l j) := hmax j _ ⟨by
        rw [hpr] at hnd
        exact hnd.sublist (by simp), r, rfl⟩
      change a j i * walk a (l i) ≤ walk a (l j)
      rw [h4, ← mul_assoc]
      exact (mul_le_of_le_one_left (walk_nonneg ha _) h1).trans h5
    · have := hmax j (j :: l i) ⟨List.nodup_cons.2 ⟨hj, hnd⟩, _, rfl⟩
      change a j i * walk a (l i) ≤ walk a (l j)
      rw [hq] at this ⊢
      exact this

end PachSelectionConstant
