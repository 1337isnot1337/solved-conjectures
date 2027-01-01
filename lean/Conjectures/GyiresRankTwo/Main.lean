import Conjectures.GyiresRankTwo.Peak
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Gyires's inequality in rank two, orders at least sixteen

For a real doubly stochastic matrix `A` of order `n ≥ 16` and rank at most two,
`d_n per (A Aᵀ) < per(A)²` unless `A` is flat, where `d_n = n!/nⁿ`.

The cut estimate `CutBound` is a published result which is taken as a hypothesis.
-/

namespace GyiresRankTwo

open Real Finset Matrix
open scoped Nat

/-- The cut estimate for doubly stochastic matrices (L. Eriksson, Theorem 4(a)). -/
def CutBound (n : ℕ) : Prop :=
  ∀ B ∈ doublyStochastic ℝ (Fin n), ∀ R : Finset (Fin n), R.Nonempty → R ≠ univ →
    ((n : ℝ) - 1) / (R.card * ((n : ℝ) - R.card))
        * ∑ j, (∑ i ∈ R, B i j - R.card / n) ^ 2
      ≤ 2 * log (B.permanent / (n ! / (n : ℝ) ^ n))

/-- The rank two matrix with row parameters `x` and column parameters `y`. -/
noncomputable def mat {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => x i * (y j / t) + (1 - x i) * ((1 - y j) / (n - t))

/-- The parameter set. -/
def box (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, x i = t}

section Setup

variable {n : ℕ} {t p : ℝ} {x y : Fin n → ℝ}

lemma permanent_eq (A : Matrix (Fin n) (Fin n) ℝ) :
    A.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) := by
  rw [← permanent_transpose]
  rfl

/-- The coordinates of `mat` around the flat matrix. -/
lemma mat_eq (n0 : (n : ℝ) ≠ 0) (tp : t = n * p) (p0 : p ≠ 0) (p1 : 1 - p ≠ 0)
    (i j : Fin n) : mat t x y i j = 1 / n + (x i - p) * (y j - p) / (n * p * (1 - p)) := by
  have a : (n : ℝ) - n * p = n * (1 - p) := by ring
  unfold mat
  rw [tp, a]
  field_simp
  ring

lemma sum_dev (hx : ∑ i, x i = t) (tp : t = n * p) : ∑ i, (x i - p) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hx, tp, sub_self]

/-- `n A Aᵀ` is the all ones matrix plus a rank one matrix. -/
lemma gram_side (n0 : (n : ℝ) ≠ 0) (tp : t = n * p) (p0 : p ≠ 0) (p1 : 1 - p ≠ 0)
    (hy : ∑ i, y i = t) (i k : Fin n) :
    (mat t x y * (mat t x y)ᵀ) i k
      = (1 + n * (∑ j, (y j - p) ^ 2) / (n * p * (1 - p)) ^ 2 * (x i - p) * (x k - p)) / n := by
  rw [mul_apply]
  simp only [transpose_apply, mat_eq n0 tp p0 p1]
  set V := (n : ℝ) * p * (1 - p) with hV
  have V0 : V ≠ 0 := mul_ne_zero (mul_ne_zero n0 p0) p1
  have e : ∀ j, (1 / (n : ℝ) + (x i - p) * (y j - p) / V)
      * (1 / n + (x k - p) * (y j - p) / V)
        = 1 / n * (1 / n) + (1 / n * ((x i - p) / V + (x k - p) / V)) * (y j - p)
          + ((x i - p) * (x k - p) / V ^ 2) * (y j - p) ^ 2 := by
    intro j
    ring
  rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_dev hy tp, mul_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum _ _ ((x i - p) * (x k - p) / V ^ 2)]
  generalize ∑ j, (y j - p) ^ 2 = S
  field_simp

/-- The strength of the rank one part of `n A Aᵀ`. -/
noncomputable def cy (n : ℕ) (p : ℝ) (y : Fin n → ℝ) : ℝ :=
  n * (∑ j, (y j - p) ^ 2) / (n * p * (1 - p)) ^ 2

noncomputable def Nv (t : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (mat t x y * (mat t x y)ᵀ).permanent / (n ! / (n : ℝ) ^ n)

noncomputable def Mv (t : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (mat t x y).permanent / (n ! / (n : ℝ) ^ n)

lemma Nv_eq (n0 : (n : ℝ) ≠ 0) (tp : t = n * p) (p0 : p ≠ 0) (p1 : 1 - p ≠ 0)
    (hy : ∑ i, y i = t) : Nv t x y = gram (fun i => x i - p) (cy n p y) := by
  have f : (n ! : ℝ) ≠ 0 := by positivity
  have pw : (n : ℝ) ^ n ≠ 0 := pow_ne_zero _ n0
  unfold Nv gram
  rw [permanent_eq, Fintype.card_fin]
  have e : ∀ σ : Equiv.Perm (Fin n), ∏ i, (mat t x y * (mat t x y)ᵀ) i (σ i)
      = (∏ i, (1 + cy n p y * (x i - p) * (x (σ i) - p))) / (n : ℝ) ^ n := by
    intro σ
    rw [show (n : ℝ) ^ n = ∏ _i : Fin n, (n : ℝ) by simp, ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [gram_side n0 tp p0 p1 hy, cy]
  simp_rw [e]
  rw [← sum_div]
  field_simp

lemma Mv_eq (n0 : (n : ℝ) ≠ 0) (tp : t = n * p) (p0 : p ≠ 0) (p1 : 1 - p ≠ 0) :
    Mv t x y = ∑ j ∈ range (n + 1), law x j * law y j / bin n p j := by
  have per : (mat t x y).permanent = ∑ S : Finset (Fin n),
      wt x S * ((S.card ! * (n - S.card) ! : ℕ) / (t ^ S.card * (n - t) ^ (n - S.card))
        * law y S.card) := by
    rw [permanent_eq]
    have e : ∀ σ : Equiv.Perm (Fin n), ∏ i, mat t x y i (σ i)
        = ∑ S : Finset (Fin n), wt x S / (t ^ S.card * (n - t) ^ (n - S.card))
          * wt y (S.image σ) := by
      intro σ
      unfold mat
      rw [prod_add, powerset_univ]
      refine sum_congr rfl fun S _ => ?_
      have c : (S.image σ)ᶜ = Sᶜ.image σ := by
        ext a
        simp only [mem_compl, mem_image]
        constructor
        · intro h
          refine ⟨σ.symm a, fun c => h ⟨_, c, σ.apply_symm_apply a⟩, σ.apply_symm_apply a⟩
        · rintro ⟨b, hb, rfl⟩ ⟨d, hd, e⟩
          exact hb (σ.injective e ▸ hd)
      have sc : Sᶜ.card = n - S.card := by rw [card_compl, Fintype.card_fin]
      rw [← compl_eq_univ_sdiff, wt, wt, c, prod_image σ.injective.injOn,
        prod_image σ.injective.injOn, prod_mul_distrib, prod_mul_distrib, prod_div_distrib,
        prod_div_distrib, prod_const, prod_const, sc]
      ring
    simp_rw [e]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← mul_sum, sum_perm_image S (wt y), Fintype.card_fin]
    unfold law
    ring
  rw [show (∑ j ∈ range (n + 1), law x j * law y j / bin n p j)
      = ∑ j ∈ range (Fintype.card (Fin n) + 1), law x j * (law y j / bin n p j) by
    rw [Fintype.card_fin]
    exact sum_congr rfl fun j _ => mul_div_assoc _ _ _,
    sum_law_mul x fun j => law y j / bin n p j, Mv, per, sum_div]
  refine sum_congr rfl fun S _ => ?_
  have jn : S.card ≤ n := by
    have := card_le_univ S
    rwa [Fintype.card_fin] at this
  have key : ((S.card ! * (n - S.card) ! : ℕ) : ℝ) / (t ^ S.card * (n - t) ^ (n - S.card))
      / (n ! / (n : ℝ) ^ n) = (bin n p S.card)⁻¹ := by
    have ch : (n.choose S.card : ℝ) = n ! / (S.card ! * (n - S.card) !) := by
      have := Nat.choose_mul_factorial_mul_factorial jn
      rw [mul_assoc] at this
      rw [eq_div_iff (by positivity)]
      exact_mod_cast this
    have e : (n : ℝ) - n * p = n * (1 - p) := by ring
    have pw : (n : ℝ) ^ n = n ^ S.card * n ^ (n - S.card) := by
      rw [← pow_add, Nat.add_sub_cancel' jn]
    unfold bin
    rw [ch, tp, e, mul_pow, mul_pow, pw]
    push_cast
    field_simp
  rw [show law y S.card / bin n p S.card = (bin n p S.card)⁻¹ * law y S.card by
    rw [div_eq_inv_mul], ← key]
  ring

/-- The upper bound for `N` through the law of the row parameters. -/
lemma Nv_le (n0 : (n : ℝ) ≠ 0) (tp : t = n * p) (p0 : 0 < p) (p1 : p < 1)
    (cyy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∑ i, y i = t) : Nv t x y ≤ ∑ j ∈ range (n + 1), law x j ^ 2 / bin n p j := by
  have npos : 0 < n := Nat.pos_of_ne_zero fun h => n0 (by rw [h, Nat.cast_zero])
  have nR : (0 : ℝ) < n := by exact_mod_cast npos
  have t0 : 0 < t := by rw [tp]; positivity
  have tn : 0 < (n : ℝ) - t := by
    have : (n : ℝ) * p < n := mul_lt_of_lt_one_right nR p1
    rw [tp]
    linarith
  set Y : Fin n → ℝ := fun k => y k / t with hY
  set Z : Fin n → ℝ := fun k => (1 - y k) / (n - t) with hZ
  have Y0 : ∀ k, 0 ≤ Y k := fun k => div_nonneg (cyy k).1 t0.le
  have Z0 : ∀ k, 0 ≤ Z k := fun k => div_nonneg (sub_nonneg.mpr (cyy k).2) tn.le
  have Ys : ∑ k, Y k = 1 := by
    simp only [hY]
    rw [← sum_div, hy, div_self t0.ne']
  have Zs : ∑ k, Z k = 1 := by
    simp only [hZ]
    rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hy, div_self tn.ne']
  set w : (Fin n → Fin n) → ℝ := fun f => ∏ i, mat t x y i (f i) with hw
  set μ : (Fin n → Fin n) → ℝ := fun f => ∑ σ : Equiv.Perm (Fin n), w (f ∘ σ) with hμ
  set π' : Finset (Fin n) → (Fin n → Fin n) → ℝ :=
    fun S f => (∏ i ∈ S, Y (f i)) * ∏ i ∈ Sᶜ, Z (f i) with hπ
  set c : ℕ → (Fin n → Fin n) → ℝ :=
    fun j f => (j ! * (n - j) ! : ℕ) * ∑ S ∈ univ.powersetCard j, π' S f with hc
  -- expand the permanent over the column choices
  have per : (mat t x y * (mat t x y)ᵀ).permanent = ∑ f, w f * μ f := by
    rw [permanent_eq]
    have e : ∀ σ : Equiv.Perm (Fin n), ∏ i, (mat t x y * (mat t x y)ᵀ) i (σ i)
        = ∑ f : Fin n → Fin n, w f * w (f ∘ σ.symm) := by
      intro σ
      simp only [mul_apply, transpose_apply]
      rw [prod_univ_sum, Fintype.piFinset_univ]
      refine sum_congr rfl fun f _ => ?_
      rw [prod_mul_distrib]
      congr 1
      simp only [hw, Function.comp]
      exact Fintype.prod_equiv σ _ _ fun i => by rw [σ.symm_apply_apply]
    simp_rw [e]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [← mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) fun σ => w (f ∘ σ)
  have inv : ∀ (f : Fin n → Fin n) (σ : Equiv.Perm (Fin n)), μ (f ∘ σ) = μ f := by
    intro f σ
    simp only [hμ]
    exact Equiv.sum_comp (Equiv.mulLeft σ) fun τ => w (f ∘ τ)
  have sym : (n ! : ℝ) * (mat t x y * (mat t x y)ᵀ).permanent = ∑ f, μ f ^ 2 := by
    have e : ∀ σ : Equiv.Perm (Fin n), ∑ f, w f * μ f = ∑ f, w (f ∘ σ) * μ f := by
      intro σ
      let E : (Fin n → Fin n) ≃ (Fin n → Fin n) := Equiv.arrowCongr σ.symm (Equiv.refl _)
      have Ea : ∀ f, E f = f ∘ σ := fun f => rfl
      rw [← Equiv.sum_comp E fun f => w f * μ f]
      exact sum_congr rfl fun f _ => by rw [Ea, inv]
    have : (n ! : ℝ) * ∑ f, w f * μ f = ∑ σ : Equiv.Perm (Fin n), ∑ f, w (f ∘ σ) * μ f := by
      rw [sum_congr rfl fun σ _ => (e σ).symm, sum_const, card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
    rw [per, this, sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [← sum_mul, pow_two]
  -- the symmetrised weight through the counts
  have wsum : ∀ g, w g = ∑ S : Finset (Fin n), wt x S * π' S g := by
    intro g
    simp only [hw, mat]
    rw [prod_add, powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    rw [← compl_eq_univ_sdiff, wt, hπ, prod_mul_distrib, prod_mul_distrib]
    ring
  have μc : ∀ f, μ f = ∑ j ∈ range (n + 1), law x j * c j f := by
    intro f
    rw [show (∑ j ∈ range (n + 1), law x j * c j f)
        = ∑ j ∈ range (Fintype.card (Fin n) + 1), law x j * c j f by rw [Fintype.card_fin],
      sum_law_mul x fun j => c j f]
    simp only [hμ, wsum]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← mul_sum]
    congr 1
    have e : ∀ σ : Equiv.Perm (Fin n), π' S (f ∘ σ) = π' (S.image σ) f := by
      intro σ
      have cm : (S.image σ)ᶜ = Sᶜ.image σ := by
        ext a
        simp only [mem_compl, mem_image]
        constructor
        · intro h
          refine ⟨σ.symm a, fun c => h ⟨_, c, σ.apply_symm_apply a⟩, σ.apply_symm_apply a⟩
        · rintro ⟨b, hb, rfl⟩ ⟨d, hd, e⟩
          exact hb (σ.injective e ▸ hd)
      simp only [hπ, Function.comp]
      rw [cm, prod_image σ.injective.injOn, prod_image σ.injective.injOn]
    rw [sum_congr rfl fun σ _ => e σ, sum_perm_image S fun T => π' T f, Fintype.card_fin]
  have c0 : ∀ j f, 0 ≤ c j f := by
    intro j f
    simp only [hc]
    refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun S _ => ?_)
    exact mul_nonneg (prod_nonneg fun i _ => Y0 _) (prod_nonneg fun i _ => Z0 _)
  set d : ℝ := n ! / (n : ℝ) ^ n with hd
  have d0 : 0 < d := by
    have : (0 : ℝ) < n ! := by positivity
    positivity
  have B0 : ∀ j ∈ range (n + 1), 0 < bin n p j := fun j hj =>
    bin_pos p0 p1 (by have := mem_range.mp hj; omega)
  have flat : ∀ f, ∑ j ∈ range (n + 1), bin n p j * c j f = d := by
    intro f
    have e : ∀ j ∈ range (n + 1), bin n p j * c j f
        = (n ! : ℝ)
          * ∑ S ∈ univ.powersetCard j, (p ^ S.card * (1 - p) ^ (n - S.card)) * π' S f := by
      intro j hj
      have jn : j ≤ n := by have := mem_range.mp hj; omega
      have ch : (n.choose j : ℝ) * (j ! * (n - j) ! : ℕ) = n ! := by
        have := Nat.choose_mul_factorial_mul_factorial jn
        rw [mul_assoc] at this
        exact_mod_cast this
      rw [sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2], ← mul_sum, ← ch]
      simp only [hc, bin]
      ring
    have total : ∑ S : Finset (Fin n), (p ^ S.card * (1 - p) ^ (n - S.card)) * π' S f
        = ∏ i, (p * Y (f i) + (1 - p) * Z (f i)) := by
      rw [prod_add, powerset_univ]
      refine sum_congr rfl fun S _ => ?_
      have sc : Sᶜ.card = n - S.card := by rw [card_compl, Fintype.card_fin]
      rw [← compl_eq_univ_sdiff, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, sc]
      simp only [hπ]
      ring
    have half : ∀ k, p * Y k + (1 - p) * Z k = 1 / n := by
      intro k
      have e : (n : ℝ) - t = n * (1 - p) := by rw [tp]; ring
      simp only [hY, hZ]
      rw [e, tp]
      have : 1 - p ≠ 0 := by linarith
      have := p0.ne'
      field_simp
      ring
    rw [sum_congr rfl e, ← mul_sum]
    have : ∑ j ∈ range (n + 1), ∑ S ∈ univ.powersetCard j,
        (p ^ S.card * (1 - p) ^ (n - S.card)) * π' S f
          = ∑ S : Finset (Fin n), (p ^ S.card * (1 - p) ^ (n - S.card)) * π' S f := by
      rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]
    rw [this, total]
    simp only [half]
    rw [prod_const, card_univ, Fintype.card_fin, hd, div_pow, one_pow]
    ring
  have csum : ∀ j ∈ range (n + 1), ∑ f, c j f = (n ! : ℝ) := by
    intro j hj
    have jn : j ≤ n := by have := mem_range.mp hj; omega
    have one : ∀ S : Finset (Fin n), ∑ f, π' S f = 1 := by
      intro S
      have e : ∀ f : Fin n → Fin n, π' S f = ∏ i, (if i ∈ S then Y (f i) else Z (f i)) := by
        intro f
        simp only [hπ]
        rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,
          ← compl_eq_univ_sdiff]
      simp_rw [e]
      rw [← Fintype.prod_sum fun i k => if i ∈ S then Y k else Z k]
      refine prod_eq_one fun i _ => ?_
      split
      · exact Ys
      · exact Zs
    simp only [hc]
    rw [← mul_sum, sum_comm, sum_congr rfl fun S _ => one S, sum_const, card_powersetCard,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have := Nat.choose_mul_factorial_mul_factorial jn
    rw [mul_assoc, mul_comm] at this
    exact_mod_cast this
  have cs : ∀ f, μ f ^ 2 ≤ d * ∑ j ∈ range (n + 1), law x j ^ 2 / bin n p j * c j f := by
    intro f
    rw [μc, ← flat f]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun j hj => mul_nonneg (B0 j hj).le (c0 j f))
      (fun j hj => mul_nonneg (div_nonneg (sq_nonneg _) (B0 j hj).le) (c0 j f)) fun j hj => ?_
    have := (B0 j hj).ne'
    refine le_of_eq ?_
    field_simp
  have bound : ∑ f, μ f ^ 2 ≤ d * ((∑ j ∈ range (n + 1), law x j ^ 2 / bin n p j) * n !) := by
    refine (sum_le_sum fun f _ => cs f).trans_eq ?_
    rw [← mul_sum, sum_comm, sum_mul]
    congr 1
    exact sum_congr rfl fun j hj => by rw [← mul_sum, csum j hj]
  have f0 : (0 : ℝ) < n ! := by positivity
  unfold Nv
  rw [← hd, div_le_iff₀ d0]
  refine le_of_mul_le_mul_left ?_ f0
  rw [sym]
  exact bound.trans_eq (by ring)

end Setup

/-! ## The minimum of `M - √N` -/

section Min

variable {n : ℕ} {t p : ℝ} {x y : Fin n → ℝ}

/-- The components of `√N` as a Euclidean norm. -/
noncomputable def vec (a : Fin n → ℝ) (c : ℝ) (j : Fin (n + 1)) : ℝ :=
  esym a j * √c ^ (j : ℕ) / √(n.choose j)

lemma sqrt_gram (a : Fin n → ℝ) {c : ℝ} (c0 : 0 ≤ c) :
    √(gram a c) = √(∑ j, vec a c j ^ 2) := by
  congr 1
  rw [gram_eq, Fintype.card_fin, Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [vec, div_pow, mul_pow, ← pow_mul, mul_comm (j : ℕ) 2, pow_mul, sq_sqrt c0,
    sq_sqrt (Nat.cast_nonneg _)]

/-- Strict convexity of the Euclidean norm, componentwise. -/
lemma norm_mid {m : ℕ} {g1 g2 g : Fin m → ℝ} {i0 i2 : Fin m}
    (le : ∀ j, |g j| ≤ |(g1 j + g2 j) / 2|) (a : g1 i0 = 1) (b : g2 i0 = 1) (ne : g1 i2 ≠ g2 i2) :
    √(∑ j, g j ^ 2) < (√(∑ j, g1 j ^ 2) + √(∑ j, g2 j ^ 2)) / 2 := by
  set v1 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 g1 with h1
  set v2 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 g2 with h2
  have nrm : ∀ w : Fin m → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖
      = √(∑ j, w j ^ 2) := by
    intro w
    rw [EuclideanSpace.norm_eq]
    simp
  have ray : ¬SameRay ℝ v1 v2 := by
    intro h
    rw [sameRay_iff_norm_smul_eq] at h
    have c0 := congrArg (fun w : EuclideanSpace ℝ (Fin m) => w i0) h
    have c2 := congrArg (fun w : EuclideanSpace ℝ (Fin m) => w i2) h
    simp only [h1, h2, PiLp.smul_apply, smul_eq_mul] at c0 c2
    rw [a, b, mul_one, mul_one] at c0
    rw [← h1, ← h2] at c0 c2
    have pos : 0 < ‖v1‖ := by
      refine norm_pos_iff.mpr fun z => ?_
      have := congrArg (fun w : EuclideanSpace ℝ (Fin m) => w i0) z
      simp [h1, a] at this
    rw [← c0] at c2
    exact ne (mul_left_cancel₀ pos.ne' c2).symm
  have strict := norm_add_lt_of_not_sameRay ray
  have e : √(∑ j, g j ^ 2) ≤ √(∑ j, ((g1 j + g2 j) / 2) ^ 2) :=
    sqrt_le_sqrt (sum_le_sum fun j _ => sq_le_sq.mpr (le j))
  have f : √(∑ j, ((g1 j + g2 j) / 2) ^ 2) = ‖v1 + v2‖ / 2 := by
    have : v1 + v2 = (2 : ℝ) • (WithLp.toLp 2 fun j => (g1 j + g2 j) / 2) := by
      ext j
      simp only [h1, h2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [this, norm_smul, nrm, Real.norm_two]
    ring
  have n1 : ‖v1‖ = √(∑ j, g1 j ^ 2) := nrm g1
  have n2 : ‖v2‖ = √(∑ j, g2 j ^ 2) := nrm g2
  rw [n1, n2] at strict
  linarith

/-- The generating polynomial of the elementary symmetric functions. -/
lemma coeff_esym (z : Fin n → ℝ) (j : ℕ) :
    (∏ i, (1 + Polynomial.C (z i) * Polynomial.X)).coeff j = esym z j := by
  rw [prod_one_add, Polynomial.finsetSum_coeff, esym]
  have : ∀ S : Finset (Fin n), (∏ i ∈ S, Polynomial.C (z i) * Polynomial.X).coeff j
      = if S.card = j then ∏ i ∈ S, z i else 0 := by
    intro S
    rw [prod_mul_distrib, prod_const, ← map_prod, Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  simp_rw [this]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp [mem_powersetCard]

/-- With a fixed sum, each elementary symmetric function is affine in the product. -/
lemma esym_pair (z : Fin n → ℝ) {a b : Fin n} (ab : a ≠ b) (s : ℝ) (j : ℕ) :
    ∃ α β : ℝ, (j = 2 → β = 1) ∧
      ∀ u v : ℝ, u + v = s → esym (pair z a b u v) j = α + β * (u * v) := by
  set R : Polynomial ℝ := ∏ i ∈ ({a, b} : Finset (Fin n))ᶜ, (1 + Polynomial.C (z i) * Polynomial.X)
    with hR
  refine ⟨R.coeff j + s * (Polynomial.X * R).coeff j, (Polynomial.X ^ 2 * R).coeff j,
    fun h => ?_, fun u v huv => ?_⟩
  · rw [h, show (2 : ℕ) = 0 + 2 from rfl, Polynomial.coeff_X_pow_mul,
      Polynomial.coeff_zero_eq_eval_zero, hR, Polynomial.eval_prod]
    simp
  · have e : ∏ i, (1 + Polynomial.C (pair z a b u v i) * Polynomial.X)
        = R + Polynomial.C s * (Polynomial.X * R)
          + Polynomial.C (u * v) * (Polynomial.X ^ 2 * R) := by
      rw [prod_pair z ab u v fun q => 1 + Polynomial.C q * Polynomial.X, ← hR, ← huv]
      simp only [map_add, map_mul]
      ring
    rw [← coeff_esym, e]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    ring

lemma dev_pair (x : Fin n → ℝ) (a b : Fin n) (u v p : ℝ) :
    (fun i => pair x a b u v i - p) = pair (fun i => x i - p) a b (u - p) (v - p) := by
  funext i
  unfold pair
  simp only [Function.update_apply]
  split
  · rfl
  split <;> rfl

/-- A parameter vector with two unequal interior coordinates is a midpoint. -/
lemma move (hx : x ∈ box n t) (red : ¬Reduced x) (p : ℝ) :
    ∃ x1 x2, x1 ∈ box n t ∧ x2 ∈ box n t ∧
      (∀ j, law x j = (law x1 j + law x2 j) / 2) ∧
      (∀ j, esym (fun i => x i - p) j
        = (esym (fun i => x1 i - p) j + esym (fun i => x2 i - p) j) / 2) ∧
      esym (fun i => x1 i - p) 2 ≠ esym (fun i => x2 i - p) 2 ∧
      ∑ i, (x i - p) ^ 2 = (∑ i, (x1 i - p) ^ 2 + ∑ i, (x2 i - p) ^ 2) / 2 ∧
      ∑ i, (x1 i - p) ^ 2 ≠ ∑ i, (x2 i - p) ^ 2 := by
  simp only [Reduced, not_forall] at red
  obtain ⟨a, b, ha, hb, ne⟩ := red
  have ab : a ≠ b := fun c => ne (by rw [c])
  obtain ⟨u, v, u', v', s1, s2, mid, dif, c1, c2⟩ := pair_move ab hx.1 ha hb ne
  have feas : ∀ c d : ℝ, c + d = x a + x b → (∀ i, pair x a b c d i ∈ Set.Icc (0 : ℝ) 1) →
      pair x a b c d ∈ box n t := by
    intro c d cd cube
    refine ⟨cube, ?_⟩
    have a1 := sum_pair_eq x ab c d id
    have a2 := sum_split x ab id
    simp only [id] at a1 a2
    rw [a1, cd, ← a2]
    exact hx.2
  refine ⟨pair x a b u v, pair x a b u' v', feas u v s1 c1, feas u' v' s2 c2, fun j => ?_,
    fun j => ?_, ?_, ?_, ?_⟩
  · obtain ⟨α, β, h⟩ := law_pair x ab (x a + x b) j
    have m := h (x a) (x b) rfl
    rw [pair_self] at m
    rw [m, h u v s1, h u' v' s2]
    linear_combination (-β / 2) * mid
  all_goals
    have z : ∀ c d : ℝ, (fun i => pair x a b c d i - p)
        = pair (fun i => x i - p) a b (c - p) (d - p) := fun c d => dev_pair x a b c d p
    have self : (fun i => x i - p)
        = pair (fun i => x i - p) a b (x a - p) (x b - p) :=
      (pair_self (fun i => x i - p) a b).symm
    set s := x a + x b - 2 * p with hs
    have t0 : x a - p + (x b - p) = s := by rw [hs]; ring
    have t1 : u - p + (v - p) = s := by rw [hs]; linarith
    have t2 : u' - p + (v' - p) = s := by rw [hs]; linarith
  · obtain ⟨α, β, _, h⟩ := esym_pair (fun i => x i - p) ab s j
    rw [z u v, z u' v']
    conv_lhs => rw [self]
    rw [h _ _ t0, h _ _ t1, h _ _ t2]
    linear_combination (-β / 2) * mid + (β * p / 2) * s1 + (β * p / 2) * s2
  · obtain ⟨α, β, two, h⟩ := esym_pair (fun i => x i - p) ab s 2
    rw [z u v, z u' v', h _ _ t1, h _ _ t2, two rfl]
    intro c
    refine dif ?_
    linear_combination c + p * s1 - p * s2
  all_goals
    have sq : ∀ c d : ℝ, c + d = x a + x b → ∑ i, (pair x a b c d i - p) ^ 2
        = (x a + x b - 2 * p) ^ 2 - 2 * (c * d - p * (x a + x b) + p ^ 2)
          + ∑ i ∈ ({a, b} : Finset (Fin n))ᶜ, (x i - p) ^ 2 := by
      intro c d cd
      rw [sum_pair_eq x ab c d fun q => (q - p) ^ 2, ← cd]
      ring
  · have m := sq (x a) (x b) rfl
    rw [pair_self] at m
    rw [m, sq u v s1, sq u' v' s2]
    linear_combination mid
  · rw [sq u v s1, sq u' v' s2]
    intro c
    exact dif (by linarith)

lemma gram_const (c : ℝ) : gram (fun _ : Fin n => (0 : ℝ)) c = 1 := by
  unfold gram
  simp [Fintype.card_perm, Nat.factorial_ne_zero]

lemma gram_c0 (a : Fin n → ℝ) : gram a 0 = 1 := gram_zero a

lemma Mv_flat (n0 : (n : ℝ) ≠ 0) (h : ∀ i j, mat t x y i j = 1 / n) : Mv t x y = 1 := by
  have f : (n ! : ℝ) ≠ 0 := by positivity
  have pw : (n : ℝ) ^ n ≠ 0 := pow_ne_zero _ n0
  unfold Mv
  rw [permanent_eq]
  simp only [h, prod_const, card_univ, Fintype.card_fin, sum_const, Fintype.card_perm,
    nsmul_eq_mul, div_pow, one_pow]
  field_simp

lemma mat_nonneg (t0 : 0 ≤ t) (tn : t ≤ n) (hx : x ∈ box n t) (hy : y ∈ box n t) (i j : Fin n) :
    0 ≤ mat t x y i j := by
  unfold mat
  have := hx.1 i
  have := hy.1 j
  exact add_nonneg (mul_nonneg (hx.1 i).1 (div_nonneg (hy.1 j).1 t0))
    (mul_nonneg (sub_nonneg.mpr (hx.1 i).2)
      (div_nonneg (sub_nonneg.mpr (hy.1 j).2) (sub_nonneg.mpr tn)))

lemma Mv_nonneg (t0 : 0 ≤ t) (tn : t ≤ n) (hx : x ∈ box n t) (hy : y ∈ box n t) :
    0 ≤ Mv t x y := by
  unfold Mv
  rw [permanent_eq]
  exact div_nonneg (sum_nonneg fun σ _ => prod_nonneg fun i _ => mat_nonneg t0 tn hx hy _ _)
    (by positivity)

lemma isCompact_box : IsCompact (box n t) := by
  have e : box n t = (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) ∩ {q | ∑ i, q i = t} := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_univ_pi]
    rfl
  rw [e]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (f := fun q : Fin n → ℝ => ∑ i, q i) (by fun_prop) continuous_const)

end Min

/-! ## Comparing the bounds on reduced vectors -/

section Core

variable {n : ℕ} {t p : ℝ} {x y : Fin n → ℝ}

lemma mat_doubly (t0 : 0 < t) (tn : t < n) (hx : x ∈ box n t)
    (hy : y ∈ box n t) : mat t x y ∈ doublyStochastic ℝ (Fin n) := by
  have row : ∀ a b : Fin n → ℝ, b ∈ box n t → ∀ c : ℝ,
      ∑ j, (c * (b j / t) + (1 - c) * ((1 - b j) / (n - t))) = 1 := by
    intro a b hb c
    have u : ∑ j, b j / t = 1 := by rw [← sum_div, hb.2, div_self t0.ne']
    have v : ∑ j, (1 - b j) / (n - t) = 1 := by
      rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, hb.2, div_self (by linarith : (n : ℝ) - t ≠ 0)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, u, v]
    ring
  refine mem_doublyStochastic_iff_sum.mpr
    ⟨mat_nonneg t0.le tn.le hx hy, fun i => row x y hy (x i), fun j => ?_⟩
  have e : ∀ i, mat t x y i j = y j * (x i / t) + (1 - y j) * ((1 - x i) / (n - t)) := by
    intro i
    unfold mat
    ring
  simp_rw [e]
  exact row y x hx (y j)

/-- The dispersion of `x` as a fraction of that of a single Bernoulli variable per entry. -/
noncomputable def rho (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, (x i - p) ^ 2) / (n * p * (1 - p))

lemma sum_dev_sq (hx : ∑ i, x i = t) (tp : t = n * p) :
    ∑ i, (x i - p) ^ 2 = ∑ i, x i ^ 2 - n * p ^ 2 := by
  have e : ∀ i, (x i - p) ^ 2 = x i ^ 2 - 2 * p * x i + p ^ 2 := by
    intro i
    ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hx, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, tp]
  ring

lemma var_sum (hx : ∑ i, x i = t) (tp : t = n * p) :
    ∑ i, x i * (1 - x i) = n * p * (1 - p) - ∑ i, (x i - p) ^ 2 := by
  have e : ∀ i, x i * (1 - x i) = x i - x i ^ 2 := by
    intro i
    ring
  simp_rw [e]
  rw [sum_sub_distrib, hx, sum_dev_sq hx tp, tp]
  ring

lemma dev_pos (ne : ∃ i, x i ≠ p) : 0 < ∑ i, (x i - p) ^ 2 := by
  obtain ⟨i, hi⟩ := ne
  exact sum_pos' (fun j _ => sq_nonneg _)
    ⟨i, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

/-- The entropy estimate for a reduced row vector. -/
lemma entropy (cut : CutBound n) (n16 : 16 ≤ n) (tp : t = n * p) (p0 : 0 < p) (p2 : p ≤ 1 / 2)
    (hx : x ∈ box n t) (hy : y ∈ box n t) (red : Reduced x) (ne : ∃ i, x i ≠ p) :
    (1 - 1 / (n : ℝ)) * (rho p y * (rho p x / (2 - rho p x)))
      ≤ 2 * log (Mv t x y) := by
  have nR : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have t0 : 0 < t := by rw [tp]; positivity
  have tn : t < n := by
    rw [tp]
    exact mul_lt_of_lt_one_right nR (by linarith)
  set V := (n : ℝ) * p * (1 - p) with hV
  have V0 : 0 < V := by
    have : 0 < 1 - p := by linarith
    positivity
  have Vt : V = t * (n - t) / n := by
    rw [hV, tp]
    field_simp
  have Dx := dev_pos ne
  have rx0 : 0 < rho p x := div_pos Dx V0
  have rx1 : rho p x ≤ 1 := by
    rw [rho, div_le_one V0]
    have : ∑ i, x i * (1 - x i) = V - ∑ i, (x i - p) ^ 2 := var_sum hx.2 tp
    have : 0 ≤ ∑ i, x i * (1 - x i) := sum_nonneg fun i _ =>
      mul_nonneg (hx.1 i).1 (sub_nonneg.mpr (hx.1 i).2)
    linarith
  have ry0 : 0 ≤ rho p y := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) V0.le
  obtain ⟨k, l, r, q, h⟩ := exists_shape hx.1 red
  have klr : k + l + r = n := by simpa using h.card
  have tq : t = k + r * q := by rw [← hx.2, h.sum]
  -- the bound coming from a set of rows on which `x` is constant
  have side : ∀ (R : Finset (Fin n)) (m : ℕ) (c a : ℝ), R.card = m → 0 < m → m < n →
      (∀ j, ∑ i ∈ R, mat t x y i j - m / n = c * (y j - p)) →
      (n - 1) / (m * (n - m)) * c ^ 2 * V = (1 - 1 / n) * a →
      (1 - 1 / (n : ℝ)) * (rho p y * a) ≤ 2 * log (Mv t x y) := by
    intro R m c a Rm m0 mn col val
    have := cut (mat t x y) (mat_doubly t0 tn hx hy) R (card_pos.mp (Rm ▸ m0)) (by
      intro e
      rw [e, card_univ, Fintype.card_fin] at Rm
      omega)
    rw [Rm] at this
    refine le_trans (le_of_eq ?_) this
    have sq : ∑ j, (∑ i ∈ R, mat t x y i j - m / n) ^ 2 = c ^ 2 * (V * rho p y) := by
      simp_rw [col, mul_pow]
      rw [← mul_sum, rho, ← hV, mul_div_cancel₀ _ V0.ne']
    rw [sq]
    linear_combination (-rho p y) * val
  have kn : k < n := by
    refine lt_of_le_of_ne (by omega) fun e => ?_
    have all : ∀ i, x i = 1 := by
      intro i
      have c : (univ.filter fun i => x i = 1) = univ :=
        eq_univ_of_card _ (by rw [h.ones, e, Fintype.card_fin])
      have := mem_univ i
      rw [← c, mem_filter] at this
      exact this.2
    have : t = n := by
      rw [← hx.2]
      simp [all]
    linarith
  have ln : l < n := by
    refine lt_of_le_of_ne (by omega) fun e => ?_
    have all : ∀ i, x i = 0 := by
      intro i
      have c : (univ.filter fun i => x i = 0) = univ :=
        eq_univ_of_card _ (by rw [h.zeros, e, Fintype.card_fin])
      have := mem_univ i
      rw [← c, mem_filter] at this
      exact this.2
    have : t = 0 := by
      rw [← hx.2]
      simp [all]
    linarith
  have kR : (0 : ℝ) < n - k := by
    have : (k : ℝ) < n := by exact_mod_cast kn
    linarith
  have lR : (0 : ℝ) < n - l := by
    have : (l : ℝ) < n := by exact_mod_cast ln
    linarith
  have ntR : (0 : ℝ) < n - t := by linarith
  set a : ℝ := k * (n - t) / ((n - k) * t) with ha
  set b : ℝ := l * t / ((n - l) * (n - t)) with hb
  have ones : 0 < k → (1 - 1 / (n : ℝ)) * (rho p y * a) ≤ 2 * log (Mv t x y) := by
    intro k0
    have kpos : (0 : ℝ) < k := by exact_mod_cast k0
    refine side (univ.filter fun i => x i = 1) k (k / t) a h.ones k0 kn (fun j => ?_) ?_
    · have e : ∀ i ∈ univ.filter fun i => x i = 1, mat t x y i j = y j / t := by
        intro i hi
        unfold mat
        rw [(mem_filter.mp hi).2]
        ring
      rw [sum_congr rfl e, sum_const, h.ones, nsmul_eq_mul, tp]
      have := p0.ne'
      field_simp
    · rw [ha, Vt]
      field_simp
  have zeros : 0 < l → (1 - 1 / (n : ℝ)) * (rho p y * b) ≤ 2 * log (Mv t x y) := by
    intro l0
    have lpos : (0 : ℝ) < l := by exact_mod_cast l0
    refine side (univ.filter fun i => x i = 0) l (-(l / (n - t))) b h.zeros l0 ln
      (fun j => ?_) ?_
    · have e : ∀ i ∈ univ.filter fun i => x i = 0, mat t x y i j = (1 - y j) / (n - t) := by
        intro i hi
        unfold mat
        rw [(mem_filter.mp hi).2]
        ring
      rw [sum_congr rfl e, sum_const, h.zeros, nsmul_eq_mul]
      have e' : (n : ℝ) - t = n * (1 - p) := by rw [tp]; ring
      have : 1 - p ≠ 0 := by linarith
      rw [e']
      field_simp
      ring
    · rw [hb, Vt, neg_sq]
      field_simp
  -- one of the two sides is large enough
  have big : ∀ m : ℝ, rho p x / (2 - rho p x) ≤ m →
      (1 - 1 / (n : ℝ)) * (rho p y * m) ≤ 2 * log (Mv t x y) →
      (1 - 1 / (n : ℝ)) * (rho p y * (rho p x / (2 - rho p x))) ≤ 2 * log (Mv t x y) := by
    intro m le hm
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le ry0) ?_) hm
    rw [sub_nonneg, div_le_one nR]
    exact_mod_cast (show 1 ≤ n by omega)
  have frac : rho p x / (2 - rho p x) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have fpos : 0 < rho p x / (2 - rho p x) := div_pos rx0 (by linarith)
  have dev : ∑ i, (x i - p) ^ 2 = k + r * q ^ 2 - t ^ 2 / n := by
    rw [sum_dev_sq hx.2 tp, h.sum_eq fun z => z ^ 2, tp]
    field_simp
    ring
  rcases Nat.eq_zero_or_pos r with r0 | r0
  · have tk : t = k := by rw [tq, r0]; simp
    have lk : (l : ℝ) = n - k := by
      have : (k : ℝ) + l = n := by exact_mod_cast (show k + l = n by omega)
      linarith
    have k0 : 0 < k := by
      have : (0 : ℝ) < k := by linarith
      exact_mod_cast this
    have kpos : (0 : ℝ) < k := by exact_mod_cast k0
    have a1 : a = 1 := by
      rw [ha, tk]
      field_simp
    exact big 1 frac (a1 ▸ ones k0)
  · have rR : (0 : ℝ) < r := by exact_mod_cast r0
    obtain ⟨q0, q1⟩ := h.q01 r0.ne'
    have tk : (0 : ℝ) < t - k := by
      have := mul_pos rR q0
      linarith
    have ntl : (0 : ℝ) < n - t - l := by
      have e : (n : ℝ) = k + l + r := by exact_mod_cast klr.symm
      have := mul_lt_mul_of_pos_left q1 rR
      linarith
    have a1 : 1 - a = n * (t - k) / ((n - k) * t) := by
      rw [ha]
      field_simp
      ring
    have b1 : 1 - b = n * (n - t - l) / ((n - l) * (n - t)) := by
      rw [hb]
      field_simp
      ring
    have r1 : 1 - rho p x = r * q * (1 - q) / V := by
      rw [rho, ← hV, one_sub_div V0.ne']
      congr 1
      rw [dev, Vt, tq]
      have : (k : ℝ) + r * q ≠ 0 := by rw [← tq]; exact t0.ne'
      field_simp
      ring
    have qr : 0 < 1 - rho p x := by
      rw [r1]
      have : 0 < 1 - q := by linarith
      positivity
    have ident : (1 - a)⁻¹ + (1 - b)⁻¹ - 1 = (1 - rho p x)⁻¹ := by
      have e : (n : ℝ) = k + l + r := by exact_mod_cast klr.symm
      have u : t - k = r * q := by linarith
      have v : (n : ℝ) - t - l = r * (1 - q) := by rw [e]; linarith
      have q1' : 0 < 1 - q := by linarith
      have tpos : 0 < (k : ℝ) + r * q := by linarith
      have npos : 0 < (k : ℝ) + l + r := by rw [← e]; exact nR
      have d1 : (k : ℝ) + l + r - k ≠ 0 := by rw [← e]; exact kR.ne'
      have d2 : (k : ℝ) + l + r - l ≠ 0 := by rw [← e]; exact lR.ne'
      have d3 : (k : ℝ) + l + r - (k + r * q) ≠ 0 := by rw [← e, ← tq]; exact ntR.ne'
      rw [a1, b1, r1, inv_div, inv_div, inv_div, u, v, Vt, tq, e]
      have := rR.ne'
      have := q0.ne'
      have := q1'.ne'
      have := npos.ne'
      field_simp
      ring
    have a0 : 0 < 1 - a := by
      rw [a1]
      positivity
    have b0 : 0 < 1 - b := by
      rw [b1]
      positivity
    set m := max a b with hm
    have m1 : m < 1 := max_lt (by linarith) (by linarith)
    have le : rho p x / (2 - rho p x) ≤ m := by
      have x1 : (1 - a)⁻¹ ≤ (1 - m)⁻¹ :=
        inv_anti₀ (by linarith) (by have := le_max_left a b; linarith)
      have x2 : (1 - b)⁻¹ ≤ (1 - m)⁻¹ :=
        inv_anti₀ (by linarith) (by have := le_max_right a b; linarith)
      have c : (1 - rho p x)⁻¹ ≤ (1 + m) / (1 - m) := by
        have : (1 + m) / (1 - m) = (1 - m)⁻¹ + (1 - m)⁻¹ - 1 := by
          have : 1 - m ≠ 0 := by linarith
          field_simp
          ring
        rw [this, ← ident]
        linarith
      rw [inv_eq_one_div, div_le_div_iff₀ qr (by linarith)] at c
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine big m le ?_
    have mpos : 0 < m := lt_of_lt_of_le fpos le
    rcases le_total b a with c | c
    · have ma : m = a := max_eq_left c
      have k0 : 0 < k := by
        refine Nat.pos_of_ne_zero fun z => ?_
        rw [ma, ha, z] at mpos
        simp at mpos
      rw [ma]
      exact ones k0
    · have mb : m = b := max_eq_right c
      have l0 : 0 < l := by
        refine Nat.pos_of_ne_zero fun z => ?_
        rw [mb, hb, z] at mpos
        simp at mpos
      rw [mb]
      exact zeros l0

set_option maxHeartbeats 800000 in
-- one long case analysis on the integer nearest to the mean
/-- The comparison when both counts concentrate. -/
lemma concentrated (n16 : 16 ≤ n) (tp : t = n * p) (p0 : 0 < p) (p2 : p ≤ 1 / 2)
    (t854 : 427 / 500 ≤ t) (hx : x ∈ box n t) (hy : y ∈ box n t) (red : Reduced x)
    (S : ∑ i, x i * (1 - x i) + ∑ i, y i * (1 - y i) ≤ 1 / 10) :
    ∑ j ∈ range (n + 1), law x j ^ 2 / bin n p j
      < (∑ j ∈ range (n + 1), law x j * law y j / bin n p j) ^ 2 := by
  have n16R : (16 : ℝ) ≤ n := by exact_mod_cast n16
  have nR : (0 : ℝ) < n := by linarith
  have t0 : 0 ≤ t := by linarith
  have p1 : p < 1 := by linarith
  have thalf : t ≤ n / 2 := by
    rw [tp]
    have := mul_le_mul_of_nonneg_left p2 nR.le
    linarith
  set sx := ∑ i, x i * (1 - x i) with hsx
  set sy := ∑ i, y i * (1 - y i) with hsy
  have sx0 : 0 ≤ sx := sum_nonneg fun i _ =>
    mul_nonneg (hx.1 i).1 (sub_nonneg.mpr (hx.1 i).2)
  have sy0 : 0 ≤ sy := sum_nonneg fun i _ =>
    mul_nonneg (hy.1 i).1 (sub_nonneg.mpr (hy.1 i).2)
  set f := ⌊t⌋₊ with hf
  have ft : (f : ℝ) ≤ t := Nat.floor_le t0
  have tf : t < f + 1 := Nat.lt_floor_add_one t
  have f2 : f + 1 < n := by
    have : (f : ℝ) + 1 < n := by linarith
    exact_mod_cast this
  set θ := t - f with hθ
  have θsm : θ ≤ 3 / 50 ∨ 47 / 50 ≤ θ := by
    have a := var_ge hx.1 f
    have b := var_ge hy.1 f
    rw [hx.2, ← hθ, ← hsx] at a
    rw [hy.2, ← hθ, ← hsy] at b
    by_contra c
    push Not at c
    have : 0 ≤ (θ - 3 / 50) * (47 / 50 - θ) := mul_nonneg (by linarith [c.1]) (by linarith [c.2])
    nlinarith
  -- `j` is the integer nearest to the mean and `h` the other neighbour
  obtain ⟨j, h, jh, near, j1, jn, hn', pick⟩ : ∃ j h : ℕ, j ≠ h ∧ (t - j) ^ 2 ≤ 9 / 2500 ∧
      1 ≤ j ∧ j < n ∧ h < n ∧ ((j = f ∧ h = f + 1) ∨ (j = f + 1 ∧ h = f)) := by
    have θ0 : 0 ≤ θ := by linarith
    have θ1 : θ < 1 := by linarith
    rcases θsm with c | c
    · refine ⟨f, f + 1, by omega, ?_, ?_, by omega, f2, .inl ⟨rfl, rfl⟩⟩
      · rw [← hθ]
        nlinarith
      · have : (0 : ℝ) < f := by linarith
        exact_mod_cast this
    · refine ⟨f + 1, f, by omega, ?_, by omega, f2, by omega, .inr ⟨rfl, rfl⟩⟩
      have : t - ((f + 1 : ℕ) : ℝ) = θ - 1 := by push_cast; rw [hθ]; ring
      rw [this]
      nlinarith
  have Bp : ∀ i, i ≤ n → 0 < bin n p i := fun i hi => bin_pos p0 p1 hi
  have Bj := Bp j jn.le
  have Px : 1 - (sx + 9 / 2500) ≤ law x j := by
    have := law_ge hx.1 j
    rw [hx.2, ← hsx] at this
    linarith
  have Py : 1 - (sy + 9 / 2500) ≤ law y j := by
    have := law_ge hy.1 j
    rw [hy.2, ← hsy] at this
    linarith
  have Lx := law_nonneg hx.1
  have Ly := law_nonneg hy.1
  have both : 89 / 100 ≤ law x j * law y j := by
    have a : 0 ≤ 1 - (sx + 9 / 2500) := by linarith
    have b : 0 ≤ 1 - (sy + 9 / 2500) := by linarith
    refine le_trans ?_ (mul_le_mul Px Py b (Lx j))
    nlinarith [mul_nonneg (show 0 ≤ sx + 9 / 2500 by linarith)
      (show 0 ≤ sy + 9 / 2500 by linarith)]
  have total : ∑ i ∈ range (n + 1), law x i = 1 := by
    have := sum_law x
    rwa [Fintype.card_fin] at this
  have Ph : law x h ≤ 11 / 100 := by
    have two : law x j + law x h ≤ 1 := by
      rw [← total, ← sum_pair (f := law x) jh]
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => Lx i
      rw [mem_insert, mem_singleton] at hi
      rw [mem_range]
      omega
    linarith
  have half : bin n p j ≤ 2 * bin n p h := by
    have q0 : 0 < 1 - p := by linarith
    have jR : (1 : ℝ) ≤ j := by exact_mod_cast j1
    have jnR : (j : ℝ) + 1 ≤ n := by exact_mod_cast jn
    rcases pick with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have bs := bin_succ (n := n) (i := j) p jn
      rw [show j + 1 = h by omega, Nat.cast_sub jn.le] at bs
      have pj : (j : ℝ) ≤ n * p := by
        rw [← tp, e1]
        exact ft
      have c : ((j : ℝ) + 1) * (1 - p) ≤ 2 * ((n - j) * p) := by
        have : (j : ℝ) / n ≤ p := by
          rw [div_le_iff₀ nR]
          linarith
        have m := mul_le_mul_of_nonneg_right this
          (show 0 ≤ 2 * (n : ℝ) - j + 1 by linarith)
        have z : (j : ℝ) + 1 ≤ j / n * (2 * n - j + 1) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ nR]
          nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - j by linarith)
            (show 0 ≤ (j : ℝ) - 1 by linarith)]
        nlinarith only [m, z]
      have pos : 0 < ((j : ℝ) + 1) * (1 - p) := mul_pos (by linarith) q0
      refine le_of_mul_le_mul_right ?_ pos
      calc bin n p j * (((j : ℝ) + 1) * (1 - p))
          ≤ bin n p j * (2 * ((n - j) * p)) := mul_le_mul_of_nonneg_left c Bj.le
        _ = 2 * bin n p h * (((j : ℝ) + 1) * (1 - p)) := by linear_combination -2 * bs
    · have bs := bin_succ (n := n) (i := h) p hn'
      rw [show h + 1 = j by omega, Nat.cast_sub hn'.le] at bs
      have hj : (h : ℝ) + 1 = j := by exact_mod_cast (show h + 1 = j by omega)
      have pj : (n : ℝ) * p ≤ j := by
        rw [← tp, e1]
        push_cast
        exact tf.le
      rw [hj] at bs
      have c : ((n : ℝ) - h) * p ≤ 2 * (j * (1 - p)) := by
        have e : (h : ℝ) = j - 1 := by linarith
        have : p ≤ j / n := by
          rw [le_div_iff₀ nR]
          linarith
        have m := mul_le_mul_of_nonneg_right this
          (show 0 ≤ (n : ℝ) + j + 1 by linarith)
        have z : (j : ℝ) / n * (n + j + 1) ≤ 2 * j := by
          rw [div_mul_eq_mul_div, div_le_iff₀ nR]
          nlinarith only [mul_nonneg (show 0 ≤ (j : ℝ) by linarith)
            (show 0 ≤ (n : ℝ) - j - 1 by linarith)]
        rw [e]
        nlinarith only [m, z]
      have pos : 0 < (j : ℝ) * (1 - p) := mul_pos (by linarith) q0
      refine le_of_mul_le_mul_right ?_ pos
      calc bin n p j * (j * (1 - p)) = bin n p h * ((n - h) * p) := bs
        _ ≤ bin n p h * (2 * (j * (1 - p))) := mul_le_mul_of_nonneg_left c (Bp h hn'.le).le
        _ = 2 * bin n p h * (j * (1 - p)) := by ring
  set R := (bin n p j)⁻¹ with hR
  have R0 : 0 < R := inv_pos.mpr Bj
  have atj : law x j ≤ R * bin n p j := by
    rw [hR, inv_mul_cancel₀ Bj.ne']
    calc law x j ≤ ∑ i ∈ range (n + 1), law x i :=
          single_le_sum (fun i _ => Lx i) (mem_range.mpr (by omega))
      _ = 1 := total
  have ath : law x h ≤ R * bin n p h := by
    refine Ph.trans ?_
    rw [hR, inv_mul_eq_div, le_div_iff₀ Bj]
    have := (Bp h hn'.le).le
    linarith
  obtain ⟨k, l, r, q, sh⟩ := exists_shape hx.1 red
  have all : ∀ i, i ≤ n → law x i ≤ R * bin n p i := by
    intro i hi
    have low : law x f ≤ R * bin n p f := by
      rcases pick with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1]; exact atj
      · rw [← e2]; exact ath
    have high : law x (f + 1) ≤ R * bin n p (f + 1) := by
      rcases pick with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e2]; exact ath
      · rw [← e1]; exact atj
    exact ratio_le sh hx.1 hx.2 tp p0 p1 ft tf (by omega) low high hi
  have Nle : ∑ i ∈ range (n + 1), law x i ^ 2 / bin n p i ≤ R := by
    calc ∑ i ∈ range (n + 1), law x i ^ 2 / bin n p i
        ≤ ∑ i ∈ range (n + 1), R * law x i := by
          refine sum_le_sum fun i hi => ?_
          have le : i ≤ n := by have := mem_range.mp hi; omega
          rw [div_le_iff₀ (Bp i le), pow_two]
          exact (mul_le_mul_of_nonneg_right (all i le) (Lx i)).trans_eq (by ring)
      _ = R := by rw [← mul_sum, total, mul_one]
  have Mge : 89 / 100 * R ≤ ∑ i ∈ range (n + 1), law x i * law y i / bin n p i := by
    refine le_trans ?_ (single_le_sum (f := fun i => law x i * law y i / bin n p i)
      (fun i hi => ?_) (mem_range.mpr (show j < n + 1 by omega)))
    · rw [hR, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right both Bj.le
    · have le : i ≤ n := by have := mem_range.mp hi; omega
      exact div_nonneg (mul_nonneg (Lx i) (Ly i)) (Bp i le).le
  have Bsmall : bin n p j ≤ 1 / 2 := by
    have pk := peak n16 t854 tp p2 jn.le
    have V : 4 / 5 ≤ (n : ℝ) * p * (1 - p) := by
      have e : (n : ℝ) * p * (1 - p) = t * (1 - p) := by rw [tp]
      have pl : 1 - p ≥ 1 / 2 := by linarith
      rcases le_or_gt t 8 with c | c
      · have : p ≤ t / 16 := by
          have := mul_le_mul_of_nonneg_right n16R p0.le
          linarith
        rw [e]
        have m := mul_le_mul_of_nonneg_left (show 1 - t / 16 ≤ 1 - p by linarith) t0
        have z : 0 ≤ (t - 427 / 500) * (16 - t - 427 / 500) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith only [m, z]
      · rw [e]
        have := mul_le_mul c.le pl (by norm_num) t0
        linarith
    have root : 22 / 10 ≤ √(2 * π * (n * p * (1 - p))) := by
      refine le_sqrt_of_sq_le ?_
      have := pi_gt_d4
      have := mul_le_mul this.le V (by norm_num) pi_pos.le
      nlinarith
    have := mul_le_mul_of_nonneg_left root Bj.le
    linarith
  have R2 : 2 ≤ R := by
    rw [hR, le_inv_comm₀ (by norm_num) Bj]
    linarith
  have sq := pow_le_pow_left₀ (by positivity) Mge 2
  refine lt_of_le_of_lt Nle (lt_of_lt_of_le ?_ sq)
  nlinarith

/-! ## The comparison on reduced vectors -/

/-- `(exp (h(w²)) - 1) / w⁴` for the entropy bound `h`. -/
noncomputable def psi (w : ℝ) : ℝ := (exp (15 * w ^ 2 / (16 * (2 - w))) - 1) / w ^ 4

lemma psi_anti {w w0 : ℝ} (w_pos : 0 < w) (ww : w ≤ w0) (w0le : w0 ≤ 855 / 1000) :
    psi w0 ≤ psi w := by
  have d : ∀ z ∈ Set.Icc w w0, HasDerivAt psi
      ((exp (15 * z ^ 2 / (16 * (2 - z))) * (15 * z * (4 - z) / (16 * (2 - z) ^ 2)) * z ^ 4
        - (exp (15 * z ^ 2 / (16 * (2 - z))) - 1) * (4 * z ^ 3)) / (z ^ 4) ^ 2) z := by
    intro z hz
    have z0 : 0 < z := lt_of_lt_of_le w_pos hz.1
    have z2 : 0 < 2 - z := by linarith [hz.2]
    have H : HasDerivAt (fun y : ℝ => 15 * y ^ 2 / (16 * (2 - y)))
        (15 * z * (4 - z) / (16 * (2 - z) ^ 2)) z := by
      have a := (hasDerivAt_pow 2 z).const_mul 15
      have b := ((hasDerivAt_id z).const_sub 2).const_mul 16
      refine (a.div b (by simp only [id]; positivity)).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    have := (H.exp.sub_const 1).div (hasDerivAt_pow 4 z) (pow_ne_zero _ z0.ne')
    refine this.congr_deriv ?_
    push_cast
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc w w0)
    (fun z hz => (d z hz).continuousAt.continuousWithinAt)
    (f' := fun z => (exp (15 * z ^ 2 / (16 * (2 - z))) * (15 * z * (4 - z) / (16 * (2 - z) ^ 2))
        * z ^ 4 - (exp (15 * z ^ 2 / (16 * (2 - z))) - 1) * (4 * z ^ 3)) / (z ^ 4) ^ 2)
    (fun z hz => (d z (interior_subset hz)).hasDerivWithinAt) (fun z hz => ?_)
    (Set.left_mem_Icc.mpr ww) (Set.right_mem_Icc.mpr ww) ww
  have hz' := interior_subset hz
  have z0 : 0 < z := lt_of_lt_of_le w_pos hz'.1
  have z2 : 0 < 2 - z := by linarith [hz'.2]
  have z1 : z ≤ 855 / 1000 := hz'.2.trans w0le
  set H := 15 * z ^ 2 / (16 * (2 - z)) with hH
  have H0 : 0 ≤ H := by positivity
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have low : H - H ^ 2 / 2 ≤ 1 - exp (-H) := by
    have a := quadratic_le_exp_of_nonneg H0
    have b : exp (-H) ≤ 1 - H + H ^ 2 / 2 := by
      have p : 0 < 1 - H + H ^ 2 / 2 := by nlinarith [sq_nonneg (H - 1)]
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      have := mul_le_mul_of_nonneg_left a p.le
      nlinarith [sq_nonneg (H ^ 2)]
    linarith
  have key : H * ((4 - z) / (2 - z)) ≤ 4 * (H - H ^ 2 / 2) := by
    have c : (4 - z) / (2 - z) ≤ 4 - 2 * H := by
      have e : H * (2 - z) = 15 * z ^ 2 / 16 := by
        rw [hH]
        field_simp
      rw [div_le_iff₀ z2]
      have : 0 ≤ 4 - 3 * z - 15 * z ^ 2 / 8 := by nlinarith
      nlinarith only [e, this]
    have := mul_le_mul_of_nonneg_left c H0
    linarith
  have zH : z * (15 * z * (4 - z) / (16 * (2 - z) ^ 2)) = H * ((4 - z) / (2 - z)) := by
    rw [hH]
    field_simp
  have main : z * (15 * z * (4 - z) / (16 * (2 - z) ^ 2)) ≤ 4 * (1 - exp (-H)) := by
    rw [zH]
    linarith
  have mul := mul_le_mul_of_nonneg_left main (exp_pos H).le
  have e : exp H * (4 * (1 - exp (-H))) = 4 * (exp H - 1) := by
    rw [exp_neg]
    have := (exp_pos H).ne'
    field_simp
  rw [e] at mul
  have := mul_le_mul_of_nonneg_right mul (pow_nonneg z0.le 3)
  nlinarith only [this]

/-- Strict comparison when both vectors are reduced and neither is flat. -/
lemma core (cut : CutBound n) (n16 : 16 ≤ n) (tp : t = n * p) (p0 : 0 < p) (p2 : p ≤ 1 / 2)
    (hx : x ∈ box n t) (hy : y ∈ box n t) (rx : Reduced x) (ry : Reduced y)
    (nx : ∃ i, x i ≠ p) (ny : ∃ i, y i ≠ p) : Nv t x y < Mv t x y ^ 2 := by
  have n16R : (16 : ℝ) ≤ n := by exact_mod_cast n16
  have nR : (0 : ℝ) < n := by linarith
  have n0 := nR.ne'
  have p1 : p < 1 := by linarith
  have q0 : 0 < 1 - p := by linarith
  have t0 : 0 < t := by rw [tp]; positivity
  have tn : t < n := by
    rw [tp]
    exact mul_lt_of_lt_one_right nR p1
  set V := (n : ℝ) * p * (1 - p) with hV
  have V0 : 0 < V := by positivity
  have bounds : ∀ z : Fin n → ℝ, z ∈ box n t → (∃ i, z i ≠ p) → 0 < rho p z ∧ rho p z ≤ 1 := by
    intro z hz ne
    refine ⟨div_pos (dev_pos ne) V0, ?_⟩
    rw [rho, div_le_one V0]
    have : ∑ i, z i * (1 - z i) = V - ∑ i, (z i - p) ^ 2 := var_sum hz.2 tp
    have : 0 ≤ ∑ i, z i * (1 - z i) := sum_nonneg fun i _ =>
      mul_nonneg (hz.1 i).1 (sub_nonneg.mpr (hz.1 i).2)
    linarith
  obtain ⟨rx0, rx1⟩ := bounds x hx nx
  obtain ⟨ry0, ry1⟩ := bounds y hy ny
  have Dx := dev_pos nx
  set Q := rho p x * rho p y with hQ
  have Q0 : 0 < Q := mul_pos rx0 ry0
  have Q1 : Q ≤ 1 := (mul_le_mul rx1 ry1 ry0.le zero_le_one).trans_eq (one_mul 1)
  set w := √Q with hw
  have w0 : 0 < w := sqrt_pos.mpr Q0
  have w2 : w ^ 2 = Q := sq_sqrt Q0.le
  have w1 : w ≤ 1 := by
    rw [hw, sqrt_le_one]
    exact Q1
  -- the centred vector of squared length `n`
  set c : ℝ := √(n / (∑ i, (x i - p) ^ 2)) with hc
  have c2 : c ^ 2 = n / (∑ i, (x i - p) ^ 2) := sq_sqrt (div_nonneg nR.le Dx.le)
  set z : Fin n → ℝ := fun i => (x i - p) * c with hz
  have zs : z ∈ sphere n := by
    constructor
    · simp only [hz]
      rw [← sum_mul, sum_dev hx.2 tp, zero_mul]
    · simp only [hz, mul_pow]
      rw [← sum_mul, c2, mul_div_cancel₀ _ Dx.ne']
  have Neq : Nv t x y = gram z Q := by
    rw [Nv_eq n0 tp p0.ne' q0.ne' hy.2]
    unfold gram
    congr 1
    refine sum_congr rfl fun σ _ => prod_congr rfl fun i _ => ?_
    have e : Q * z i * z (σ i) = cy n p y * (x i - p) * (x (σ i) - p) := by
      have : Q * c ^ 2 = cy n p y := by
        rw [c2, hQ, rho, rho, cy, ← hV]
        have := Dx.ne'
        have := V0.ne'
        field_simp
      rw [← this]
      simp only [hz]
      ring
    rw [e]
  set M := Mv t x y with hM
  have M0 : 0 ≤ M := Mv_nonneg t0.le tn.le hx hy
  -- the entropy estimate, applied to the rows and to the columns
  have Mt : Mv t y x = M := by
    have : mat t y x = (mat t x y)ᵀ := by
      ext i j
      rw [transpose_apply]
      unfold mat
      ring
    rw [hM, Mv, Mv, this, permanent_transpose]
  have ex := entropy cut n16 tp p0 p2 hx hy rx nx
  have ey := entropy cut n16 tp p0 p2 hy hx ry ny
  rw [Mt] at ey
  rw [← hM] at ex
  set h : ℝ := 15 * w ^ 2 / (16 * (2 - w)) with hh
  have h0 : 0 < h := by
    have : 0 < 2 - w := by linarith
    positivity
  have ent : h ≤ 2 * log M := by
    have nf : (15 : ℝ) / 16 ≤ 1 - 1 / n := by
      have : 1 / (n : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) n16R
      linarith
    have step : ∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → a * b = Q → b ≤ a →
        (1 - 1 / (n : ℝ)) * (b * (a / (2 - a))) ≤ 2 * log M → h ≤ 2 * log M := by
      intro a b a0 a1 b0 ab ba le
      have wa : w ≤ a := by
        rw [hw, sqrt_le_left a0.le, ← ab, pow_two]
        exact mul_le_mul_of_nonneg_left ba a0.le
      have d1 : 0 < 2 - a := by linarith
      have d2 : 0 < 2 - w := by linarith
      have e : b * (a / (2 - a)) = Q / (2 - a) := by
        rw [← ab]
        ring
      have mono : Q / (2 - w) ≤ Q / (2 - a) :=
        div_le_div_of_nonneg_left Q0.le d1 (by linarith)
      have e2 : h = 15 / 16 * (Q / (2 - w)) := by
        rw [hh, w2]
        field_simp
      rw [e2]
      refine le_trans (mul_le_mul nf mono (div_nonneg Q0.le d2.le) (le_trans (by norm_num) nf)) ?_
      rwa [e] at le
    rcases le_total (rho p y) (rho p x) with c' | c'
    · exact step _ _ rx0 rx1 ry0 hQ.symm c' ex
    · exact step _ _ ry0 ry1 rx0 (by rw [hQ, mul_comm]) c' ey
  have Mpos : 0 < M := by
    refine lt_of_le_of_ne M0 fun e => ?_
    rw [← e, log_zero] at ent
    linarith
  have expM : exp h ≤ M ^ 2 := by
    have : M ^ 2 = exp (2 * log M) := by
      rw [two_mul, exp_add, exp_log Mpos, pow_two]
    rw [this]
    exact exp_le_exp.mpr ent
  rcases le_or_gt Q (73 / 100) with small | large
  · -- small second singular value
    rw [Neq]
    set q : ℝ := 73 / 100 with hq
    have q1 : q < 1 := by norm_num [hq]
    have qp : 0 < q := by norm_num [hq]
    have gq := gram_bound n16 zs qp.le q1
    have scale : gram z Q - 1 ≤ (Q / q) ^ 2 * (gram z q - 1) := by
      have e1 : esym z 1 = 0 := by
        have : esym z 1 = ∑ i, z i := by simp [esym, powersetCard_one]
        rw [this, zs.1]
      have split : ∀ R : ℝ, gram z R - 1
          = ∑ j ∈ range n, esym z (j + 1) ^ 2 * R ^ (j + 1) / n.choose (j + 1) := by
        intro R
        rw [gram_eq, Fintype.card_fin, sum_range_succ']
        have : esym z 0 = 1 := by simp [esym]
        rw [this, Nat.choose_zero_right]
        simp
      rw [split, split, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rcases Nat.eq_zero_or_pos j with j0 | j0
      · rw [j0, zero_add, e1]
        simp
      have le : Q ^ (j + 1) ≤ (Q / q) ^ 2 * q ^ (j + 1) := by
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        have a : Q ^ m ≤ q ^ m := pow_le_pow_left₀ Q0.le small m
        have b := mul_le_mul_of_nonneg_left a (pow_nonneg Q0.le 2)
        have e : (Q / q) ^ 2 * q ^ (m + 1 + 1) = Q ^ 2 * q ^ m := by
          rw [div_pow, pow_add, pow_add]
          have := qp.ne'
          field_simp
        have e' : Q ^ (m + 1 + 1) = Q ^ 2 * Q ^ m := by
          rw [← pow_add]
          congr 1
          omega
        rw [e, e']
        exact b
      have C0 : (0 : ℝ) ≤ n.choose (j + 1) := Nat.cast_nonneg _
      calc esym z (j + 1) ^ 2 * Q ^ (j + 1) / n.choose (j + 1)
          ≤ esym z (j + 1) ^ 2 * ((Q / q) ^ 2 * q ^ (j + 1)) / n.choose (j + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (sq_nonneg _)) C0
        _ = (Q / q) ^ 2 * (esym z (j + 1) ^ 2 * q ^ (j + 1) / n.choose (j + 1)) := by ring
    set w' := √q with hw'
    have w'2 : w' ^ 2 = q := sq_sqrt qp.le
    have w'lo : 8544 / 10000 ≤ w' := le_sqrt_of_sq_le (by norm_num [hq])
    have w'hi : w' ≤ 855 / 1000 := by
      rw [hw', sqrt_le_left (by norm_num)]
      norm_num [hq]
    set h' : ℝ := 15 * w' ^ 2 / (16 * (2 - w')) with hh'
    have big : (31 / 25) / √(1 - q ^ 2) < exp h' := by
      have a : 59739 / 100000 ≤ h' := by
        have d : 0 < 2 - w' := by linarith
        rw [hh', w'2, le_div_iff₀ (by positivity)]
        norm_num [hq]
        linarith
      have b : (1817 : ℝ) / 1000 ≤ exp h' := by
        refine le_trans ?_ (exp_le_exp.mpr a)
        refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num
      have c' : 68344 / 100000 ≤ √(1 - q ^ 2) := le_sqrt_of_sq_le (by norm_num [hq])
      refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) (by norm_num) c') ?_
      exact lt_of_lt_of_le (by norm_num) b
    have ww' : w ≤ w' := sqrt_le_sqrt small
    have anti := psi_anti w0 ww' w'hi
    unfold psi at anti
    rw [← hh, ← hh'] at anti
    have w4 : w ^ 4 = Q ^ 2 := by rw [← w2]; ring
    have w'4 : w' ^ 4 = q ^ 2 := by rw [← w'2]; ring
    rw [w4, w'4] at anti
    have Q2 : 0 < Q ^ 2 := pow_pos Q0 2
    rw [le_div_iff₀ Q2] at anti
    have e : (exp h' - 1) / q ^ 2 * Q ^ 2 = (Q / q) ^ 2 * (exp h' - 1) := by ring
    rw [e] at anti
    have rpos : 0 < (Q / q) ^ 2 := pow_pos (div_pos Q0 qp) 2
    have strict : (Q / q) ^ 2 * (gram z q - 1) < (Q / q) ^ 2 * (exp h' - 1) :=
      mul_lt_mul_of_pos_left (by linarith) rpos
    linarith
  · -- large second singular value
    have w854 : 427 / 500 < w := by
      refine lt_sqrt_of_sq_lt ?_
      exact lt_trans (by norm_num) large
    have tw : w ≤ t := by
      rcases le_or_gt t 1 with t1 | t1
      swap
      · linarith
      have le : ∀ z : Fin n → ℝ, z ∈ box n t → rho p z ≤ t := by
        intro z hz
        have sq : ∑ i, z i ^ 2 ≤ t ^ 2 := by
          have le : ∑ i, z i ^ 2 ≤ ∑ i, t * z i := by
            refine sum_le_sum fun i _ => ?_
            rw [pow_two]
            refine mul_le_mul_of_nonneg_right ?_ (hz.1 i).1
            rw [← hz.2]
            exact single_le_sum (f := z) (fun j _ => (hz.1 j).1) (mem_univ i)
          rwa [← mul_sum, hz.2, ← pow_two] at le
        rw [rho, div_le_iff₀ V0, sum_dev_sq hz.2 tp, hV]
        have e : t * (n * p * (1 - p)) = t ^ 2 * (1 - p) := by rw [tp]; ring
        have e2 : (n : ℝ) * p ^ 2 = t * p := by rw [tp]; ring
        rw [e, e2]
        have : p ≤ 1 / n := by
          rw [le_div_iff₀ nR]
          linarith
        have np : t * p = n * p ^ 2 := e2.symm
        have tt : t ^ 2 * p ≤ t * p := by
          have := mul_le_mul_of_nonneg_right t1 (mul_nonneg t0.le p0.le)
          nlinarith only [this]
        nlinarith only [sq, tt]
      have a := le x hx
      have b := le y hy
      rw [hw, sqrt_le_left t0.le, pow_two]
      exact mul_le_mul a b ry0.le t0.le
    have t854 : 427 / 500 ≤ t := le_trans w854.le tw
    have Vlow : 4 / 5 ≤ V := by
      have e : V = t * (1 - p) := by rw [hV, tp]
      have pl : 1 / 2 ≤ 1 - p := by linarith
      rcases le_or_gt t 8 with c' | c'
      · have : p ≤ t / 16 := by
          have := mul_le_mul_of_nonneg_right n16R p0.le
          linarith
        rw [e]
        have m := mul_le_mul_of_nonneg_left (show 1 - t / 16 ≤ 1 - p by linarith) t0.le
        have z' : 0 ≤ (t - 427 / 500) * (16 - t - 427 / 500) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith only [m, z']
      · rw [e]
        have := mul_le_mul c'.le pl (by norm_num) t0.le
        linarith
    set S := ∑ i, x i * (1 - x i) + ∑ i, y i * (1 - y i) with hS
    have Sv : S = V * (2 - rho p x - rho p y) := by
      rw [hS, var_sum hx.2 tp, var_sum hy.2 tp, rho, rho, ← hV]
      have := V0.ne'
      field_simp
      ring
    have Meq := Mv_eq (x := x) (y := y) n0 tp p0.ne' q0.ne'
    rw [← hM] at Meq
    rcases le_or_gt S (1 / 10) with few | many
    · have a := Nv_le (x := x) (y := y) n0 tp p0 p1 hy.1 hy.2
      have b := concentrated n16 tp p0 p2 t854 hx hy rx (hS ▸ few)
      rw [← Meq] at b
      exact lt_of_le_of_lt a b
    have amgm : 2 * w ≤ rho p x + rho p y := by
      have : w ^ 2 ≤ ((rho p x + rho p y) / 2) ^ 2 := by
        rw [w2, hQ]
        nlinarith only [sq_nonneg (rho p x - rho p y)]
      have := (sq_le_sq₀ w0.le (by linarith)).mp this
      linarith
    have SV : S ≤ V * (2 * (1 - w)) := by
      rw [Sv]
      exact mul_le_mul_of_nonneg_left (by linarith) V0.le
    have wlt : w < 1 := by
      refine lt_of_le_of_ne w1 fun e => ?_
      rw [e] at SV
      linarith
    have Qlt : Q < 1 := by
      rw [← w2]
      nlinarith only [wlt, w0]
    have gQ := gram_bound n16 zs Q0.le Qlt
    rw [Neq]
    -- the lower bound from equal counts
    have sx0 : 0 < S := lt_trans (by norm_num) many
    have M2 : V / ((103 / 100) ^ 2 * (S + 2 / 11)) ≤ M ^ 2 := by
      have ag := agree_ge hx.1 hy.1 (hx.2.trans hy.2.symm)
      rw [Fintype.card_fin, ← hS] at ag
      set Pr := ∑ j ∈ range (n + 1), law x j * law y j with hPr
      have Pr0 : 0 ≤ Pr := sum_nonneg fun j _ => mul_nonneg (law_nonneg hx.1 j) (law_nonneg hy.1 j)
      have tp' : (0 : ℝ) < 2 * π := by have := pi_pos; positivity
      have low : Pr * √(2 * π * V) ≤ 103 / 100 * M := by
        rw [Meq, hPr, sum_mul, mul_sum]
        refine sum_le_sum fun j hj => ?_
        have jn : j ≤ n := by have := mem_range.mp hj; omega
        have B := bin_pos (n := n) p0 p1 jn
        have pk := peak n16 t854 tp p2 jn
        rw [← hV] at pk
        have P := mul_nonneg (law_nonneg hx.1 j) (law_nonneg hy.1 j)
        rw [← mul_div_assoc, le_div_iff₀ B]
        have := mul_le_mul_of_nonneg_left pk P
        linarith
      have root : √(2 * π * V) = √(2 * π * (S + 2 / 11)) * √(V / (S + 2 / 11)) := by
        rw [← sqrt_mul (mul_nonneg tp'.le (by linarith))]
        congr 1
        have : S + 2 / 11 ≠ 0 := by linarith
        field_simp
      have chain : √(V / (S + 2 / 11)) ≤ 103 / 100 * M := by
        refine le_trans ?_ low
        rw [root, ← mul_assoc]
        exact le_mul_of_one_le_left (sqrt_nonneg _) ag
      have := pow_le_pow_left₀ (sqrt_nonneg _) chain 2
      rw [sq_sqrt (div_nonneg V0.le (by linarith)), mul_pow] at this
      rw [mul_comm ((103 / 100 : ℝ) ^ 2), ← div_div, div_le_iff₀ (by norm_num)]
      linarith
    refine lt_of_le_of_lt gQ (lt_of_lt_of_le ?_ M2)
    have Q2 : 0 < 1 - Q ^ 2 := by nlinarith only [Q0, Qlt]
    have w4 : Q ^ 2 = w ^ 4 := by rw [← w2]; ring
    have den : 0 < (103 / 100 : ℝ) ^ 2 * (S + 2 / 11) := by positivity
    rw [div_lt_div_iff₀ (sqrt_pos.mpr Q2) den]
    have main : (31 / 25) * (103 / 100) ^ 2 * ((S + 2 / 11) / V) < √(1 - w ^ 4) := by
      rcases le_or_gt w (15 / 16) with mid | high
      · have ratio : (S + 2 / 11) / V ≤ 2 * (1 - w) + 5 / 22 := by
          rw [div_le_iff₀ V0]
          have := mul_le_mul_of_nonneg_left Vlow (show (0 : ℝ) ≤ 5 / 22 by norm_num)
          nlinarith only [SV, this]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ratio (by norm_num)) ?_
        refine lt_sqrt_of_sq_lt ?_
        have z1 : 0 ≤ (w - 427 / 500) * (15 / 16 - w) := mul_nonneg (by linarith) (by linarith)
        nlinarith only [z1, w854, mid, mul_nonneg z1 (sq_nonneg w), mul_nonneg z1 w0.le]
      · have ratio : (S + 2 / 11) / V ≤ 2 * (1 - w) * (31 / 11) := by
          rw [div_le_iff₀ V0]
          nlinarith only [SV, many]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ratio (by norm_num)) ?_
        refine lt_sqrt_of_sq_lt ?_
        have u : 0 < 1 - w := by linarith
        have a : 4 * (1 - w) * ((31 / 25) * (103 / 100) ^ 2 * (31 / 11)) ^ 2
            < (1 + w) * (1 + w ^ 2) := by
          have s2 : (15 / 16 : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by norm_num) high.le 2
          have b : (1 + 15 / 16 : ℝ) * (1 + (15 / 16) ^ 2) ≤ (1 + w) * (1 + w ^ 2) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
          have c' : 4 * (1 - w) * ((31 / 25) * (103 / 100) ^ 2 * (31 / 11)) ^ 2
              ≤ 4 * (1 - 15 / 16) * ((31 / 25) * (103 / 100) ^ 2 * (31 / 11)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          exact lt_of_le_of_lt c' (lt_of_lt_of_le (by norm_num) b)
        have := mul_lt_mul_of_pos_left a u
        nlinarith only [this]
    rw [← w4] at main
    have := mul_lt_mul_of_pos_right main V0
    have e : (31 / 25) * (103 / 100) ^ 2 * ((S + 2 / 11) / V) * V
        = 31 / 25 * ((103 / 100) ^ 2 * (S + 2 / 11)) := by
      have := V0.ne'
      field_simp
    rw [e] at this
    linarith

end Core

/-! ## The theorem -/

section Final

variable {n : ℕ} {t p : ℝ} {x y : Fin n → ℝ}

/-- The comparison for all non-flat parameter vectors. -/
theorem param_bound (cut : CutBound n) (n16 : 16 ≤ n) (tp : t = n * p) (p0 : 0 < p)
    (p2 : p ≤ 1 / 2) (hx : x ∈ box n t) (hy : y ∈ box n t) (nx : ∃ i, x i ≠ p)
    (ny : ∃ i, y i ≠ p) : Nv t x y < Mv t x y ^ 2 := by
  have n16R : (16 : ℝ) ≤ n := by exact_mod_cast n16
  have nR : (0 : ℝ) < n := by linarith
  have n0 := nR.ne'
  have p1 : p < 1 := by linarith
  have q0 : 0 < 1 - p := by linarith
  have t0 : 0 < t := by rw [tp]; positivity
  have tn : t < n := by
    rw [tp]
    exact mul_lt_of_lt_one_right nR p1
  set f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun z => Mv t z.1 z.2 - √(gram (fun i => z.1 i - p) (cy n p z.2)) with hf
  have fc : Continuous f := by
    have a : Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) => Mv t z.1 z.2 := by
      unfold Mv
      simp only [permanent_eq]
      unfold mat
      fun_prop
    have b : Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        gram (fun i => z.1 i - p) (cy n p z.2) := by
      unfold gram cy
      fun_prop
    exact a.sub (continuous_sqrt.comp b)
  have c0 : ∀ w : Fin n → ℝ, 0 ≤ cy n p w := fun w =>
    div_nonneg (mul_nonneg nR.le (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  have cpos : ∀ w : Fin n → ℝ, w ∈ box n t → (∃ i, w i ≠ p) → 0 < cy n p w := by
    intro w hw ne
    have := dev_pos ne
    have V0 : 0 < (n : ℝ) * p * (1 - p) := by positivity
    unfold cy
    positivity
  -- at a minimum of `M - √N` with no flat side the value is positive
  have at_min : ∀ z ∈ box n t ×ˢ box n t, (∀ z' ∈ box n t ×ˢ box n t, f z ≤ f z') →
      (∃ i, z.1 i ≠ p) → (∃ i, z.2 i ≠ p) → 0 < f z := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩ min na nb
    have i0 : (0 : ℕ) < n + 1 := by omega
    have i2 : 2 < n + 1 := by omega
    set e2 : Fin (n + 1) := ⟨2, i2⟩ with he2
    have vec0 : ∀ (d : Fin n → ℝ) (c : ℝ), vec d c ⟨0, i0⟩ = 1 := by
      intro d c
      simp [vec, esym]
    have M_mid : ∀ (u u1 u2 w : Fin n → ℝ), (∀ j, law u j = (law u1 j + law u2 j) / 2) →
        Mv t u w = (Mv t u1 w + Mv t u2 w) / 2 := by
      intro u u1 u2 w h
      rw [Mv_eq n0 tp p0.ne' q0.ne', Mv_eq n0 tp p0.ne' q0.ne', Mv_eq n0 tp p0.ne' q0.ne',
        ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [h]
      ring
    have M_symm : ∀ u w : Fin n → ℝ, Mv t u w = Mv t w u := by
      intro u w
      rw [Mv_eq n0 tp p0.ne' q0.ne', Mv_eq n0 tp p0.ne' q0.ne']
      exact sum_congr rfl fun j _ => by rw [mul_comm]
    have ra : Reduced a := by
      by_contra nr
      obtain ⟨a1, a2, h1, h2, lw, es, ne2, _, _⟩ := move ha nr p
      have m1 := min (a1, b) ⟨h1, hb⟩
      have m2 := min (a2, b) ⟨h2, hb⟩
      have cb := cpos b hb nb
      have strict := norm_mid (g1 := vec (fun i => a1 i - p) (cy n p b))
        (g2 := vec (fun i => a2 i - p) (cy n p b)) (g := vec (fun i => a i - p) (cy n p b))
        (i0 := ⟨0, i0⟩) (i2 := e2) (fun j => le_of_eq (by
          congr 1
          unfold vec
          rw [es]
          ring)) (vec0 _ _) (vec0 _ _) (fun c => ne2 (by
          unfold vec at c
          simp only [he2] at c
          have s : 0 < √(cy n p b) ^ 2 := by rw [sq_sqrt cb.le]; exact cb
          have d : 0 < √(n.choose 2) := by
            have := Nat.choose_pos (show 2 ≤ n by omega)
            exact sqrt_pos.mpr (by exact_mod_cast this)
          rw [div_left_inj' d.ne'] at c
          exact mul_right_cancel₀ s.ne' c))
      rw [← sqrt_gram _ (c0 b), ← sqrt_gram _ (c0 b), ← sqrt_gram _ (c0 b)] at strict
      have mm := M_mid a a1 a2 b lw
      simp only [hf] at m1 m2
      linarith
    have rb : Reduced b := by
      by_contra nr
      obtain ⟨b1, b2, h1, h2, lw, _, _, sq, ne⟩ := move hb nr p
      have m1 := min (a, b1) ⟨ha, h1⟩
      have m2 := min (a, b2) ⟨ha, h2⟩
      set d : Fin n → ℝ := fun i => a i - p with hd
      have cm : cy n p b = (cy n p b1 + cy n p b2) / 2 := by
        unfold cy
        rw [sq]
        ring
      have cne : cy n p b1 ≠ cy n p b2 := by
        intro c
        unfold cy at c
        have V0 : 0 < (n : ℝ) * p * (1 - p) := by positivity
        rw [div_left_inj' (pow_ne_zero 2 V0.ne')] at c
        exact ne (mul_left_cancel₀ n0 c)
      have e1 : esym d 1 = 0 := by
        have : esym d 1 = ∑ i, d i := by simp [esym, powersetCard_one]
        rw [this, hd]
        exact sum_dev ha.2 tp
      have e2ne : esym d 2 ≠ 0 := by
        have D := dev_pos na
        have s := sum_sq_eq (univ.val.map d)
        rw [Multiset.map_map, ← esym_eq] at s
        have z : ∑ i, d i = 0 := sum_dev ha.2 tp
        change ∑ i, d i ^ 2 = (∑ i, d i) ^ 2 - 2 * esym d 2 at s
        rw [z] at s
        intro c
        rw [c] at s
        have : ∑ i, d i ^ 2 = 0 := by rw [s]; ring
        exact D.ne' this
      have strict := norm_mid (g1 := vec d (cy n p b1)) (g2 := vec d (cy n p b2))
        (g := vec d (cy n p b)) (i0 := ⟨0, i0⟩) (i2 := e2) (fun j => by
          unfold vec
          set s1 := cy n p b1 with hs1
          set s2 := cy n p b2 with hs2
          have z1 : 0 ≤ s1 := c0 b1
          have z2 : 0 ≤ s2 := c0 b2
          rcases eq_or_ne (j : ℕ) 1 with j1 | j1
          · rw [j1, e1]
            simp
          have cvx : √(cy n p b) ^ (j : ℕ) ≤ (√s1 ^ (j : ℕ) + √s2 ^ (j : ℕ)) / 2 := by
            rcases Nat.eq_zero_or_pos (j : ℕ) with j0 | j0
            · rw [j0]
              norm_num
            have j2 : (1 : ℝ) ≤ (j : ℕ) / 2 := by
              have : (2 : ℝ) ≤ (j : ℕ) := by exact_mod_cast (show 2 ≤ (j : ℕ) by omega)
              linarith
            have pw : ∀ s : ℝ, 0 ≤ s → √s ^ (j : ℕ) = s ^ (((j : ℕ) : ℝ) / 2) := by
              intro s s0
              rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul s0]
              congr 1
              ring
            have := (convexOn_rpow j2).2 (Set.mem_Ici.mpr z1) (Set.mem_Ici.mpr z2)
              (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
            simp only [smul_eq_mul] at this
            rw [pw _ (c0 b), pw _ z1, pw _ z2, cm,
              show (s1 + s2) / 2 = 1 / 2 * s1 + 1 / 2 * s2 by ring]
            linarith
          have D : 0 ≤ √(n.choose j) := sqrt_nonneg _
          have e : (esym d j * √s1 ^ (j : ℕ) / √(n.choose j)
              + esym d j * √s2 ^ (j : ℕ) / √(n.choose j)) / 2
              = esym d j * ((√s1 ^ (j : ℕ) + √s2 ^ (j : ℕ)) / 2) / √(n.choose j) := by ring
          rw [e, abs_div, abs_div, abs_mul, abs_mul,
            abs_of_nonneg (pow_nonneg (sqrt_nonneg (cy n p b)) _),
            abs_of_nonneg (show 0 ≤ (√s1 ^ (j : ℕ) + √s2 ^ (j : ℕ)) / 2 by positivity)]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left cvx (abs_nonneg _)) (abs_nonneg _))
        (vec0 _ _) (vec0 _ _) (fun c => cne (by
          unfold vec at c
          simp only [he2] at c
          rw [sq_sqrt (c0 b1), sq_sqrt (c0 b2)] at c
          have dd : 0 < √(n.choose 2) := by
            have := Nat.choose_pos (show 2 ≤ n by omega)
            exact sqrt_pos.mpr (by exact_mod_cast this)
          rw [div_left_inj' dd.ne'] at c
          exact mul_left_cancel₀ e2ne c))
      rw [← sqrt_gram _ (c0 b1), ← sqrt_gram _ (c0 b2), ← sqrt_gram _ (c0 b)] at strict
      have mm := M_mid b b1 b2 a lw
      rw [M_symm b, M_symm b1, M_symm b2] at mm
      simp only [hf] at m1 m2
      rw [← hd] at m1 m2
      linarith
    have c := core cut n16 tp p0 p2 ha hb ra rb na nb
    rw [Nv_eq n0 tp p0.ne' q0.ne' hb.2] at c
    have M0 := Mv_nonneg t0.le tn.le ha hb
    simp only [hf]
    have : √(gram (fun i => a i - p) (cy n p b)) < Mv t a b := by
      have := sqrt_lt_sqrt ?_ c
      · rwa [sqrt_sq M0] at this
      rw [gram_eq]
      refine sum_nonneg fun j _ => div_nonneg (mul_nonneg (sq_nonneg _)
        (pow_nonneg (c0 b) _)) (Nat.cast_nonneg _)
    linarith
  have flat : ∀ z ∈ box n t ×ˢ box n t, ¬((∃ i, z.1 i ≠ p) ∧ ∃ i, z.2 i ≠ p) → f z = 0 := by
    rintro ⟨a, b⟩ _ h
    have side : (∀ i, a i = p) ∨ ∀ i, b i = p := by
      by_cases ha : ∃ i, a i ≠ p
      · right
        intro i
        by_contra c
        exact h ⟨ha, i, c⟩
      · left
        intro i
        by_contra c
        exact ha ⟨i, c⟩
    have M1 : Mv t a b = 1 := by
      refine Mv_flat n0 fun i j => ?_
      rw [mat_eq n0 tp p0.ne' q0.ne']
      rcases side with s | s
      · rw [s i, sub_self, zero_mul, zero_div, add_zero]
      · rw [s j, sub_self, mul_zero, zero_div, add_zero]
    have G1 : gram (fun i => a i - p) (cy n p b) = 1 := by
      rcases side with s | s
      · have : (fun i => a i - p) = fun _ : Fin n => (0 : ℝ) := by
          funext i
          rw [s i, sub_self]
        rw [this, gram_const]
      · have : cy n p b = 0 := by
          unfold cy
          simp [s]
        rw [this, gram_c0]
    simp only [hf]
    rw [M1, G1, sqrt_one, sub_self]
  have Kc : IsCompact (box n t ×ˢ box n t) := isCompact_box.prod isCompact_box
  obtain ⟨z0, hz0, min0⟩ := Kc.exists_isMinOn ⟨(x, y), hx, hy⟩ fc.continuousOn
  have low : 0 ≤ f z0 := by
    by_cases h : (∃ i, z0.1 i ≠ p) ∧ ∃ i, z0.2 i ≠ p
    · exact (at_min z0 hz0 (fun z' hz' => min0 hz') h.1 h.2).le
    · exact (flat z0 hz0 h).ge
  have pos : 0 < f (x, y) := by
    by_contra c
    push Not at c
    have mem : (x, y) ∈ box n t ×ˢ box n t := ⟨hx, hy⟩
    have isMin : ∀ z' ∈ box n t ×ˢ box n t, f (x, y) ≤ f z' := fun z' hz' =>
      c.trans (low.trans (min0 hz'))
    exact absurd (at_min _ mem isMin nx ny) (not_lt.mpr c)
  rw [Nv_eq n0 tp p0.ne' q0.ne' hy.2]
  simp only [hf] at pos
  have M0 := Mv_nonneg t0.le tn.le hx hy
  exact (sqrt_lt' (lt_of_le_of_lt (sqrt_nonneg _) (by linarith))).mp (by linarith)

/-- A non-flat doubly stochastic matrix of rank at most two has two-point rows. -/
lemma exists_param {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n))
    (rk : A.rank ≤ 2) (ne : A ≠ Matrix.of fun _ _ => (1 : ℝ) / n) :
    ∃ (t : ℝ) (x y : Fin n → ℝ), 0 < t ∧ t ≤ n / 2 ∧ x ∈ box n t ∧ y ∈ box n t ∧
      (∃ i, x i ≠ t / n) ∧ mat t x y = A := by
  obtain ⟨nn, rows, cols⟩ := mem_doublyStochastic_iff_sum.mp hA
  have two : ∃ a b, A a ≠ A b := by
    by_contra c
    push Not at c
    refine ne (Matrix.ext fun i j => ?_)
    have n0 : (n : ℝ) ≠ 0 := by
      have : 0 < n := Fin.pos i
      positivity
    have : ∑ k, A k j = n * A i j := by
      rw [sum_congr rfl fun k _ => by rw [c k i], sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [cols] at this
    rw [of_apply, eq_div_iff n0, this, mul_comm]
  obtain ⟨a, b, ab⟩ := two
  -- every row is an affine combination of two different rows
  have li : LinearIndependent ℝ ![A a, A b] := by
    refine LinearIndependent.pair_iff.mpr fun c d h => ?_
    have s := congrArg (fun v : Fin n → ℝ => ∑ j, v j) h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sum_const_zero] at s
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, rows, rows, mul_one, mul_one] at s
    have dc : d = -c := by linarith
    rw [dc, neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_eq_zero] at h
    rcases h with h | h
    · exact ⟨h, by rw [dc, h, neg_zero]⟩
    · exact absurd (sub_eq_zero.mp h) ab
  have span : ∀ i, A i ∈ Submodule.span ℝ (Set.range ![A a, A b]) := by
    have le : Submodule.span ℝ (Set.range ![A a, A b]) ≤ Submodule.span ℝ (Set.range A.row) := by
      refine Submodule.span_mono ?_
      rintro v ⟨k, rfl⟩
      fin_cases k
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
    have eq := Submodule.eq_of_le_of_finrank_le le (by
      rw [← A.rank_eq_finrank_span_row, finrank_span_eq_card li, Fintype.card_fin]
      exact rk)
    intro i
    rw [eq]
    exact Submodule.subset_span ⟨i, rfl⟩
  have comb : ∀ i, ∃ α : ℝ, ∀ j, A i j = A b j + α * (A a j - A b j) := by
    intro i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (span i)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have s := congrArg (fun v : Fin n → ℝ => ∑ j, v j) hc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at s
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, rows, rows, rows, mul_one, mul_one] at s
    refine ⟨c 0, fun j => ?_⟩
    have := congrFun hc j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, show c 1 = 1 - c 0 by linarith]
    ring
  choose α hα using comb
  have ne' : (univ : Finset (Fin n)).Nonempty := ⟨a, mem_univ a⟩
  obtain ⟨i0, _, lo⟩ := exists_min_image univ α ne'
  obtain ⟨i1, _, hi⟩ := exists_max_image univ α ne'
  have gap : α i0 < α i1 := by
    refine lt_of_le_of_ne (lo i1 (mem_univ _)) fun e => ab (funext fun j => ?_)
    have : α a = α b := by
      have c : ∀ i, α i = α i0 := fun i =>
        le_antisymm (e ▸ hi i (mem_univ _)) (lo i (mem_univ _))
      rw [c a, c b]
    linear_combination hα a j - hα b j + (A a j - A b j) * this
  set x : Fin n → ℝ := fun i => (α i - α i0) / (α i1 - α i0) with hx
  have g : 0 < α i1 - α i0 := sub_pos.mpr gap
  have x0 : ∀ i, 0 ≤ x i := fun i => div_nonneg (sub_nonneg.mpr (lo i (mem_univ _))) g.le
  have x1 : ∀ i, x i ≤ 1 := fun i => by
    simp only [hx]
    rw [div_le_one g]
    linarith [hi i (mem_univ _)]
  have xa : x i1 = 1 := div_self g.ne'
  have xb : x i0 = 0 := by simp [hx]
  have line : ∀ i j, A i j = x i * A i1 j + (1 - x i) * A i0 j := by
    intro i j
    have e : x i * (α i1 - α i0) = α i - α i0 := div_mul_cancel₀ _ g.ne'
    rw [hα i j, hα i1 j, hα i0 j]
    linear_combination (-(A a j - A b j)) * e
  set t := ∑ i, x i with ht
  have t0 : 0 < t := sum_pos' (fun i _ => x0 i) ⟨i1, mem_univ _, by rw [xa]; exact one_pos⟩
  have tn : t < n := by
    have : ∑ i, x i < ∑ _i : Fin n, (1 : ℝ) :=
      sum_lt_sum (fun i _ => x1 i) ⟨i0, mem_univ _, by rw [xb]; exact one_pos⟩
    simpa using this
  set y : Fin n → ℝ := fun j => t * A i1 j with hy
  have col : ∀ j, y j + (n - t) * A i0 j = 1 := by
    intro j
    rw [← cols j, sum_congr rfl fun i _ => line i j, sum_add_distrib, ← sum_mul, ← sum_mul,
      sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have ybox : y ∈ box n t := by
    refine ⟨fun j => ⟨mul_nonneg t0.le (nn _ _), ?_⟩, ?_⟩
    · have := mul_nonneg (sub_nonneg.mpr tn.le) (nn i0 j)
      linarith [col j]
    · simp only [hy]
      rw [← mul_sum, rows, mul_one]
  have xbox : x ∈ box n t := ⟨fun i => ⟨x0 i, x1 i⟩, rfl⟩
  have m : mat t x y = A := by
    ext i j
    have u : y j / t = A i1 j := by
      simp only [hy]
      exact mul_div_cancel_left₀ _ t0.ne'
    have v : (1 - y j) / (n - t) = A i0 j := by
      rw [div_eq_iff (sub_pos.mpr tn).ne']
      linarith [col j]
    rw [mat, u, v, ← line]
  rcases le_or_gt t (n / 2) with half | half
  · refine ⟨t, x, y, t0, half, xbox, ybox, ?_, m⟩
    by_contra c
    push Not at c
    have u := c i1
    have v := c i0
    rw [xa] at u
    rw [xb, ← u] at v
    exact zero_ne_one v
  · have flip : ∀ z : Fin n → ℝ, z ∈ box n t → (fun i => 1 - z i) ∈ box n (n - t) := by
      intro z hz
      refine ⟨fun i => ⟨sub_nonneg.mpr (hz.1 i).2, sub_le_self _ (hz.1 i).1⟩, ?_⟩
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hz.2]
    refine ⟨n - t, fun i => 1 - x i, fun j => 1 - y j, sub_pos.mpr tn, by linarith,
      flip x xbox, flip y ybox, ?_, ?_⟩
    · by_contra c
      push Not at c
      have u := c i1
      have v := c i0
      rw [xa, sub_self] at u
      rw [xb, sub_zero, ← u] at v
      exact one_ne_zero v
    · rw [← m]
      ext i j
      simp only [mat, sub_sub_cancel]
      ring

/-- **Gyires's inequality in rank two and orders at least sixteen**, in the squared Gram
form, assuming the published cut estimate. -/
theorem gyires_rank_two (cut : CutBound n) (n16 : 16 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (rk : A.rank ≤ 2)
    (ne : A ≠ Matrix.of fun _ _ => (1 : ℝ) / n) :
    (A * Aᵀ).permanent * (n ! / (n : ℝ) ^ n) < A.permanent ^ 2 := by
  have nR : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  obtain ⟨t, x, y, t0, half, hx, hy, nx, m⟩ := exists_param hA rk ne
  set p := t / n with hp
  have tp : t = n * p := by
    rw [hp]
    field_simp
  have p0 : 0 < p := div_pos t0 nR
  have p2 : p ≤ 1 / 2 := by
    rw [hp, div_le_iff₀ nR]
    linarith
  have ny : ∃ j, y j ≠ p := by
    by_contra c
    push Not at c
    refine ne (m ▸ Matrix.ext fun i j => ?_)
    rw [of_apply, mat_eq nR.ne' tp p0.ne' (by linarith), c j, sub_self, mul_zero, zero_div,
      add_zero]
  have main := param_bound cut n16 tp p0 p2 hx hy nx ny
  have d0 : (0 : ℝ) < n ! / (n : ℝ) ^ n := by
    have : (0 : ℝ) < n ! := by positivity
    positivity
  rw [Nv, Mv, m, div_pow, div_lt_div_iff₀ d0 (pow_pos d0 2), pow_two (n ! / (n : ℝ) ^ n),
    ← mul_assoc] at main
  exact lt_of_mul_lt_mul_right main d0.le

/-- The same bound for `Aᵀ A`. -/
theorem gyires_rank_two_transpose (cut : CutBound n) (n16 : 16 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) (rk : A.rank ≤ 2)
    (ne : A ≠ Matrix.of fun _ _ => (1 : ℝ) / n) :
    (Aᵀ * A).permanent * (n ! / (n : ℝ) ^ n) < A.permanent ^ 2 := by
  have h := gyires_rank_two cut n16 (transpose_mem_doublyStochastic_iff.mpr hA)
    (by rwa [rank_transpose]) (fun c => ne (by
      have := congrArg Matrix.transpose c
      rwa [transpose_transpose] at this))
  rwa [transpose_transpose, permanent_transpose] at h

end Final

end GyiresRankTwo
