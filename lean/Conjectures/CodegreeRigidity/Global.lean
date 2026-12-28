import Conjectures.CodegreeRigidity.Cone
import Conjectures.CodegreeRigidity.Derivation
import Conjectures.CodegreeRigidity.Large
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Global rigidity

A `(d + 1)`-rigid graph is globally `d`-rigid (Jordán).  The proof removes a vertex `v` and joins
its neighbours, as in Tanigawa's argument.  The step that the distances between the neighbours of
`v` are the same in an equivalent configuration is proved with derivations of `ℝ`: the coordinates
of the point of `v` can be varied while all other generic coordinates stay constant.
-/

set_option linter.unusedSectionVars false

open Finset Module Submodule Matrix

namespace CodegreeRigidity

variable {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Derivatives of configurations -/

/-- The derivative of a configuration, as a vector of velocities. -/
def dcfg (D : Derivation ℚ ℝ ℝ) (p : Cfg d V) : V × Fin d → ℝ := fun x => D (p x.1 x.2)

theorem deriv_dot (D : Derivation ℚ ℝ ℝ) (x y : Fin d → ℝ) :
    D (x ⬝ᵥ y) = (fun k => D (x k)) ⬝ᵥ y + x ⬝ᵥ fun k => D (y k) := by
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem deriv_sqDist (D : Derivation ℚ ℝ ℝ) (p : Cfg d V) (u v : V) :
    D (sqDist p u v) = 2 * (rowFun p u v ⬝ᵥ dcfg D p) := by
  have h : (fun k => D ((p u - p v) k)) = (fun k => dcfg D p (u, k)) - fun k => dcfg D p (v, k) := by
    ext k; simp [dcfg]
  rw [sqDist, deriv_dot, h, rowFun_dot, dotProduct_comm]
  ring

theorem sqDist_comm (p : Cfg d V) (u v : V) : sqDist p u v = sqDist p v u := by
  rw [sqDist, sqDist, ← neg_sub (p v) (p u), neg_dotProduct_neg]

theorem sqDist_self (p : Cfg d V) (u : V) : sqDist p u u = 0 := by simp [sqDist]

/-- The configurations `p` and `q` have the same lengths on the edge set `E`. -/
def EqvOn (p q : Cfg d V) (E : Set (Sym2 V)) : Prop :=
  ∀ u v, s(u, v) ∈ E → sqDist q u v = sqDist p u v

theorem EqvOn.dot {p q : Cfg d V} {E : Set (Sym2 V)} (h : EqvOn p q E) (D : Derivation ℚ ℝ ℝ)
    {e : Sym2 V} (he : e ∈ E) : row q e ⬝ᵥ dcfg D q = row p e ⬝ᵥ dcfg D p := by
  induction e using Sym2.ind with
  | _ u v =>
    have h1 := congrArg D (h u v he)
    rw [deriv_sqDist, deriv_sqDist] at h1
    exact mul_left_cancel₀ two_ne_zero h1

/-- An equivalent configuration of a generic one has at least the same rank. -/
theorem EqvOn.rk_le {p q : Cfg d V} (hp : IsGen p) {E : Set (Sym2 V)} (h : EqvOn p q E) :
    rk p E ≤ rk q E := by
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (row p '' E)
  choose e he hee using hf
  have h2 : LinearIndependent ℝ (fun i => row q (e i)) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    apply hli c
    have h3 : ∀ m : V × Fin d → ℝ, (∑ i, c i • f i) ⬝ᵥ m = 0 := by
      intro m
      obtain ⟨D, hD⟩ := exists_derivation hp m
      have hDm : dcfg D p = m := funext hD
      have h4 : (∑ i, c i • row q (e i)) ⬝ᵥ dcfg D q = 0 := by rw [hc, zero_dotProduct]
      rw [sum_dotProduct] at h4 ⊢
      rw [← h4]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_dotProduct, smul_dotProduct, h.dot D (he i), hDm, hee]
    exact dotProduct_self_eq_zero.1 (h3 _)
  have h4 : span ℝ (Set.range fun i => row q (e i)) ≤ rs q E := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact row_mem (he i)
  have h5 := Submodule.finrank_mono h4
  rwa [finrank_span_eq_card h2, Fintype.card_fin] at h5

/-- If the edge set is rigid on `S`, then the distances of an equivalent configuration on `S` only
depend on the generic coordinates of `S`. -/
theorem EqvOn.deriv_eq_zero {p q : Cfg d V} (hp : IsGen p) {E : Set (Sym2 V)} (h : EqvOn p q E)
    {S : Finset V} (hE : E ⊆ clq S) (hr : R d S.card ≤ rk p E) (D : Derivation ℚ ℝ ℝ)
    (hD : ∀ u ∈ S, ∀ k, D (p u k) = 0) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    D (sqDist q x y) = 0 := by
  have h1 : rs q E = rs q (clq S) :=
    rs_eq_of_rk hE ((rk_le_R q (le_refl _)).trans (hr.trans (h.rk_le hp)))
  have h2 : row q s(x, y) ∈ rs q E := by rw [h1]; exact row_mem (mem_clq.2 ⟨hx, hy⟩)
  rw [deriv_sqDist, ← row_mk, (mem_span_iff_dot _ _).1 h2, mul_zero]
  rintro _ ⟨e, he, rfl⟩
  rw [h.dot D he]
  have h3 := hE he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_clq] at h3
    rw [row_mk, rowFun_dot]
    have : ((fun i => dcfg D p (u, i)) - fun i => dcfg D p (v, i)) = 0 := by
      ext i; simp [dcfg, hD u h3.1, hD v h3.2]
    rw [this, dotProduct_zero]

/-! ## Inner products and distances -/

theorem ip_eq (p : Cfg d V) (o x y : V) : (p x - p o) ⬝ᵥ (p y - p o) =
    (sqDist p x o + sqDist p y o - sqDist p x y) / 2 := by
  have h : p x - p y = (p x - p o) - (p y - p o) := by abel
  rw [sqDist, sqDist, sqDist, h]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (p y) (p x), dotProduct_comm (p o)]
  ring

/-- The real numbers that are constant for all derivations of a set. -/
def constField (T : Set (Derivation ℚ ℝ ℝ)) : Subfield ℝ where
  carrier := {x | ∀ D ∈ T, D x = 0}
  mul_mem' ha hb D hD := by rw [Derivation.leibniz, ha D hD, hb D hD]; simp
  one_mem' D _ := D.map_one_eq_zero
  add_mem' ha hb D hD := by rw [map_add, ha D hD, hb D hD, add_zero]
  zero_mem' D _ := map_zero D
  neg_mem' ha D hD := by rw [map_neg, ha D hD, neg_zero]
  inv_mem' x hx D hD := by rw [Derivation.leibniz_inv, hx D hD, smul_zero]

theorem gram_eq {U U' : Matrix (Fin d) (Fin d) ℝ} {a b : Fin d → ℝ} {κ : Fin d → ℝ}
    (hU' : IsUnit U'.det) (hab : a ⬝ᵥ a = b ⬝ᵥ b) (hκ : U *ᵥ a = U' *ᵥ b + κ)
    (D : Fin d → Derivation ℚ ℝ ℝ) (hDb : ∀ j k, D j (b k) = if j = k then 1 else 0)
    (hDU' : ∀ j i k, D j (U' i k) = 0) (hDκ : ∀ j i, D j (κ i) = 0)
    (hDΓ : ∀ j i k, D j ((U * Uᵀ) i k) = 0) : U * Uᵀ = U' * U'ᵀ := by
  have hDh : ∀ j i, D j ((U' *ᵥ b) i) = U' i j := by
    intro j i
    rw [Matrix.mulVec, deriv_dot]
    simp [hDU', hDb, dotProduct]
  have hDg : ∀ j i, D j ((U *ᵥ a) i) = U' i j := by
    intro j i
    rw [hκ, Pi.add_apply, map_add, hDh, hDκ, add_zero]
  -- `U` is invertible
  have hU : IsUnit U.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    let C := constField (Set.range D)
    let Γ : Matrix (Fin d) (Fin d) C := fun i k =>
      ⟨(U * Uᵀ) i k, by rintro _ ⟨j, rfl⟩; exact hDΓ j i k⟩
    have hΓ : Γ.map (algebraMap C ℝ) = U * Uᵀ := by ext i k; rfl
    have hdet : Γ.det = 0 := by
      apply (algebraMap C ℝ).injective
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hΓ, det_mul, h0, zero_mul, map_zero]
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    let c' : Fin d → ℝ := fun i => c i
    have h1 : c' ᵥ* (U * Uᵀ) = 0 := by
      ext k
      have h2 := congrArg (algebraMap C ℝ) (congrFun hc k)
      rw [← hΓ]
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] at h2
      exact h2
    have h2 : c' ᵥ* U = 0 := by
      have h3 : (c' ᵥ* U) ⬝ᵥ (c' ᵥ* U) = 0 := by
        rw [← Matrix.mulVec_transpose U c', ← Matrix.vecMul_transpose, transpose_transpose]
        have h4 : (c' ᵥ* (U * Uᵀ)) ⬝ᵥ c' = 0 := by rw [h1, zero_dotProduct]
        rw [← vecMul_vecMul, ← dotProduct_mulVec] at h4
        simpa [Matrix.mulVec_transpose] using h4
      exact dotProduct_self_eq_zero.1 h3
    have h3 : c' ⬝ᵥ (U *ᵥ a) = 0 := by rw [dotProduct_mulVec, h2, zero_dotProduct]
    have hDc : ∀ j i, D j (c' i) = 0 := fun j i => (c i).2 (D j) ⟨j, rfl⟩
    have h4 : c' ᵥ* U' = 0 := by
      ext j
      have h5 := congrArg (D j) h3
      rw [deriv_dot, map_zero] at h5
      simpa [hDc, hDg, Matrix.vecMul, dotProduct] using h5
    have h5 : c' = 0 := by
      have := Matrix.eq_zero_of_vecMul_eq_zero (isUnit_iff_ne_zero.1 hU') h4
      exact this
    exact hc0 (funext fun i => Subtype.ext (congrFun h5 i))
  -- coordinates of `a` and `b` in the two bases
  have hrep : ∀ (W : Matrix (Fin d) (Fin d) ℝ), IsUnit W.det → ∀ x, ∃ α, α ᵥ* W = x := by
    intro W hW x
    exact ⟨x ᵥ* W⁻¹, by rw [vecMul_vecMul, Matrix.nonsing_inv_mul W hW, vecMul_one]⟩
  obtain ⟨α, hα⟩ := hrep U hU a
  obtain ⟨β, hβ⟩ := hrep U' hU' b
  have key : ∀ (W : Matrix (Fin d) (Fin d) ℝ) (α x : Fin d → ℝ), α ᵥ* W = x →
      (∀ j i k, D j ((W * Wᵀ) i k) = 0) → (∀ j i, D j ((W *ᵥ x) i) = U' i j) →
      (W * Wᵀ) * (Matrix.of fun k j => D j (α k)) = U' ∧
        ∀ j, D j (x ⬝ᵥ x) = 2 * (α ᵥ* U') j := by
    intro W α x hx hW hWx
    have h1 : ∀ j i, (fun k => (W * Wᵀ) i k) ⬝ᵥ (fun k => D j (α k)) = U' i j := by
      intro j i
      rw [← hWx j i]
      have h2 : (W *ᵥ x) i = (fun k => (W * Wᵀ) i k) ⬝ᵥ α := by
        rw [← hx, ← Matrix.mulVec_transpose W α, Matrix.mulVec_mulVec]; rfl
      rw [h2, deriv_dot]
      simp [hW, dotProduct]
    refine ⟨by ext i j; exact h1 j i, fun j => ?_⟩
    have h3 : x ⬝ᵥ x = α ⬝ᵥ (W *ᵥ x) := by rw [dotProduct_mulVec, hx]
    have h4 : (fun k => D j (α k)) ⬝ᵥ (W *ᵥ x) = α ⬝ᵥ fun i => U' i j := by
      have h5 : W *ᵥ x = α ᵥ* (W * Wᵀ) := by
        rw [← vecMul_vecMul, hx, Matrix.vecMul_transpose]
      rw [h5, dotProduct_comm, ← dotProduct_mulVec]
      congr 1
      ext i
      exact h1 j i
    rw [h3, deriv_dot, h4]
    simp only [hWx]
    rw [Matrix.vecMul]
    ring
  have hP : ∀ j i k, D j ((U' * U'ᵀ) i k) = 0 := by
    intro j i k
    simp [Matrix.mul_apply, Derivation.leibniz, hDU']
  obtain ⟨hY1, hs1⟩ := key U α a hα hDΓ hDg
  obtain ⟨hY2, hs2⟩ := key U' β b hβ hP hDh
  have hαβ : α = β := by
    have h1 : (α - β) ᵥ* U' = 0 := by
      ext j
      have h2 := hs1 j
      rw [hab, hs2 j] at h2
      rw [sub_vecMul, Pi.sub_apply, Pi.zero_apply]
      linarith
    exact sub_eq_zero.1 (Matrix.eq_zero_of_vecMul_eq_zero (isUnit_iff_ne_zero.1 hU') h1)
  rw [← hαβ] at hY2
  set Y : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k j => D j (α k)
  have hYu : IsUnit Y.det := by
    have h1 := congrArg Matrix.det hY2
    rw [det_mul] at h1
    rw [← h1] at hU'
    exact isUnit_of_mul_isUnit_right hU'
  calc U * Uᵀ = (U * Uᵀ * Y) * Y⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Y hYu,
        Matrix.mul_one]
    _ = (U' * U'ᵀ * Y) * Y⁻¹ := by rw [hY1, hY2]
    _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Y hYu, Matrix.mul_one]

/-- The differences of `d + 1` generic points are the rows of an invertible matrix. -/
theorem isUnit_diff {p : Cfg d V} (hp : IsGen p) {o : V} {x : Fin d → V}
    (hx : Function.Injective x) (ho : ∀ i, x i ≠ o) :
    IsUnit (Matrix.of fun i => p (x i) - p o).det := by
  classical
  have h1 := gen_indep hp (v := o) (N := Finset.univ.image x)
    (by simp only [Finset.mem_image, not_exists, not_and]; exact fun i _ => ho i)
    (Finset.card_image_le.trans (by simp))
  have h2 : LinearIndependent ℝ (fun i : Fin d => p o - p (x i)) :=
    h1.comp (fun i => ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
      (fun i j h => hx (congrArg Subtype.val h))
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hc0
  funext i
  refine Fintype.linearIndependent_iff.1 h2 c ?_ i
  ext k
  have h3 := congrFun hc k
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply] at h3
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
  rw [← neg_eq_zero, ← h3, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The distances between `d + 1` neighbours of `v` are determined, if they do not depend on the
coordinates of `v`. -/
theorem neighbours_eq {p q : Cfg d V} (hp : IsGen p) {v o : V} {x : Fin d → V}
    (hx : Function.Injective x) (ho : ∀ i, x i ≠ o) (hvo : o ≠ v) (hvx : ∀ i, x i ≠ v)
    (h0 : sqDist q v o = sqDist p v o) (h1 : ∀ i, sqDist q v (x i) = sqDist p v (x i))
    (hc : ∀ D : Derivation ℚ ℝ ℝ, (∀ u, u ≠ v → ∀ k, D (p u k) = 0) →
      (∀ i, D (sqDist q (x i) o) = 0) ∧ ∀ i j, D (sqDist q (x i) (x j)) = 0) (i : Fin d) :
    sqDist q (x i) o = sqDist p (x i) o := by
  choose D hD using fun j : Fin d => exists_derivation hp
    (fun y : V × Fin d => if y.1 = v ∧ j = y.2 then 1 else 0)
  have hDu : ∀ j u, u ≠ v → ∀ k, D j (p u k) = 0 := fun j u hu k => by
    rw [hD j (u, k)]; simp [hu]
  have hcst : ∀ j w, D j (w / 2) = D j w / 2 := by
    intro j w
    rw [div_eq_mul_inv, Derivation.leibniz, show ((2 : ℝ)⁻¹) = algebraMap ℚ ℝ (2⁻¹) by simp,
      Derivation.map_algebraMap]
    simp [div_eq_inv_mul]
  have hg := gram_eq (U := Matrix.of fun i => q (x i) - q o) (U' := Matrix.of fun i => p (x i) - p o)
    (a := q v - q o) (b := p v - p o)
    (κ := fun i => (sqDist q (x i) o - sqDist p (x i) o) / 2) (isUnit_diff hp hx ho) h0 (by
      ext i
      change (q (x i) - q o) ⬝ᵥ (q v - q o) = (p (x i) - p o) ⬝ᵥ (p v - p o) + _
      rw [ip_eq, ip_eq, sqDist_comm q (x i) v, sqDist_comm p (x i) v, h0, h1]
      ring) D
    (fun j k => by
      rw [Pi.sub_apply, map_sub, hDu j o hvo, hD j (v, k)]; simp)
    (fun j i k => by
      rw [Matrix.of_apply, Pi.sub_apply, map_sub, hDu j o hvo, hDu j _ (hvx i), sub_zero])
    (fun j i => by
      have h2 : D j (sqDist p (x i) o) = 0 := by
        rw [deriv_sqDist, rowFun_dot]
        have : ((fun k => dcfg (D j) p (x i, k)) - fun k => dcfg (D j) p (o, k)) = 0 := by
          ext k; simp [dcfg, hDu j o hvo, hDu j _ (hvx i)]
        rw [this, dotProduct_zero, mul_zero]
      rw [hcst, map_sub, h2, (hc (D j) (hDu j)).1 i]; simp)
    (fun j i k => by
      have h2 : ((Matrix.of fun i => q (x i) - q o) * (Matrix.of fun i => q (x i) - q o)ᵀ) i k =
          (sqDist q (x i) o + sqDist q (x k) o - sqDist q (x i) (x k)) / 2 := by
        rw [← ip_eq]; rfl
      rw [h2, hcst, map_sub, map_add, (hc (D j) (hDu j)).1 i, (hc (D j) (hDu j)).1 k,
        (hc (D j) (hDu j)).2 i k]
      simp)
  exact congrFun (congrFun hg i) i

/-- A point is determined by its distances to `d + 1` generic points. -/
theorem trilateration {p q : Cfg d V} (hp : IsGen p) {o : V} {x : Fin d → V}
    (hx : Function.Injective x) (ho : ∀ i, x i ≠ o) {v y : V}
    (h1 : ∀ i, sqDist q (x i) o = sqDist p (x i) o)
    (h2 : ∀ i j, sqDist q (x i) (x j) = sqDist p (x i) (x j))
    (hv0 : sqDist q v o = sqDist p v o) (hv : ∀ i, sqDist q (x i) v = sqDist p (x i) v)
    (hy0 : sqDist q y o = sqDist p y o) (hy : ∀ i, sqDist q (x i) y = sqDist p (x i) y) :
    sqDist q v y = sqDist p v y := by
  set U := Matrix.of fun i => q (x i) - q o with hU
  set U' := Matrix.of fun i => p (x i) - p o with hU'
  have hu : IsUnit U'.det := isUnit_diff hp hx ho
  set c := (p y - p o) ᵥ* U'⁻¹ with hc
  have hcp : c ᵥ* U' = p y - p o := by
    rw [hc, vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, vecMul_one]
  have hG : U * Uᵀ = U' * U'ᵀ := by
    ext i j
    change (q (x i) - q o) ⬝ᵥ (q (x j) - q o) = (p (x i) - p o) ⬝ᵥ (p (x j) - p o)
    rw [ip_eq, ip_eq, h1, h1, h2]
  have hvv : U *ᵥ (q v - q o) = U' *ᵥ (p v - p o) := by
    ext i
    change (q (x i) - q o) ⬝ᵥ (q v - q o) = (p (x i) - p o) ⬝ᵥ (p v - p o)
    rw [ip_eq, ip_eq, h1, hv0, hv]
  have hyy : U *ᵥ (q y - q o) = U' *ᵥ (p y - p o) := by
    ext i
    change (q (x i) - q o) ⬝ᵥ (q y - q o) = (p (x i) - p o) ⬝ᵥ (p y - p o)
    rw [ip_eq, ip_eq, h1, hy0, hy]
  have hnorm : ∀ (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ),
      (c ᵥ* W - z) ⬝ᵥ (c ᵥ* W - z) = c ⬝ᵥ ((W * Wᵀ) *ᵥ c) - 2 * (c ⬝ᵥ (W *ᵥ z)) + z ⬝ᵥ z := by
    intro W z
    have e1 : (c ᵥ* W) ⬝ᵥ (c ᵥ* W) = c ⬝ᵥ ((W * Wᵀ) *ᵥ c) := by
      rw [← dotProduct_mulVec, ← Matrix.mulVec_transpose W c, Matrix.mulVec_mulVec]
    have e2 : (c ᵥ* W) ⬝ᵥ z = c ⬝ᵥ (W *ᵥ z) := by rw [dotProduct_mulVec]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, e1, dotProduct_comm z, e2]
    ring
  have hcq : c ᵥ* U = q y - q o := by
    have h3 := hnorm U (q y - q o)
    have h4 : (q y - q o) ⬝ᵥ (q y - q o) = (p y - p o) ⬝ᵥ (p y - p o) := hy0
    rw [hG, hyy, h4, ← hnorm U' (p y - p o), hcp, sub_self, zero_dotProduct] at h3
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)
  have hip : (q v - q o) ⬝ᵥ (q y - q o) = (p v - p o) ⬝ᵥ (p y - p o) := by
    rw [← hcq, ← hcp, dotProduct_comm, ← dotProduct_mulVec, hvv, dotProduct_mulVec,
      dotProduct_comm]
  rw [ip_eq, ip_eq, hv0, hy0] at hip
  linarith

/-! ## Jordán's theorem -/

/-- `G` with all edges between the vertices of `N` added. -/
def addClique (G : SimpleGraph V) (N : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (G.Adj a b ∨ a ∈ N ∧ b ∈ N)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp SimpleGraph.Adj.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Enumerate a set of `d + 1` elements that contains `o`. -/
theorem exists_enum {T : Finset V} (hT : T.card = d + 1) {o : V} (ho : o ∈ T) :
    ∃ x : Fin d → V, Function.Injective x ∧ (∀ i, x i ≠ o) ∧ (∀ i, x i ∈ T) ∧
      ∀ y ∈ T, y ≠ o → ∃ i, x i = y := by
  have h : (T.erase o).card = d := by rw [Finset.card_erase_of_mem ho, hT]; rfl
  let e := (T.erase o).equivFinOfCardEq h
  refine ⟨fun i => (e.symm i : V), fun i j hij => e.symm.injective (Subtype.ext hij), fun i => ?_,
    fun i => ?_, fun y hy hyo => ?_⟩
  · exact Finset.ne_of_mem_erase (e.symm i).2
  · exact Finset.mem_of_mem_erase (e.symm i).2
  · exact ⟨e ⟨y, Finset.mem_erase.2 ⟨hyo, hy⟩⟩, by simp⟩

theorem global_aux {P : Cfg (d + 1) V} (hP : IsGen P) {p : Cfg d V} (hp : IsGen p) (q : Cfg d V)
    (n : ℕ) : ∀ (S : Finset V) (G : SimpleGraph V), S.card = n →
      R (d + 1) S.card ≤ rk P (ind G S) → EqvOn p q (ind G S) → EqvOn p q (clq S) := by
  induction n with
  | zero =>
    intro S G hS _ _ x y hxy
    rw [Finset.card_eq_zero.1 hS] at hxy
    simp at hxy
  | succ n ih =>
    intro S G hS hr hq
    by_cases hall : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y
    · intro x y hxy
      rw [mem_clq] at hxy
      by_cases h : x = y
      · rw [h, sqDist_self, sqDist_self]
      · exact hq x y ⟨hall x hxy.1 y hxy.2 h, mem_clq.2 hxy⟩
    push Not at hall
    obtain ⟨v, hv, z, hz, hvz, hnadj⟩ := hall
    set S' := S.erase v with hS'
    have hvS' : v ∉ S' := Finset.notMem_erase v S
    have hins : insert v S' = S := Finset.insert_erase hv
    have hcS : S.card = S'.card + 1 := by rw [← hins, Finset.card_insert_of_notMem hvS']
    set N := S' ∩ nbh G v with hN
    have hvN : v ∉ N := fun h => hvS' (Finset.mem_inter.1 h).1
    have hNS : N ⊆ S' := Finset.inter_subset_left
    have hind : ind G S = ind G S' ∪ star v N := by rw [← hins, ind_insert G hvS']
    rw [hcS, R_succ] at hr
    -- the degree of `v`
    have hNc : d + 1 ≤ N.card := by
      have h1 : N.card < S'.card := by
        apply Finset.card_lt_card
        refine hNS.ssubset_of_ne fun h => ?_
        have : z ∈ N := by rw [h]; exact Finset.mem_erase.2 ⟨hvz.symm, hz⟩
        exact hnadj (mem_nbh.1 (Finset.mem_inter.1 this).2)
      have h2 := rk_star_le P v (ind G S') N
      have h3 : rk P (ind G S') ≤ R (d + 1) S'.card := rk_le_R P Set.inter_subset_right
      rw [← hind] at h2
      omega
    have hSc : d + 1 ≤ S'.card := hNc.trans (Finset.card_le_card hNS)
    rw [min_eq_right hSc] at hr
    have hq' : EqvOn p q (ind G S') := fun x y h => hq x y (by rw [hind]; exact Or.inl h)
    have hqN : ∀ u ∈ N, sqDist q v u = sqDist p v u := fun u hu =>
      hq v u (by rw [hind]; exact Or.inr (mem_star hu))
    -- the graph without `v` is rigid in dimension `d`
    have hrig : R d S'.card ≤ rk p (ind G S') := by
      have h1 : rk P (ind G S) ≤ rk P (ind G S' ∪ star v S') := by
        rw [hind]; exact rk_mono P (Set.union_subset_union_right _ (star_mono v hNS))
      rw [rk_cone hP hp hvS' (E := ind G S') Set.inter_subset_right] at h1
      have h2 := R_dim_succ d S'.card
      rw [R_succ, min_eq_right hSc] at h2
      omega
    -- the distances between the neighbours of `v`
    have hnb : ∀ x ∈ N, ∀ y ∈ N, sqDist q x y = sqDist p x y := by
      intro x hx y hy
      by_cases hxy : x = y
      · rw [hxy, sqDist_self, sqDist_self]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [sqDist, dotProduct]
      obtain ⟨T, hT1, hT2, hT3⟩ := Finset.exists_subsuperset_card_eq
        (s := {y, x}) (t := N) (n := d + 1)
        (Finset.insert_subset hy (Finset.singleton_subset_iff.2 hx))
        (by rw [Finset.card_pair (Ne.symm hxy)]; omega) hNc
      obtain ⟨w, hw1, hw2, hw3, hw4⟩ := exists_enum hT3 (o := y) (hT1 (by simp))
      obtain ⟨i, rfl⟩ := hw4 x (hT1 (by simp)) hxy
      have hwN : ∀ j, w j ∈ N := fun j => hT2 (hw3 j)
      refine neighbours_eq hp hw1 hw2 (fun h : y = v => hvN (h ▸ hy))
        (fun j (h : w j = v) => hvN (h ▸ hwN j))
        (hqN y hy) (fun j => hqN _ (hwN j)) (fun D hD => ?_) i
      have hDS : ∀ u ∈ S', ∀ k, D (p u k) = 0 := fun u hu => hD u (fun h => hvS' (h ▸ hu))
      exact ⟨fun j => hq'.deriv_eq_zero hp Set.inter_subset_right hrig D hDS (hNS (hwN j)) (hNS hy),
        fun j k => hq'.deriv_eq_zero hp Set.inter_subset_right hrig D hDS (hNS (hwN j))
          (hNS (hwN k))⟩
    -- join the neighbours of `v` and delete `v`
    have hr1 : R (d + 1) S'.card ≤ rk P (ind (addClique G N) S') := by
      obtain ⟨N0, hN0, hN0c⟩ := Finset.exists_subset_card_eq hNc
      set E := ind (addClique G N) S' ∪ star v N0
      have h1 : rs P (ind G S) ≤ rs P E := by
        rw [hind, rs_le]
        rintro e (he | ⟨u, hu, rfl⟩)
        · refine row_mem (Or.inl ⟨?_, he.2⟩)
          have he1 := he.1
          induction e using Sym2.ind with
          | _ a b => exact ⟨he1.ne, Or.inl he1⟩
        · refine link_clique hP (K := N) (N := N0) ?_ hN0 hN0c.ge hvN
            (fun u hu => row_mem (Or.inr (mem_star hu))) (by exact_mod_cast hu)
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            rw [mem_clq] at he
            by_cases hab : a = b
            · rw [hab, Set.mem_ofPred_eq, row_mk, rowFun_self]; exact zero_mem _
            · exact row_mem (Or.inl ⟨⟨hab, Or.inr he⟩, mem_clq.2 ⟨hNS he.1, hNS he.2⟩⟩)
      have h2 : rk P (ind G S) ≤ rk P E := Submodule.finrank_mono h1
      have h3 : rk P E ≤ rk P (ind (addClique G N) S') + N0.card := rk_star_le P v _ N0
      rw [hN0c] at h3
      omega
    have hS'eq : EqvOn p q (clq S') := by
      refine ih S' (addClique G N) (by omega) hr1 ?_
      rintro x y ⟨⟨hxy, h | h⟩, hS⟩
      · exact hq' x y ⟨h, hS⟩
      · exact hnb x h.1 y h.2
    -- the distances from `v`
    have hvy : ∀ y ∈ S', sqDist q v y = sqDist p v y := by
      intro y hy
      obtain ⟨T, hT2, hT3⟩ := Finset.exists_subset_card_eq hNc
      obtain ⟨o, ho⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨w, hw1, hw2, hw3, -⟩ := exists_enum hT3 ho
      have hwN : ∀ j, w j ∈ N := fun j => hT2 (hw3 j)
      have hoN := hT2 ho
      refine trilateration hp hw1 hw2 (fun i => hnb _ (hwN i) _ hoN)
        (fun i j => hnb _ (hwN i) _ (hwN j)) (hqN o hoN) (fun i => ?_)
        (hS'eq _ _ (mem_clq.2 ⟨hy, hNS hoN⟩)) (fun i => hS'eq _ _ (mem_clq.2 ⟨hNS (hwN i), hy⟩))
      rw [sqDist_comm q, sqDist_comm p]
      exact hqN _ (hwN i)
    intro x y hxy
    rw [mem_clq, ← hins, Finset.mem_insert, Finset.mem_insert] at hxy
    rcases hxy with ⟨rfl | hx, rfl | hy⟩
    · rw [sqDist_self, sqDist_self]
    · exact hvy y hy
    · rw [sqDist_comm q, sqDist_comm p]; exact hvy x hx
    · exact hS'eq x y (mem_clq.2 ⟨hx, hy⟩)

/-- **Jordán's theorem.**  A `(d + 1)`-rigid graph is globally `d`-rigid. -/
theorem IsRigid.globallyRigid {G : SimpleGraph V} (h : IsRigid (d + 1) G) : GloballyRigid d G := by
  obtain ⟨P, hP⟩ := exists_isGen (d + 1) V
  intro p hp q hq u v
  refine global_aux hP hp q _ Finset.univ G rfl ?_ ?_ u v (by simp)
  · rw [ind_univ, (isRigid_iff_rk G hP).1 h, Finset.card_univ]
  · rw [ind_univ]; exact fun x y hxy => hq x y hxy

/-- **Corollary 3.**  A graph on `n ≥ (d + 1) ^ 3` vertices in which every two vertices have at
least `d + 1` common neighbours is globally `d`-rigid. -/
theorem globallyRigid_of_minCodegree (d : ℕ) (G : SimpleGraph V)
    (hn : (d + 1) ^ 3 ≤ Fintype.card V) (hG : MinCodegree G (d + 1)) : GloballyRigid d G :=
  (isRigid_of_minCodegree (Nat.le_add_left 1 d) G hn hG).globallyRigid

end CodegreeRigidity
