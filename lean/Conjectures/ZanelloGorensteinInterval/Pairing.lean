import Conjectures.GorensteinFourSI.Duality
import Conjectures.GorensteinHilbertMinima.Functional

/-!
# The pairing that remains after removing a square-zero subspace

Let `Φ` be a form of degree `d` on a polynomial ring, and let `W` be a space of linear forms whose
products vanish in the Gorenstein algebra of `Φ`. Let `θ` include the polynomial ring on a
complement of `W`. The polynomials that annihilate `W` form an ideal `I`. The Hilbert function of
the Gorenstein algebra in degree `l` is the sum of the Hilbert functions of the quotient by `I` in
the degrees `l` and `d - l` and of the rank of the pairing on the pieces of `I` in these degrees.
This is formula (7) of the written proof.
-/

namespace ZanelloGorensteinInterval

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_apply hilbertFunction hilbertFunction_add pull
  map_mem_pol)
open ZanelloLevelFirstHalf (quo ker_quo finrank_map_add rk orth mem_orth rk_orth_add rk_comm pair
  rk_pol mul_mem_pol pol_mul_pol pol_zero mul_le_pol)
open GorensteinFourSI (kerIdeal mem_kerIdeal mem_kerIdeal_of_pol part finite_of_le_pol)
open GorensteinHilbertMinima (finrank_map_eq_of_ker)

variable {K : Type*} [Field K] {σ ρ : Type*}

theorem rk_sup_left {Φ : Fun ρ K} {P P' Q : Submodule K (MvPolynomial ρ K)}
    (h : ∀ p ∈ P', ∀ q ∈ Q, Φ (p * q) = 0) : rk Φ (P ⊔ P') Q = rk Φ P Q := by
  have h1 : P'.map (pair Φ Q) = ⊥ := by
    rw [eq_bot_iff, map_le_iff_le_comap]
    exact fun p hp => LinearMap.ext fun q => h p hp q q.2
  rw [rk, Submodule.map_sup, h1, sup_bot_eq, rk]

theorem rk_map (θ : MvPolynomial σ K →ₐ[K] MvPolynomial ρ K) (Φ : Fun ρ K)
    (X Y : Submodule K (MvPolynomial σ K)) :
    rk Φ (X.map θ.toLinearMap) (Y.map θ.toLinearMap) = rk (pull θ Φ) X Y := by
  rw [rk, rk, ← Submodule.map_comp]
  refine finrank_map_eq_of_ker X _ _ ?_
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff]
  constructor
  · intro h y
    have := h ⟨θ y, mem_map_of_mem y.2⟩
    change Φ (θ (x * y)) = 0
    rw [map_mul]
    exact this
  · rintro h ⟨_, y, hy, rfl⟩
    have : Φ (θ (x * y)) = 0 := h ⟨y, hy⟩
    rwa [map_mul] at this

/-- The rank of the pairing with all forms of the complementary degree is the dimension in the
Gorenstein algebra. -/
theorem rk_pol_eq_quo [Finite ρ] {Φ : Fun ρ K} {d a b : ℕ} (hΦ : Φ ∈ Form ρ K d) (h : a + b = d)
    {P : Submodule K (MvPolynomial ρ K)} (hP : P ≤ Pol ρ K a) :
    rk Φ P (Pol ρ K b) = finrank K (P.map (quo (kerIdeal Φ))) := by
  have := finite_of_le_pol hP
  rw [rk_pol hΦ hP h]
  refine finrank_map_eq_of_ker P _ _ ?_
  rw [ker_quo]
  ext x
  rw [LinearMap.mem_ker, restrictScalars_mem, mem_kerIdeal, LinearMap.ext_iff]
  rfl

/-- The polynomials whose image under `θ` annihilates `W` in the Gorenstein algebra of `Φ`. -/
noncomputable def coeffAnn (θ : MvPolynomial σ K →ₐ[K] MvPolynomial ρ K) (Φ : Fun ρ K)
    (W : Submodule K (MvPolynomial ρ K)) : Ideal (MvPolynomial σ K) where
  carrier := {s | ∀ w ∈ W, θ s * w ∈ kerIdeal Φ}
  zero_mem' w _ := by simp
  add_mem' ha hb w hw := by rw [map_add, add_mul]; exact add_mem (ha w hw) (hb w hw)
  smul_mem' c a ha w hw := by
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact Ideal.mul_mem_left _ _ (ha w hw)

/-- `θ` includes a polynomial ring among the polynomials, and `W` is a complementary space of linear
forms whose products vanish. -/
structure SquareZero (θ : MvPolynomial σ K →ₐ[K] MvPolynomial ρ K) (Φ : Fun ρ K)
    (W : Submodule K (MvPolynomial ρ K)) : Prop where
  linear : ∀ i, θ (X i) ∈ Pol ρ K 1
  le : W ≤ Pol ρ K 1
  sq : ∀ w ∈ W, ∀ w' ∈ W, w * w' ∈ kerIdeal Φ
  span : Pol ρ K 1 ≤ (Pol σ K 1).map θ.toLinearMap ⊔ W

namespace SquareZero

variable {θ : MvPolynomial σ K →ₐ[K] MvPolynomial ρ K} {Φ : Fun ρ K}
  {W : Submodule K (MvPolynomial ρ K)}

theorem map_pol_le (h : SquareZero θ Φ W) (n : ℕ) : (Pol σ K n).map θ.toLinearMap ≤ Pol ρ K n := by
  rintro _ ⟨s, hs, rfl⟩
  exact map_mem_pol h.linear hs

theorem mul_le (h : SquareZero θ Φ W) (n : ℕ) : Pol ρ K n * W ≤ Pol ρ K (n + 1) := mul_le_pol h.le

theorem map_pol_mul (n : ℕ) : (Pol σ K (n + 1)).map θ.toLinearMap =
    (Pol σ K n).map θ.toLinearMap * (Pol σ K 1).map θ.toLinearMap := by
  rw [← pol_mul_pol]
  exact Submodule.map_mul _ _ θ

/-- Every form of positive degree is a polynomial in the complement plus a multiple of `W`. -/
theorem pol_le (h : SquareZero θ Φ W) (n : ℕ) :
    Pol ρ K (n + 1) ≤ (Pol σ K (n + 1)).map θ.toLinearMap ⊔ Pol ρ K n * W := by
  induction n with
  | zero => rw [pol_zero (σ := ρ), one_mul]; exact h.span
  | succ n ih =>
    have h1 : Pol ρ K (n + 1 + 1) = Pol ρ K (n + 1) * Pol ρ K 1 := (pol_mul_pol _ _).symm
    rw [h1]
    refine (mul_le_mul' le_rfl h.span).trans ?_
    rw [Submodule.mul_sup]
    refine sup_le ((mul_le_mul' ih le_rfl).trans ?_) le_sup_right
    rw [Submodule.sup_mul]
    refine sup_le ?_ ?_
    · rw [map_pol_mul (n + 1)]
      exact le_sup_left
    · rw [mul_assoc, mul_comm W, ← mul_assoc]
      refine le_trans (mul_le_mul' ?_ le_rfl) le_sup_right
      rw [← pol_mul_pol]
      exact mul_le_mul' le_rfl (h.map_pol_le 1)

/-- Products of two multiples of `W` pair to zero. -/
theorem apply_mul_mul (h : SquareZero θ Φ W) {m n : ℕ} :
    ∀ p ∈ Pol ρ K m * W, ∀ q ∈ Pol ρ K n * W, Φ (p * q) = 0 := by
  intro p hp q hq
  have : p * q ∈ kerIdeal Φ := by
    induction hp using Submodule.mul_induction_on' with
    | mem_mul_mem a _ w hw =>
      induction hq using Submodule.mul_induction_on' with
      | mem_mul_mem b _ w' hw' =>
        rw [mul_mul_mul_comm]
        exact Ideal.mul_mem_left _ _ (h.sq w hw w' hw')
      | add x _ y _ hx hy => rw [mul_add]; exact add_mem hx hy
    | add x _ y _ hx hy => rw [add_mul]; exact add_mem hx hy
  have h1 := mem_kerIdeal.1 this 1
  rwa [mul_one] at h1

/-- Orthogonality to the multiples of `W` of the complementary degree. -/
theorem orth_iff (h : SquareZero θ Φ W) {m n d : ℕ} (hΦ : Φ ∈ Form ρ K d) (hd : m + n + 2 = d)
    {a : MvPolynomial ρ K} (ha : a ∈ Pol ρ K (m + 1)) :
    (∀ q ∈ Pol ρ K n * W, Φ (a * q) = 0) ↔ ∀ w ∈ W, a * w ∈ kerIdeal Φ := by
  constructor
  · intro h1 w hw
    refine mem_kerIdeal_of_pol hΦ (by omega : m + 1 + 1 + n = d) (mul_mem_pol ha (h.le hw))
      fun u hu => ?_
    rw [mul_assoc, mul_comm w]
    exact h1 _ (mul_mem_mul hu hw)
  · intro h1 q hq
    induction hq using Submodule.mul_induction_on' with
    | mem_mul_mem b _ w hw =>
      rw [mul_comm b w, ← mul_assoc]
      exact mem_kerIdeal.1 (h1 w hw) b
    | add x _ y _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]

variable [Finite σ] [Finite ρ]

omit [Finite ρ] in
theorem rk_mul_eq (h : SquareZero θ Φ W) {m n d : ℕ} (hΦ : Φ ∈ Form ρ K d) (hd : m + n + 2 = d) :
    rk Φ (Pol ρ K (m + 1)) (Pol ρ K n * W) = hilbertFunction (coeffAnn θ Φ W) (m + 1) := by
  have h1 : Pol ρ K (m + 1) = (Pol σ K (m + 1)).map θ.toLinearMap ⊔ Pol ρ K m * W :=
    le_antisymm (h.pol_le m) (sup_le (h.map_pol_le _) (h.mul_le m))
  have h2 := finrank_map_add (Pol σ K (m + 1)) (pair Φ (Pol ρ K n * W) ∘ₗ θ.toLinearMap)
  have h3 := hilbertFunction_add (coeffAnn θ Φ W) (m + 1)
  have h4 : Pol σ K (m + 1) ⊓ LinearMap.ker (pair Φ (Pol ρ K n * W) ∘ₗ θ.toLinearMap) =
      Pol σ K (m + 1) ⊓ (coeffAnn θ Φ W).restrictScalars K := by
    ext s
    refine and_congr_right fun hs => ?_
    refine Iff.trans ?_ (h.orth_iff hΦ hd (map_mem_pol h.linear hs))
    exact ⟨fun h5 q hq => LinearMap.congr_fun h5 ⟨q, hq⟩, fun h5 => LinearMap.ext fun q => h5 q q.2⟩
  rw [h1, rk_sup_left h.apply_mul_mul, rk, ← Submodule.map_comp]
  rw [h4] at h2
  omega

omit [Finite σ] [Finite ρ] in
/-- The annihilator of `W` in positive degree. -/
theorem orth_eq (h : SquareZero θ Φ W) {m n d : ℕ} (hΦ : Φ ∈ Form ρ K d) (hd : m + n + 2 = d) :
    orth Φ (Pol ρ K (m + 1)) (Pol ρ K n * W) =
      (part (coeffAnn θ Φ W) (m + 1)).map θ.toLinearMap ⊔ Pol ρ K m * W := by
  apply le_antisymm
  · intro a ha
    rw [mem_orth] at ha
    obtain ⟨_, ⟨s, hs, rfl⟩, b, hb, rfl⟩ := mem_sup.1 (h.pol_le m ha.1)
    refine mem_sup.2 ⟨_, ⟨s, ⟨hs, ?_⟩, rfl⟩, b, hb, rfl⟩
    refine (h.orth_iff hΦ hd (map_mem_pol h.linear hs)).1 fun q hq => ?_
    have h1 := ha.2 q hq
    rwa [add_mul, map_add, h.apply_mul_mul b hb q hq, add_zero] at h1
  · refine sup_le ?_ fun b hb => mem_orth.2 ⟨h.mul_le m hb, h.apply_mul_mul b hb⟩
    rintro _ ⟨s, hs, rfl⟩
    exact mem_orth.2 ⟨map_mem_pol h.linear hs.1,
      (h.orth_iff hΦ hd (map_mem_pol h.linear hs.1)).2 hs.2⟩

/-- **Formula (7).** -/
theorem hilbertFunction_eq (h : SquareZero θ Φ W) {a b d : ℕ} (hΦ : Φ ∈ Form ρ K d)
    (hd : a + b = d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    hilbertFunction (kerIdeal Φ) a = hilbertFunction (coeffAnn θ Φ W) a +
      hilbertFunction (coeffAnn θ Φ W) b +
        rk (pull θ Φ) (part (coeffAnn θ Φ W) a) (part (coeffAnn θ Φ W) b) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  have hf : ∀ {n : ℕ} {P : Submodule K (MvPolynomial ρ K)}, P ≤ Pol ρ K n → FiniteDimensional K P :=
    fun h => finite_of_le_pol h
  have f1 := hf (le_refl (Pol ρ K (m + 1)))
  have f2 := hf (le_refl (Pol ρ K (n + 1)))
  have f3 : FiniteDimensional K (orth Φ (Pol ρ K (m + 1)) (Pol ρ K n * W)) := hf inf_le_left
  have f4 : FiniteDimensional K (orth Φ (Pol ρ K (n + 1)) (Pol ρ K m * W)) := hf inf_le_left
  have f5 : FiniteDimensional K
      ((part (coeffAnn θ Φ W) (m + 1)).map θ.toLinearMap : Submodule K (MvPolynomial ρ K)) :=
    hf ((map_mono inf_le_left).trans (h.map_pol_le _))
  have f6 : FiniteDimensional K
      ((part (coeffAnn θ Φ W) (n + 1)).map θ.toLinearMap : Submodule K (MvPolynomial ρ K)) :=
    hf ((map_mono inf_le_left).trans (h.map_pol_le _))
  have h1 := rk_orth_add (F := Φ) (P := Pol ρ K (m + 1)) (h.mul_le n)
  have h2 := rk_orth_add (F := Φ) (P := Pol ρ K (n + 1)) (Q := orth Φ (Pol ρ K (m + 1))
    (Pol ρ K n * W)) (Q' := Pol ρ K m * W) (by
      rw [h.orth_eq hΦ (by omega)]
      exact le_sup_right)
  rw [rk_comm, ← h2, h.rk_mul_eq hΦ (by omega), h.rk_mul_eq hΦ (by omega),
    rk_pol_eq_quo hΦ (by omega) le_rfl] at h1
  have h3 : rk Φ (orth Φ (Pol ρ K (n + 1)) (Pol ρ K m * W))
      (orth Φ (Pol ρ K (m + 1)) (Pol ρ K n * W)) =
      rk (pull θ Φ) (part (coeffAnn θ Φ W) (m + 1)) (part (coeffAnn θ Φ W) (n + 1)) := by
    rw [h.orth_eq (m := n) (n := m) hΦ (by omega), rk_sup_left, rk_comm,
      h.orth_eq hΦ (by omega), rk_sup_left, rk_map]
    · intro p hp q hq
      have h4 : q ∈ orth Φ (Pol ρ K (n + 1)) (Pol ρ K m * W) := by
        rw [h.orth_eq hΦ (by omega)]
        exact mem_sup_left hq
      rw [mul_comm]
      exact (mem_orth.1 h4).2 p hp
    · intro p hp q hq
      rw [mul_comm]
      exact (mem_orth.1 hq).2 p hp
  rw [h3] at h1
  change finrank K ((Pol ρ K (m + 1)).map (quo (kerIdeal Φ))) = _
  omega

end SquareZero

end ZanelloGorensteinInterval
