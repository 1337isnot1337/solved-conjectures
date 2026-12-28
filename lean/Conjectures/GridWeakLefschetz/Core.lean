import Conjectures.GridWeakLefschetz.Square

/-!
# The multiplication maps for a grid in normal form

The grid consists of the points `(1, x i, y j, x i * y j)` and the linear form is dual to
`(0, 1, -1, 0)`.
-/

namespace GridWeakLefschetz

open Module

universe u

variable {K : Type u} [Field K] [CharZero K] {a b : ℕ} {x : Fin a → K} {y : Fin b → K}

/-- In degrees below `d` there are no conditions. -/
theorem finrank_fat_of_lt {ι : Type*} (p : ι → Fin 4 → K) {d j : ℕ} (h : j < d) :
    finrank K (fat p d j) = (j + 3).choose 3 := by
  have : fat p d j = MvPolynomial.homogeneousSubmodule (Fin 4) K j := by
    refine le_antisymm inf_le_left fun F hF => mem_fat.2 ⟨hF, fun i => ?_⟩
    refine (iterate_der_eq_zero_iff _ _ _).2 fun k hk => ?_
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_shift_le _ hF).trans_lt (by omega))
  rw [this, finrank_homogeneousSubmodule 3 j, add_comm]

theorem finrank_fat_le (ha : 0 < a) (hx : Function.Injective x) (hy : Function.Injective y)
    {d q : ℕ} (hq : q < d) :
    finrank K (fat (gridPt x y) d (d + q - 1)) ≤ upperValue a b d q := by
  have h := rank_fat_le ha hx hy q (d - q) (d - q - 1)
  rw [show d - q + q = d by omega, show d - q - 1 + 2 * q = d + q - 1 by omega,
    ← finrank_eq_rank] at h
  have h1 := Nat.cast_le.1 h
  rw [upperValue]
  convert h1 using 3
  · omega
  · congr 1 <;> omega

theorem le_finrank_fat {y : Fin a → K} (ha : 0 < a) {d q : ℕ} (hq : q < d)
    (hd : ∀ m ≤ q, a * m + q + 1 ≤ d + 2 * m) :
    upperValue a a d q ≤ finrank K (fat (gridPt x y) d (d + q - 1)) := by
  have h := le_rank_fat (x := x) (y := y) ha q (d - q - 1) fun m hm => by have := hd m hm; omega
  rw [show d - q - 1 + 1 + q = d by omega, show d - q - 1 + 2 * q = d + q - 1 by omega,
    ← finrank_eq_rank] at h
  have h1 := Nat.cast_le.1 h
  rw [upperValue]
  convert h1 using 3
  · omega
  · congr 1; omega

/-- The dimension of the kernel of the multiplication from degree `j` to degree `j + 1`. -/
noncomputable def kerDim (p : Fin a × Fin b → Fin 4 → K) (c : Fin 4 → K) (d j : ℕ) : ℕ :=
  finrank K (LinearMap.ker (mulMap (powerIdeal p d) c j))

theorem sum_kerDim (p : Fin a × Fin b → Fin 4 → K) (c : Fin 4 → K) (d s q : ℕ) :
    ∑ m ∈ Finset.range q, kerDim p c d (s + m) + finrank K (fat p d (s + q)) =
      finrank K (fat p d s) + ∑ m ∈ Finset.range q, finrank K (cone p c d (s + m + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, kerDim]
    have := finrank_ker_mulMap p c d (s + q)
    rw [show s + (q + 1) = s + q + 1 by ring]
    omega

theorem sum_symBound (a b d q : ℕ) :
    ∑ m ∈ Finset.range q, symBound a b (m + 1) (d + m + 1) =
      ∑ m ∈ Finset.range q, symBound a b (q - m) (d + q - m) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  congr 1 <;> omega

/-- The total dimension of the kernels in degrees `d - 1, …, d + q - 2` is at least `V - U`. -/
theorem forcedValue_le (ha : 0 < a) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) {d q : ℕ} (hq : q < d) (hd : ∀ m ≤ q, a * m ≤ d + m - 1) :
    forcedValue a b d q ≤ upperValue a b d q +
      ∑ m ∈ Finset.range q, kerDim (gridPt x y) (apex K) d (d - 1 + m) := by
  have h1 := sum_kerDim (gridPt x y) (apex K) d (d - 1) q
  have h2 := finrank_fat_le ha hx hy hq
  rw [finrank_fat_of_lt _ (show d - 1 < d by omega)] at h1
  have h3 : ∑ m ∈ Finset.range q, symBound a b (m + 1) (d + m + 1) ≤
      ∑ m ∈ Finset.range q, finrank K (cone (gridPt x y) (apex K) d (d - 1 + m + 1)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_range] at hm
    have h4 := hd (m + 1) (by omega)
    rw [show d - 1 + m + 1 = d + m by omega]
    exact symBound_le_finrank_cone ha hxy d (m + 1) (d + m) (by omega) (by omega)
  rw [sum_symBound] at h3
  rw [forcedValue]
  rw [show d - 1 + 3 = d + 2 by omega, show d - 1 + q = d + q - 1 by omega] at h1
  omega

/-- For square grids the total dimension of these kernels is at most `V - U`. -/
theorem le_forcedValue {y : Fin a → K} (ha : 0 < a) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) {d q : ℕ} (hq : q < d)
    (hd : ∀ m ≤ q, a * m + q + 1 ≤ d + 2 * m) :
    upperValue a a d q + ∑ m ∈ Finset.range q, kerDim (gridPt x y) (apex K) d (d - 1 + m) ≤
      forcedValue a a d q := by
  have h1 := sum_kerDim (gridPt x y) (apex K) d (d - 1) q
  have h2 := le_finrank_fat (x := x) (y := y) ha hq hd
  rw [finrank_fat_of_lt _ (show d - 1 < d by omega)] at h1
  have h3 : ∑ m ∈ Finset.range q, finrank K (cone (gridPt x y) (apex K) d (d - 1 + m + 1)) ≤
      ∑ m ∈ Finset.range q, symBound a a (m + 1) (d + m + 1) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have := finrank_cone_le ha hx hy hxy d (d + m)
    rw [show d + m + 1 - d = m + 1 by omega] at this
    rwa [show d - 1 + m + 1 = d + m by omega]
  rw [sum_symBound] at h3
  rw [forcedValue]
  rw [show d - 1 + 3 = d + 2 by omega, show d - 1 + q = d + q - 1 by omega] at h1
  omega

/-- The cokernels are nonzero up to degree `d + q - 1`, if `a * q ≤ d + q - 1`. -/
theorem cone_pos (ha : 0 < a) (hxy : ∀ i j, x i ≠ y j) {d q : ℕ} (hd : a * q ≤ d + q - 1)
    (hd0 : 0 < d) {j : ℕ} (hj : j < d + q) :
    0 < finrank K (cone (gridPt x y) (apex K) d j) := by
  have key : ∀ d' β n, a * β ≤ n → n + 1 = d' + β →
      0 < finrank K (cone (gridPt x y) (apex K) d' n) := by
    intro d' β n h1 h2
    refine lt_of_lt_of_le ?_ (symBound_le_finrank_cone (b := b) (y := y) ha hxy d' β n h1 h2)
    rw [symBound, Finset.sum_range_succ]
    have : β ≤ n / a := (Nat.le_div_iff_mul_le ha).2 (by rwa [mul_comm])
    rw [Nat.sub_eq_zero_of_le this, mul_zero]
    omega
  by_cases h : j < d
  · -- there are no conditions in this degree
    have h1 := key (j + 1) 0 j (by omega) (by omega)
    refine h1.trans_le (Submodule.finrank_mono fun F hF => ?_)
    rw [mem_cone, mem_fat] at hF ⊢
    refine ⟨⟨hF.1.1, fun i => (iterate_der_eq_zero_iff _ _ _).2 fun k hk => ?_⟩, hF.2⟩
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_shift_le _ hF.1.1).trans_lt (by omega))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    refine key d (m + 1) (d + m) ?_ (by omega)
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ q by omega)
    have h2 : u ≤ a * u := Nat.le_mul_of_pos_left _ ha
    rw [mul_add] at hd
    omega

/-- There is no cokernel in degree `j` once `j + 1 ≤ a (j + 1 - d)`. -/
theorem cone_eq_zero (ha : 0 < a) (hab : a ≤ b) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) {d j : ℕ}
    (h : j + 1 ≤ a * (j + 1 - d)) : finrank K (cone (gridPt x y) (apex K) d j) = 0 :=
  Nat.le_zero.1 ((finrank_cone_le ha hx hy hxy d j).trans
    (symBound_eq_zero ha hab h).le)

/-- Below degree `d` the multiplication maps are injective. -/
theorem kerDim_eq_zero_of_lt {ι : Type*} (p : ι → Fin 4 → K) {c : Fin 4 → K} (hc : c ≠ 0)
    {d j : ℕ} (h : j + 1 < d) :
    finrank K (LinearMap.ker (mulMap (powerIdeal p d) c j)) = 0 := by
  rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot']
  intro u hu
  obtain ⟨f, rfl⟩ := toPiece_surjective _ _ u
  have hker : ∀ n < d, ∀ g : MvPolynomial.homogeneousSubmodule (Fin 4) K n,
      (g : MvPolynomial (Fin 4) K) ∈ powerIdeal p d → g = 0 := by
    intro n hn g hg
    have h1 := finrank_ker_toPiece p d n
    rw [finrank_fat_of_lt p hn, finrank_homogeneousSubmodule 3 n, add_comm n 3] at h1
    have h2 : finrank K (LinearMap.ker (toPiece (powerIdeal p d) n)) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at h2
    have h3 : g ∈ LinearMap.ker (toPiece (powerIdeal p d) n) := toPiece_eq_zero.2 hg
    rwa [h2, Submodule.mem_bot] at h3
  have h4 : lin c * (f : MvPolynomial (Fin 4) K) ∈ powerIdeal p d := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact congrArg Subtype.val hu
  have h5 : (lin c * (f : MvPolynomial (Fin 4) K)).IsHomogeneous (j + 1) := by
    have := (lin_isHomogeneous c).mul f.2
    rwa [add_comm] at this
  have h6 : lin c * (f : MvPolynomial (Fin 4) K) = 0 :=
    congrArg Subtype.val (hker (j + 1) h ⟨_, h5⟩ h4)
  have h7 : lin c ≠ 0 := by
    intro h0
    apply hc
    funext i
    have := congrArg (MvPolynomial.eval (Pi.single i 1)) h0
    simpa [lin, Pi.single_apply] using this
  rw [show f = 0 from Subtype.ext ((mul_eq_zero.1 h6).resolve_left h7), map_zero]

end GridWeakLefschetz
