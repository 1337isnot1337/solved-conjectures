import Conjectures.ErdosRogersStarNumber.Cells
import Conjectures.ErdosRogersStarNumber.Count
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

/-!
# Block sites with an interval penalty

A site is a vector with `r` blocks, each of type zero or one. The cost of a site is the squared
distance, plus a multiple of the number `P` of blocks of type one, plus a small multiple of the
interval penalty `F`, minus a much smaller multiple of the square of a linear form.

* `BlockData.comparison` : no finite family of sites with the same mean can be cheaper, in the
  lexicographic order of the coefficients.
* `BlockData.alternates` : if two cells meet, the changes of type alternate.
* `BlockData.sign_le` : one sign of the linear form governs all the blocks at once.
-/

open Set Metric Topology Pointwise Filter

namespace ErdosRogersStarNumber

/-- The first nonzero number of the list is positive, or all are zero. -/
def LexNonneg (a b c d : ℝ) : Prop :=
  0 ≤ a ∧ (a = 0 → 0 ≤ b) ∧ (a = 0 → b = 0 → 0 ≤ c) ∧ (a = 0 → b = 0 → c = 0 → 0 ≤ d)

theorem lexNonneg_of_frequently {a b c d : ℝ}
    (h : ∃ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ a + ε * b + ε ^ 2 * c + ε ^ 3 * d) : LexNonneg a b c d := by
  have key : ∀ a b c d : ℝ, (∃ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ a + ε * b + ε ^ 2 * c + ε ^ 3 * d) →
      0 ≤ a := by
    intro a b c d h
    by_contra ha
    refine h ?_
    have hc : Continuous fun ε : ℝ => a + ε * b + ε ^ 2 * c + ε ^ 3 * d := by fun_prop
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), a + ε * b + ε ^ 2 * c + ε ^ 3 * d < 0 :=
      (isOpen_lt hc continuous_const).mem_nhds (by simpa using not_le.1 ha)
    filter_upwards [nhdsWithin_le_nhds h1] with ε h1
    exact not_le.2 h1
  have hb : a = 0 → ∃ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ b + ε * c + ε ^ 2 * d + ε ^ 3 * 0 := by
    rintro rfl
    refine (h.and_eventually self_mem_nhdsWithin).mono fun ε hε => ?_
    refine nonneg_of_mul_nonneg_right (a := ε) (hε.1.trans_eq (by ring)) hε.2
  have hc : a = 0 → b = 0 → ∃ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ c + ε * d + ε ^ 2 * 0 + ε ^ 3 * 0 := by
    intro ha hb'
    refine ((hb ha).and_eventually self_mem_nhdsWithin).mono fun ε hε => ?_
    refine nonneg_of_mul_nonneg_right (a := ε) (hε.1.trans_eq (by rw [hb']; ring)) hε.2
  have hd : a = 0 → b = 0 → c = 0 →
      ∃ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ d + ε * 0 + ε ^ 2 * 0 + ε ^ 3 * 0 := by
    intro ha hb' hc'
    refine ((hc ha hb').and_eventually self_mem_nhdsWithin).mono fun ε hε => ?_
    refine nonneg_of_mul_nonneg_right (a := ε) (hε.1.trans_eq (by rw [hc']; ring)) hε.2
  exact ⟨key _ _ _ _ h, fun h1 => key _ _ _ _ (hb h1), fun h1 h2 => key _ _ _ _ (hc h1 h2),
    fun h1 h2 h3 => key _ _ _ _ (hd h1 h2 h3)⟩

/-- Sites with `r` blocks in `V`, each block of type zero (`false`) or one (`true`). -/
structure BlockData (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (r : ℕ)
    (κ : Type*) where
  /-- the allowed values of each block -/
  S : Fin r → Set V
  /-- the type of a block, depending only on its value -/
  p : Fin r → V → Bool
  /-- a basis of periods of a single block -/
  b : Module.Basis κ ℝ V
  /-- the weight of the number of blocks of type one, at order zero -/
  c₀ : ℝ
  /-- the weight of the number of blocks of type one, at order one -/
  c₁ : ℝ
  /-- the linear form on each block -/
  L : Fin r → V →ₗ[ℝ] ℝ
  nonempty : ∀ i, (S i).Nonempty
  periodic : ∀ i k x, x + b k ∈ S i ↔ x ∈ S i
  p_periodic : ∀ i k x, p i (x + b k) = p i x
  finite : ∀ i R, (S i ∩ closedBall 0 R).Finite
  strict : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, s ≠ t →
    c₀ * (if p i s then 1 else 0) ≤ ‖t - s‖ ^ 2 + c₀ * (if p i t then 1 else 0) ∧
    (c₀ * (if p i s then 1 else 0) = ‖t - s‖ ^ 2 + c₀ * (if p i t then 1 else 0) →
      c₁ * (if p i s then 1 else 0) < c₁ * (if p i t then 1 else 0))

namespace BlockData

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r : ℕ} {κ : Type*}
  (B : BlockData V r κ)

/-- The space of all block vectors. -/
abbrev Sp (V : Type*) (r : ℕ) := PiLp 2 fun _ : Fin r => V

/-- The type of block `i` of `z` as an integer. -/
def ty (i : Fin r) (x : V) : ℤ := if B.p i x then 1 else 0

theorem ty_mem (i : Fin r) (x : V) : 0 ≤ B.ty i x ∧ B.ty i x ≤ 1 := by
  unfold ty; split_ifs <;> simp

/-- The number of blocks of type one. -/
def P (z : Sp V r) : ℤ := ∑ i, B.ty i (z i)

/-- The interval penalty. The sum over an interval with `b < a` is empty. -/
def F (z : Sp V r) : ℤ := ∑ a, ∑ b, (∑ i ∈ Finset.Icc a b, B.ty i (z i)) ^ 2

/-- The linear form on block vectors. -/
noncomputable def lin : Sp V r →ₗ[ℝ] ℝ where
  toFun y := ∑ i, B.L i (y i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

theorem lin_apply (y : Sp V r) : B.lin y = ∑ i, B.L i (y i) := rfl

/-- The perturbation of the cost. -/
noncomputable def pert (ε : ℝ) (x z : Sp V r) : ℝ :=
  B.c₁ * B.P z + ε * B.F z - ε ^ 2 * B.lin (z - x) ^ 2

theorem abs_P_le (z : Sp V r) : |(B.P z : ℝ)| ≤ r := by
  have h1 : 0 ≤ B.P z := Finset.sum_nonneg fun i _ => (B.ty_mem i _).1
  have h2 : B.P z ≤ r := by
    calc B.P z ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ => (B.ty_mem i _).2
      _ = r := by simp
  rw [abs_of_nonneg (by exact_mod_cast h1)]
  exact_mod_cast h2

theorem abs_F_le (z : Sp V r) : |(B.F z : ℝ)| ≤ r * (r * r ^ 2) := by
  have h1 : 0 ≤ B.F z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : B.F z ≤ r * (r * r ^ 2) := by
    have key : ∀ a b, (∑ i ∈ Finset.Icc a b, B.ty i (z i)) ^ 2 ≤ (r : ℤ) ^ 2 := by
      intro a b
      have h3 : 0 ≤ ∑ i ∈ Finset.Icc a b, B.ty i (z i) :=
        Finset.sum_nonneg fun i _ => (B.ty_mem i _).1
      have h4 : ∑ i ∈ Finset.Icc a b, B.ty i (z i) ≤ r := by
        calc ∑ i ∈ Finset.Icc a b, B.ty i (z i) ≤ ∑ i, B.ty i (z i) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun i _ _ => (B.ty_mem i _).1
          _ ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ => (B.ty_mem i _).2
          _ = r := by simp
      gcongr
    calc B.F z ≤ ∑ _a : Fin r, ∑ _b : Fin r, (r : ℤ) ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key a b
      _ = r * (r * r ^ 2) := by simp
  rw [abs_of_nonneg (by exact_mod_cast h1)]
  exact_mod_cast h2

variable [FiniteDimensional ℝ V]

theorem pert_continuous (z : Sp V r) :
    Continuous fun q : ℝ × Sp V r => B.pert q.1 q.2 z := by
  have h1 : Continuous B.lin := B.lin.continuous_of_finiteDimensional
  have h2 : Continuous fun q : ℝ × Sp V r => B.lin (z - q.2) :=
    h1.comp (continuous_const.sub continuous_snd)
  unfold pert
  fun_prop

theorem exists_lin_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, B.lin y ^ 2 ≤ M * ‖y‖ ^ 2 := by
  refine ⟨‖LinearMap.toContinuousLinearMap B.lin‖ ^ 2, by positivity, fun y => ?_⟩
  have h := (LinearMap.toContinuousLinearMap B.lin).le_opNorm y
  rw [← mul_pow, ← sq_abs, ← Real.norm_eq_abs]
  gcongr
  exact h

/-- The sites, periods and costs as a `CostFamily`. -/
noncomputable def family : CostFamily (Sp V r) ((_ : Fin r) × κ) where
  Z := {z | ∀ i, z i ∈ B.S i}
  b := (Pi.basis fun _ : Fin r => B.b).map (WithLp.linearEquiv 2 ℝ (Fin r → V)).symm
  a := fun z => B.c₀ * B.P z
  g := B.pert
  K := |B.c₁| * r + r * (r * r ^ 2) + B.exists_lin_bound.choose
  nonempty := ⟨WithLp.toLp 2 fun i => (B.nonempty i).some, fun i => (B.nonempty i).some_mem⟩
  periodic := by
    rintro ⟨j, k⟩ z
    refine forall_congr' fun i => ?_
    rcases eq_or_ne j i with rfl | hij
    · simpa using B.periodic j k (z j)
    · simp [Pi.basis_apply, hij.symm]
  a_periodic := by
    rintro ⟨j, k⟩ z
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_ne j i with rfl | hij
    · simpa [ty] using by rw [B.p_periodic j k (z j)]
    · simp [ty, Pi.basis_apply, hij.symm]
  g_periodic := by
    rintro ε ⟨j, k⟩ x z
    set e := (Module.Basis.map (Pi.basis fun _ : Fin r => B.b)
      (WithLp.linearEquiv 2 ℝ (Fin r → V)).symm) ⟨j, k⟩ with he
    have h1 : ∀ i, B.ty i ((z + e) i) = B.ty i (z i) := by
      intro i
      rcases eq_or_ne j i with rfl | hij
      · simpa [ty, he] using by rw [B.p_periodic j k (z j)]
      · simp [ty, he, Pi.basis_apply, hij.symm]
    simp only [pert, P, F, h1, add_sub_add_right_eq_sub]
  finite := by
    intro R
    refine ((Set.Finite.pi' fun i => B.finite i R).image (WithLp.toLp 2)).subset ?_
    rintro z ⟨h1, h2⟩
    refine ⟨fun i => z i, fun i => ⟨h1 i, ?_⟩, rfl⟩
    rw [mem_closedBall, dist_zero_right] at h2 ⊢
    exact (PiLp.norm_apply_le z i).trans h2
  K_nonneg := by
    have := B.exists_lin_bound.choose_spec.1
    positivity
  g_bound := by
    intro ε h0 h1 x z _
    obtain ⟨hM, hL⟩ := B.exists_lin_bound.choose_spec
    set M := B.exists_lin_bound.choose
    have h2 : |B.c₁ * B.P z| ≤ |B.c₁| * r := by
      rw [abs_mul]; gcongr; exact B.abs_P_le z
    have h3 : |ε * (B.F z : ℝ)| ≤ r * (r * r ^ 2) := by
      rw [abs_mul, abs_of_pos h0]
      calc ε * |(B.F z : ℝ)| ≤ 1 * (r * (r * r ^ 2)) := by gcongr; exact B.abs_F_le z
        _ = _ := one_mul _
    have h4 : |ε ^ 2 * B.lin (z - x) ^ 2| ≤ M * ‖z - x‖ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      calc ε ^ 2 * B.lin (z - x) ^ 2 ≤ 1 ^ 2 * (M * ‖z - x‖ ^ 2) := by gcongr; exact hL _
        _ = _ := by ring
    have h5 : |B.pert ε x z| ≤ |B.c₁| * r + r * (r * r ^ 2) + M * ‖z - x‖ ^ 2 :=
      (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2 h3)) h4)
    refine h5.trans ?_
    have h6 : 0 ≤ (|B.c₁| * r + r * (r * r ^ 2)) * ‖z - x‖ ^ 2 := by positivity
    nlinarith
  g_affine := by
    intro ε z w
    refine ⟨((2 * ε ^ 2 * (B.lin z - B.lin w)) • B.lin).toAffineMap +
      AffineMap.const ℝ _ (B.c₁ * B.P z + ε * B.F z - (B.c₁ * B.P w + ε * B.F w) -
        ε ^ 2 * (B.lin z ^ 2 - B.lin w ^ 2)), fun x => ?_⟩
    simp only [pert, map_sub, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      LinearMap.smul_apply, smul_eq_mul, AffineMap.const_apply]
    ring
  g_continuous := B.pert_continuous
  strict := by
    intro z hz w hw hzw
    have hty : ∀ i x, ((B.ty i x : ℤ) : ℝ) = if B.p i x then 1 else 0 := by
      intro i x; unfold ty; split_ifs <;> simp
    have hsum : ‖w - z‖ ^ 2 + B.c₀ * B.P w - B.c₀ * B.P z = ∑ i, (‖w i - z i‖ ^ 2 +
        B.c₀ * (if B.p i (w i) then 1 else 0) - B.c₀ * (if B.p i (z i) then 1 else 0)) := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [P, Int.cast_sum, hty, Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, PiLp.sub_apply]
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ ‖w i - z i‖ ^ 2 +
        B.c₀ * (if B.p i (w i) then 1 else 0) - B.c₀ * (if B.p i (z i) then 1 else 0) := by
      intro i _
      by_cases h : z i = w i
      · simp [h]
      · linarith [(B.strict i _ (hz i) _ (hw i) h).1]
    rcases (Finset.sum_nonneg hnn).lt_or_eq with hlt | heq
    · refine strict_of_lt (a := fun z => B.c₀ * B.P z) B.pert_continuous ?_
      linarith
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 heq.symm
      have h1 : B.c₁ * B.P z < B.c₁ * B.P w := by
        simp only [P, Int.cast_sum, hty, Finset.mul_sum]
        obtain ⟨i, hi⟩ : ∃ i, z i ≠ w i := by
          by_contra hne
          push Not at hne
          exact hzw (PiLp.ext hne)
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · by_cases h : z j = w j
          · simp [h]
          · exact ((B.strict j _ (hz j) _ (hw j) h).2
              (by linarith [h0 j (Finset.mem_univ j)])).le
        · exact (B.strict i _ (hz i) _ (hw i) hi).2 (by linarith [h0 i (Finset.mem_univ i)])
      have hg : Continuous fun ε : ℝ => B.pert ε z w - B.pert ε z z := by
        have h2 : ∀ v, Continuous fun ε : ℝ => B.pert ε z v := fun v =>
          (B.pert_continuous v).comp (by fun_prop : Continuous fun ε : ℝ => (ε, z))
        exact (h2 w).sub (h2 z)
      have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < B.pert ε z w - B.pert ε z z := by
        refine mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hg).mem_nhds ?_)
        simpa [pert] using h1
      filter_upwards [h3, self_mem_nhdsWithin] with ε h3 h4
      have h5 : 0 < ε * (B.pert ε z w - B.pert ε z z) := mul_pos h4 h3
      rw [mul_sub] at h5
      linarith

variable {B}

/-- **Comparing sites with the same mean.** If the cells of `u` and `v` meet for arbitrarily small
`ε`, then no finite family of sites with the mean of `u` and `v` has a smaller average cost. -/
theorem comparison {u v : Sp V r} (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), B.family.Meet δ u v) {n : ℕ}
    {Z : Fin n → Sp V r} (hZ : ∀ j, Z j ∈ B.family.Z)
    (hsum : (2 : ℝ) • ∑ j, Z j = (n : ℝ) • (u + v)) :
    LexNonneg
      (2 * ∑ j, (‖Z j‖ ^ 2 + B.c₀ * B.P (Z j)) -
        n * (‖u‖ ^ 2 + B.c₀ * B.P u + (‖v‖ ^ 2 + B.c₀ * B.P v)))
      (2 * ∑ j, B.c₁ * B.P (Z j) - n * (B.c₁ * B.P u + B.c₁ * B.P v))
      (2 * ∑ j, (B.F (Z j) : ℝ) - n * (B.F u + B.F v))
      (n * (B.lin u ^ 2 + B.lin v ^ 2) - 2 * ∑ j, B.lin (Z j) ^ 2) := by
  refine lexNonneg_of_frequently (h.mono fun ε hε => ?_)
  obtain ⟨x, hxu, hxv⟩ := hε
  have h1 : (n : ℝ) * (B.family.cost ε x u + B.family.cost ε x v) ≤
      2 * ∑ j, B.family.cost ε x (Z j) := by
    have : ∑ _j : Fin n, (B.family.cost ε x u + B.family.cost ε x v) ≤
        ∑ j, 2 * B.family.cost ε x (Z j) := Finset.sum_le_sum fun j _ => by
      have h2 := hxu _ (hZ j)
      have h3 := hxv _ (hZ j)
      linarith
    rw [← Finset.mul_sum] at this
    simpa [mul_add] using this
  have hin : 2 * ∑ j, inner ℝ (Z j) x = n * (inner ℝ u x + inner ℝ v x) := by
    have := congrArg (fun y => inner ℝ y x) hsum
    simpa [inner_smul_left, sum_inner, inner_add_left, mul_add] using this
  have hlin : 2 * ∑ j, B.lin (Z j) = n * (B.lin u + B.lin v) := by
    have := congrArg B.lin hsum
    simpa [mul_add] using this
  have hc : ∀ z, B.family.cost ε x z = ‖z‖ ^ 2 + B.c₀ * B.P z + ε * (B.c₁ * B.P z) +
      ε ^ 2 * B.F z - ε ^ 3 * B.lin z ^ 2 - 2 * inner ℝ z x + 2 * ε ^ 3 * B.lin x * B.lin z +
      (‖x‖ ^ 2 - ε ^ 3 * B.lin x ^ 2) := by
    intro z
    simp only [CostFamily.cost, family, pert, norm_sub_sq_real, map_sub]
    ring
  simp only [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination h1 - 2 * hin + 2 * ε ^ 3 * B.lin x * hlin

/-- The comparison with a single pair of the same sum. -/
theorem comparison_pair {u v u' v' : Sp V r}
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), B.family.Meet δ u v) (hu : u' ∈ B.family.Z) (hv : v' ∈ B.family.Z)
    (hsum : u' + v' = u + v) :
    LexNonneg
      (‖u'‖ ^ 2 + ‖v'‖ ^ 2 - (‖u‖ ^ 2 + ‖v‖ ^ 2) +
        B.c₀ * ((B.P u' + B.P v' : ℤ) - (B.P u + B.P v : ℤ)))
      (B.c₁ * ((B.P u' + B.P v' : ℤ) - (B.P u + B.P v : ℤ)))
      ((B.F u' + B.F v' : ℤ) - (B.F u + B.F v : ℤ))
      (B.lin (v - u) ^ 2 - B.lin (v' - u') ^ 2) := by
  have h1 := comparison h (n := 2) (Z := ![u', v'])
    (by intro j; fin_cases j <;> assumption) (by simp [hsum])
  have hl : B.lin u' + B.lin v' = B.lin u + B.lin v := by
    rw [← map_add, hsum, map_add]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at h1
  obtain ⟨h2, h3, h4, h5⟩ := h1
  have h6 : B.lin v ^ 2 + B.lin u ^ 2 - (B.lin v' ^ 2 + B.lin u' ^ 2) =
      (B.lin (v - u) ^ 2 - B.lin (v' - u') ^ 2) / 2 := by
    rw [map_sub, map_sub]
    have h7 : B.lin v' = B.lin u + B.lin v - B.lin u' := by linarith
    rw [h7]; ring
  push_cast
  refine ⟨by linarith, fun ha => ?_, fun ha hb => ?_, fun ha hb hc => ?_⟩
  · have := h3 (by linarith); linarith
  · have := h4 (by linarith) (by linarith); linarith
  · have := h5 (by linarith) (by linarith) (by linarith); linarith

/-- One pair of sites comes from the other by exchanging some blocks. -/
def Swapped (u v u' v' : Sp V r) : Prop :=
  ∀ k, (u' k = u k ∧ v' k = v k) ∨ (u' k = v k ∧ v' k = u k)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem Swapped.sum {u v u' v' : Sp V r} (h : Swapped u v u' v') : u' + v' = u + v := by
  ext k
  rcases h k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h1, h2, add_comm]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem Swapped.norm {u v u' v' : Sp V r} (h : Swapped u v u' v') :
    ‖u'‖ ^ 2 + ‖v'‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases h k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

omit [FiniteDimensional ℝ V] in
theorem Swapped.ty_add {u v u' v' : Sp V r} (h : Swapped u v u' v') (k : Fin r) :
    B.ty k (u' k) + B.ty k (v' k) = B.ty k (u k) + B.ty k (v k) := by
  rcases h k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

omit [FiniteDimensional ℝ V] in
theorem Swapped.P {u v u' v' : Sp V r} (h : Swapped u v u' v') :
    B.P u' + B.P v' = B.P u + B.P v := by
  simp only [BlockData.P, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => h.ty_add k

theorem Swapped.mem {u v u' v' : Sp V r} (h : Swapped u v u' v') (hu : u ∈ B.family.Z)
    (hv : v ∈ B.family.Z) : u' ∈ B.family.Z ∧ v' ∈ B.family.Z := by
  constructor <;> intro k <;> rcases h k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1 ▸ hu k
  · exact h1 ▸ hv k
  · exact h2 ▸ hv k
  · exact h2 ▸ hu k

/-- Partial sums of alternating signs, starting with a plus sign, placed where `c` holds. -/
def altSum (c : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | m + 1 => if c m then 1 - altSum c m else altSum c m

theorem altSum_mem (c : ℕ → Bool) (m : ℕ) : altSum c m = 0 ∨ altSum c m = 1 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    unfold altSum
    split_ifs <;> omega

theorem sum_Icc_altSum (c : ℕ → Bool) (a b : Fin r) :
    (∑ k ∈ Finset.Icc a b, (altSum c (k + 1) - altSum c k)) ^ 2 ≤ 1 := by
  rcases le_or_gt a b with hab | hab
  · have h1 : ∑ k ∈ Finset.Icc a b, (altSum c (k + 1) - altSum c k) =
        ∑ k ∈ Finset.Ico (a : ℕ) (b + 1), (altSum c (k + 1) - altSum c k) := by
      have h2 : Finset.Ico (a : ℕ) (b + 1) = (Finset.Icc a b).map Fin.valEmbedding := by
        rw [Fin.map_valEmbedding_Icc]; ext; simp
      rw [h2, Finset.sum_map]; rfl
    rw [h1, Finset.sum_Ico_eq_sub _ (by omega : (a : ℕ) ≤ b + 1), Finset.sum_range_sub,
      Finset.sum_range_sub]
    rcases altSum_mem c (b + 1) with h2 | h2 <;> rcases altSum_mem c a with h3 | h3 <;>
      rw [h2, h3] <;> simp [altSum]
  · rw [Finset.Icc_eq_empty (not_le.2 hab)]; simp

omit [FiniteDimensional ℝ V] in
/-- The penalty of a pair splits into a part fixed by swaps and the square of the difference. -/
theorem two_mul_F_add (u v : Sp V r) : 2 * (B.F u + B.F v) = ∑ a, ∑ b,
    ((∑ i ∈ Finset.Icc a b, (B.ty i (u i) + B.ty i (v i))) ^ 2 +
      (∑ i ∈ Finset.Icc a b, (B.ty i (v i) - B.ty i (u i))) ^ 2) := by
  simp only [F, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **Alternation.** If two cells meet, the changes of type alternate. -/
theorem alternates {u v : Sp V r} (hu : u ∈ B.family.Z) (hv : v ∈ B.family.Z)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), B.family.Meet δ u v) :
    Alternates (fun i => B.p i (u i)) fun i => B.p i (u i) != B.p i (v i) := by
  classical
  intro i j hij hi hj hbet hteq
  set dl : Fin r → ℤ := fun k => B.ty k (v k) - B.ty k (u k) with hdl
  let c : ℕ → Bool := fun n => if hn : n < r then
    (B.p ⟨n, hn⟩ (u ⟨n, hn⟩) != B.p ⟨n, hn⟩ (v ⟨n, hn⟩)) else false
  have hc : ∀ k : Fin r, c k = (B.p k (u k) != B.p k (v k)) := fun k => by simp [c]
  set d : Fin r → ℤ := fun k => altSum c (k + 1) - altSum c k with hd
  have hcase : ∀ k : Fin r, (c k = false ∧ dl k = 0 ∧ d k = 0) ∨
      (c k = true ∧ (dl k = 1 ∨ dl k = -1) ∧ (d k = 1 ∨ d k = -1)) := by
    intro k
    have h1 := hc k
    have h2 := altSum_mem c k
    cases h3 : c k with
    | false =>
      refine Or.inl ⟨rfl, ?_, by simp [hd, altSum, h3]⟩
      rw [h3] at h1
      have h4 : B.p k (u k) = B.p k (v k) := by simpa using h1.symm
      simp [hdl, ty, h4]
    | true =>
      refine Or.inr ⟨rfl, ?_, ?_⟩
      · rw [h3] at h1
        have h4 : B.p k (u k) ≠ B.p k (v k) := by simpa using h1.symm
        have h7 : dl k = B.ty k (v k) - B.ty k (u k) := rfl
        rw [h7, ty, ty]
        cases h5 : B.p k (u k) <;> cases h6 : B.p k (v k) <;> simp [h5, h6] at h4 ⊢
      · have h7 : d k = altSum c (k + 1) - altSum c k := rfl
        have h8 : altSum c (k + 1) = 1 - altSum c k := by simp [altSum, h3]
        omega
  let u' : Sp V r := WithLp.toLp 2 fun k => if dl k = d k then u k else v k
  let v' : Sp V r := WithLp.toLp 2 fun k => if dl k = d k then v k else u k
  have hsw : Swapped u v u' v' := by
    intro k
    by_cases hk : dl k = d k
    · exact Or.inl ⟨ite_eq_left hk, ite_eq_left hk⟩
    · exact Or.inr ⟨ite_eq_right hk, ite_eq_right hk⟩
  have hd' : ∀ k, B.ty k (v' k) - B.ty k (u' k) = d k := by
    intro k
    by_cases hk : dl k = d k
    · have h1 : u' k = u k := ite_eq_left hk
      have h2 : v' k = v k := ite_eq_left hk
      rw [h1, h2]; exact hk
    · have h1 : u' k = v k := ite_eq_right hk
      have h2 : v' k = u k := ite_eq_right hk
      rw [h1, h2]
      have h3 : dl k = B.ty k (v k) - B.ty k (u k) := rfl
      rcases hcase k with ⟨-, h4, h5⟩ | ⟨-, h4, h5⟩ <;> omega
  have hF : B.F u' + B.F v' < B.F u + B.F v := by
    refine lt_of_mul_lt_mul_left ?_ (by norm_num : (0 : ℤ) ≤ 2)
    rw [two_mul_F_add, two_mul_F_add]
    simp only [hsw.ty_add, hd']
    have hle : ∀ a b, (∑ k ∈ Finset.Icc a b, d k) ^ 2 ≤ (∑ k ∈ Finset.Icc a b, dl k) ^ 2 := by
      intro a b
      have h1 : (∑ k ∈ Finset.Icc a b, d k) ^ 2 ≤ 1 := sum_Icc_altSum c a b
      have h2 : (2 : ℤ) ∣ ∑ k ∈ Finset.Icc a b, dl k - ∑ k ∈ Finset.Icc a b, d k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun k _ => ?_
        rcases hcase k with ⟨-, h4, h5⟩ | ⟨-, h4, h5⟩ <;> omega
      set X := ∑ k ∈ Finset.Icc a b, d k
      set Y := ∑ k ∈ Finset.Icc a b, dl k
      rcases eq_or_ne X 0 with h0 | h0
      · rw [h0]; positivity
      · have h3 : Y ≠ 0 := by
          rintro h3
          have h4 : X ≤ 1 := by nlinarith
          have h5 : -1 ≤ X := by nlinarith
          omega
        have : 0 < Y ^ 2 := by positivity
        linarith
    have hstrict : (∑ k ∈ Finset.Icc i j, d k) ^ 2 < (∑ k ∈ Finset.Icc i j, dl k) ^ 2 := by
      have h1 : (∑ k ∈ Finset.Icc i j, d k) ^ 2 ≤ 1 := sum_Icc_altSum c i j
      have h2 : ∑ k ∈ Finset.Icc i j, dl k = dl i + dl j := by
        refine Finset.sum_eq_add i j hij.ne ?_ ?_ ?_
        · intro k hk hk'
          rw [Finset.mem_Icc] at hk
          have h3 := hbet k (lt_of_le_of_ne hk.1 (Ne.symm hk'.1)) (lt_of_le_of_ne hk.2 hk'.2)
          have h4 : B.p k (u k) = B.p k (v k) := by simpa using h3
          simp [hdl, ty, h4]
        · intro hh; exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hij.le⟩) hh
        · intro hh; exact absurd (Finset.mem_Icc.2 ⟨hij.le, le_rfl⟩) hh
      have h3 : dl i = dl j ∧ (dl i = 1 ∨ dl i = -1) := by
        have hi : B.p i (u i) ≠ B.p i (v i) := by simpa using hi
        have hj : B.p j (u j) ≠ B.p j (v j) := by simpa using hj
        have hteq : B.p i (u i) = B.p j (u j) := hteq
        simp only [hdl, ty]
        cases h5 : B.p i (u i) <;> cases h6 : B.p i (v i) <;> cases h7 : B.p j (u j) <;>
          cases h8 : B.p j (v j) <;> simp_all
      rw [h2, ← h3.1]
      rcases h3.2 with h4 | h4 <;> rw [h4] <;> linarith
    refine Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b _ => ?_)
      ⟨i, Finset.mem_univ i, Finset.sum_lt_sum (fun b _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩⟩
    · exact add_le_add_right (hle a b) _
    · exact add_le_add_right (hle i b) _
    · exact add_lt_add_right hstrict _
  obtain ⟨hu', hv'⟩ := hsw.mem hu hv
  obtain ⟨-, -, h3, -⟩ := comparison_pair h hu' hv' hsw.sum
  have h4 := h3 (by rw [hsw.norm, hsw.P]; ring) (by rw [hsw.P]; ring)
  have h5 : ((B.F u' + B.F v' : ℤ) : ℝ) < ((B.F u + B.F v : ℤ) : ℝ) := by exact_mod_cast hF
  linarith

/-- **A common sign.** If `σ` makes the value of the linear form on `v - u` nonnegative, no pair
of sites that ties with `u, v` through order two has a larger signed value. -/
theorem sign_le {u v u' v' : Sp V r} (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), B.family.Meet δ u v)
    (hu : u' ∈ B.family.Z) (hv : v' ∈ B.family.Z) (hsum : u' + v' = u + v)
    (hnorm : ‖u'‖ ^ 2 + ‖v'‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2) (hP : B.P u' + B.P v' = B.P u + B.P v)
    (hF : B.F u' + B.F v' = B.F u + B.F v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h0 : 0 ≤ σ * B.lin (v - u)) : σ * B.lin (v' - u') ≤ σ * B.lin (v - u) := by
  obtain ⟨-, -, -, h4⟩ := comparison_pair h hu hv hsum
  have h5 := h4 (by rw [hnorm, hP]; ring) (by rw [hP]; ring) (by rw [hF]; ring)
  refine le_of_sq_le_sq ?_ h0
  rcases hσ with rfl | rfl <;> linarith

/-- Replace block `i`. -/
def setBlock (u : Sp V r) (i : Fin r) (s : V) : Sp V r :=
  WithLp.toLp 2 (Function.update (fun k => u k) i s)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem setBlock_self (u : Sp V r) (i : Fin r) (s : V) : setBlock u i s i = s := by
  simp [setBlock]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem setBlock_ne (u : Sp V r) {i k : Fin r} (hk : k ≠ i) (s : V) : setBlock u i s k = u k := by
  simp [setBlock, hk]

theorem setBlock_mem {u : Sp V r} (hu : u ∈ B.family.Z) {i : Fin r} {s : V} (hs : s ∈ B.S i) :
    setBlock u i s ∈ B.family.Z := by
  intro k
  rcases eq_or_ne k i with rfl | hk
  · rwa [setBlock_self]
  · rw [setBlock_ne u hk]; exact hu k

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem sum_setBlock {M : Type*} [AddCommGroup M] (f : Fin r → V → M) (u : Sp V r) (i : Fin r)
    (s : V) : ∑ k, f k (setBlock u i s k) = ∑ k, f k (u k) + (f i s - f i (u i)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k => f k (u k)) (Finset.mem_univ i), setBlock_self,
    Finset.sum_congr rfl fun k hk => by rw [setBlock_ne u (Finset.ne_of_mem_erase hk)]]
  abel

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem norm_setBlock (u : Sp V r) (i : Fin r) (s : V) :
    ‖setBlock u i s‖ ^ 2 = ‖u‖ ^ 2 + (‖s‖ ^ 2 - ‖u i‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact sum_setBlock (fun _ x => ‖x‖ ^ 2) u i s

omit [FiniteDimensional ℝ V] in
theorem P_setBlock (u : Sp V r) (i : Fin r) (s : V) :
    B.P (setBlock u i s) = B.P u + (B.ty i s - B.ty i (u i)) :=
  sum_setBlock B.ty u i s

omit [FiniteDimensional ℝ V] in
theorem lin_setBlock (u : Sp V r) (i : Fin r) (s : V) :
    B.lin (setBlock u i s) = B.lin u + (B.L i s - B.L i (u i)) :=
  sum_setBlock (fun k x => B.L k x) u i s

omit [FiniteDimensional ℝ V] in
theorem F_setBlock (u : Sp V r) (i : Fin r) {s : V} (hs : B.p i s = B.p i (u i)) :
    B.F (setBlock u i s) = B.F u := by
  have : ∀ k, B.ty k (setBlock u i s k) = B.ty k (u k) := by
    intro k
    rcases eq_or_ne k i with rfl | hk
    · rw [setBlock_self, ty, ty, hs]
    · rw [setBlock_ne u hk]
  simp only [F, this]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem setBlock_add (u v : Sp V r) (i : Fin r) {s t : V} (h : s + t = u i + v i) :
    setBlock u i s + setBlock v i t = u + v := by
  ext k
  rcases eq_or_ne k i with rfl | hk
  · rw [PiLp.add_apply, setBlock_self, setBlock_self, h, PiLp.add_apply]
  · rw [PiLp.add_apply, setBlock_ne u hk, setBlock_ne v hk, PiLp.add_apply]

/-- Replacing one block of both sites, keeping the sum: the first two orders. -/
theorem replace_block {u v : Sp V r} (hu : u ∈ B.family.Z) (hv : v ∈ B.family.Z)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), B.family.Meet δ u v) (i : Fin r) {s t : V} (hs : s ∈ B.S i)
    (ht : t ∈ B.S i) (hsum : s + t = u i + v i) :
    0 ≤ ‖s‖ ^ 2 + ‖t‖ ^ 2 - (‖u i‖ ^ 2 + ‖v i‖ ^ 2) +
        B.c₀ * ((B.ty i s + B.ty i t : ℤ) - (B.ty i (u i) + B.ty i (v i) : ℤ)) ∧
      (‖s‖ ^ 2 + ‖t‖ ^ 2 - (‖u i‖ ^ 2 + ‖v i‖ ^ 2) +
        B.c₀ * ((B.ty i s + B.ty i t : ℤ) - (B.ty i (u i) + B.ty i (v i) : ℤ)) = 0 →
      0 ≤ B.c₁ * ((B.ty i s + B.ty i t : ℤ) - (B.ty i (u i) + B.ty i (v i) : ℤ))) := by
  obtain ⟨h1, h2, -, -⟩ := comparison_pair h (setBlock_mem hu hs) (setBlock_mem hv ht)
    (setBlock_add u v i hsum)
  rw [norm_setBlock, norm_setBlock, P_setBlock, P_setBlock] at h1 h2
  push_cast at h1 h2 ⊢
  refine ⟨by linarith, fun h3 => ?_⟩
  have := h2 (by linarith)
  linarith

/-- Replacing one block of both sites by blocks of the same types and total squared length
cannot increase the signed value of the linear form. -/
theorem replace_sign {u v : Sp V r} (hu : u ∈ B.family.Z) (hv : v ∈ B.family.Z)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), B.family.Meet δ u v) (i : Fin r) {s t : V} (hs : s ∈ B.S i)
    (ht : t ∈ B.S i) (hsum : s + t = u i + v i) (hps : B.p i s = B.p i (u i))
    (hpt : B.p i t = B.p i (v i)) (hn : ‖s‖ ^ 2 + ‖t‖ ^ 2 = ‖u i‖ ^ 2 + ‖v i‖ ^ 2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h0 : 0 ≤ σ * B.lin (v - u)) :
    σ * B.L i (t - s) ≤ σ * B.L i (v i - u i) := by
  have h1 := sign_le h (setBlock_mem hu hs) (setBlock_mem hv ht) (setBlock_add u v i hsum)
    (by rw [norm_setBlock, norm_setBlock]; linarith)
    (by rw [P_setBlock, P_setBlock]; simp [ty, hps, hpt])
    (by rw [F_setBlock u i hps, F_setBlock v i hpt]) hσ h0
  rw [map_sub, map_sub, lin_setBlock, lin_setBlock] at h1
  rw [map_sub, map_sub]
  linarith

/-- The value of the linear form on all blocks that change their type. -/
noncomputable def changeSum (u v : Sp V r) : ℝ :=
  ∑ i, if B.p i (u i) != B.p i (v i) then B.L i (v i - u i) else 0

/-- Exchanging all blocks that change their type shows that their signed sum is nonnegative. -/
theorem changeSum_nonneg {u v : Sp V r} (hu : u ∈ B.family.Z) (hv : v ∈ B.family.Z)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), B.family.Meet δ u v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h0 : 0 ≤ σ * B.lin (v - u)) : 0 ≤ σ * B.changeSum u v := by
  let u' : Sp V r := WithLp.toLp 2 fun k => if B.p k (u k) != B.p k (v k) then v k else u k
  let v' : Sp V r := WithLp.toLp 2 fun k => if B.p k (u k) != B.p k (v k) then u k else v k
  have hsw : Swapped u v u' v' := by
    intro k
    by_cases hk : (B.p k (u k) != B.p k (v k)) = true
    · exact Or.inr ⟨ite_eq_left hk, ite_eq_left hk⟩
    · exact Or.inl ⟨ite_eq_right hk, ite_eq_right hk⟩
  have hty : (∀ k, B.ty k (u' k) = B.ty k (v k)) ∧ ∀ k, B.ty k (v' k) = B.ty k (u k) := by
    constructor <;> intro k <;> by_cases hk : (B.p k (u k) != B.p k (v k)) = true
    · rw [show u' k = v k from ite_eq_left hk]
    · rw [show u' k = u k from ite_eq_right hk]
      have : B.p k (u k) = B.p k (v k) := by simpa using hk
      simp [ty, this]
    · rw [show v' k = u k from ite_eq_left hk]
    · rw [show v' k = v k from ite_eq_right hk]
      have : B.p k (u k) = B.p k (v k) := by simpa using hk
      simp [ty, this]
  obtain ⟨hu', hv'⟩ := hsw.mem hu hv
  have h1 := sign_le h hu' hv' hsw.sum hsw.norm hsw.P
    (by simp only [F, hty.1, hty.2]; rw [add_comm]) hσ h0
  have h2 : B.lin (v' - u') = B.lin (v - u) - 2 * B.changeSum u v := by
    rw [lin_apply, lin_apply, changeSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PiLp.sub_apply, PiLp.sub_apply]
    by_cases hk : (B.p k (u k) != B.p k (v k)) = true
    · rw [show u' k = v k from ite_eq_left hk, show v' k = u k from ite_eq_left hk,
        ite_eq_left hk, map_sub, map_sub]
      ring
    · rw [show u' k = u k from ite_eq_right hk, show v' k = v k from ite_eq_right hk,
        ite_eq_right hk]
      ring
  rw [h2, mul_sub] at h1
  linarith

/-- At `ε = 0` the blocks are independent: each block of a minimizer minimizes. -/
theorem block_minimal {u x : Sp V r} (hu : u ∈ B.family.Z)
    (h : ∀ w ∈ B.family.Z, ‖u - x‖ ^ 2 + B.family.a u ≤ ‖w - x‖ ^ 2 + B.family.a w) (i : Fin r)
    {s : V} (hs : s ∈ B.S i) :
    ‖u i - x i‖ ^ 2 + B.c₀ * B.ty i (u i) ≤ ‖s - x i‖ ^ 2 + B.c₀ * B.ty i s := by
  have h1 := h _ (setBlock_mem hu hs)
  have h2 : setBlock u i s - x = setBlock (u - x) i (s - x i) := by
    ext k
    rcases eq_or_ne k i with rfl | hk
    · rw [PiLp.sub_apply, setBlock_self, setBlock_self]
    · rw [PiLp.sub_apply, setBlock_ne _ hk, setBlock_ne _ hk, PiLp.sub_apply]
  rw [h2, norm_setBlock] at h1
  change _ + B.c₀ * ((B.P u : ℤ) : ℝ) ≤ _ + B.c₀ * ((B.P (setBlock u i s) : ℤ) : ℝ) at h1
  rw [P_setBlock, PiLp.sub_apply] at h1
  push_cast at h1
  linarith

/-- If negation preserves the blocks and their types and twice each block is a period, every cell
is symmetric about its site. -/
theorem allSymmetric (hneg : ∀ i, ∀ s ∈ B.S i, -s ∈ B.S i) (hp : ∀ i s, B.p i (-s) = B.p i s)
    (h2 : ∀ i, ∀ s ∈ B.S i, (2 : ℝ) • s ∈ Submodule.span ℤ (range B.b)) (ε : ℝ) :
    AllSymmetric (B.family.cells ε) := by
  rintro _ ⟨z, hz, rfl⟩
  have hper : (2 : ℝ) • z ∈ Submodule.span ℤ (range B.family.b) := by
    let e : V → Fin r → Sp V r := fun x i => WithLp.toLp 2 (Pi.single i x)
    have h3 : ∀ i, ∀ x ∈ Submodule.span ℤ (range B.b),
        e x i ∈ Submodule.span ℤ (range B.family.b) := by
      intro i x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        refine Submodule.subset_span ⟨⟨i, k⟩, ?_⟩
        simp [family, e, Pi.basis_apply]
      | zero =>
        have : e 0 i = 0 := by
          ext k; rcases eq_or_ne k i with rfl | hk <;> simp [e, *]
        rw [this]; exact zero_mem _
      | add x y _ _ hx hy =>
        have : e (x + y) i = e x i + e y i := by
          ext k; rcases eq_or_ne k i with rfl | hk <;> simp [e, *]
        rw [this]; exact add_mem hx hy
      | smul n x _ hx =>
        have : e (n • x) i = n • e x i := by
          ext k; rcases eq_or_ne k i with rfl | hk <;> simp [e, *]
        rw [this]
        exact Submodule.smul_mem _ _ hx
    have h4 : (2 : ℝ) • z = ∑ i, e ((2 : ℝ) • z i) i := by
      ext k
      simp [e, Finset.sum_apply, Pi.single_apply]
    rw [h4]
    exact sum_mem fun i _ => h3 i _ (h2 i _ (hz i))
  have hnegZ : ∀ w ∈ B.family.Z, -w ∈ B.family.Z := fun w hw i => hneg i _ (hw i)
  have hcost : ∀ x w, B.family.cost ε (-x) (-w) = B.family.cost ε x w := by
    intro x w
    have hty : ∀ i, B.ty i ((-w) i) = B.ty i (w i) := fun i => by
      rw [PiLp.neg_apply, ty, ty, hp]
    have h5 : -w - -x = -(w - x) := by abel
    simp only [CostFamily.cost, family, pert, P, F, hty, h5, norm_neg, map_neg, neg_sq]
  have hsub : ∀ w : Sp V r, (2 : ℝ) • z - w = -w + (2 : ℝ) • z := fun w => by abel
  refine ⟨z, fun x hx => CostFamily.cell_symmetric (fun w hw => ?_) (fun x w _ => ?_) hz hx⟩
  · rw [hsub]
    exact ((B.family.period_mem hper).1 _).2 (hnegZ w hw)
  · rw [hsub, hsub, B.family.cost_add hper, hcost]

end BlockData

end ErdosRogersStarNumber
