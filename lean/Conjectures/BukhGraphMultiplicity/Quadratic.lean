import Conjectures.BukhGraphMultiplicity.Representable
import Mathlib.Data.Matrix.Block

/-!
# The quadratic case

All totally real quadratic integers are representable. In degree two the deficit is bounded when
the conjugates sum to `-2`, `-1` or `0`, and otherwise it has order `√n`.
-/

namespace BukhGraphMultiplicity

open Matrix Finset Polynomial

variable {μ : ℝ}

/-- Square matrices with entries `0, 1, -1` and `W Wᵀ = b I`. -/
theorem exists_weighing (b : ℕ) (hb : 1 ≤ b) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι) (W : Matrix ι ι ℤ),
      (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧ W * Wᵀ = (b : ℤ) • 1 ∧
      Wᵀ * W = (b : ℤ) • 1 := by
  induction b, hb using Nat.le_induction with
  | base =>
    exact ⟨Unit, inferInstance, inferInstance, inferInstance, 1,
      fun i j => by simp, by simp, by simp⟩
  | succ b _ ih =>
    obtain ⟨ι, _, _, _, W, hW, h1, h2⟩ := ih
    refine ⟨ι ⊕ ι, inferInstance, inferInstance, inferInstance, fromBlocks W 1 1 (-Wᵀ), ?_, ?_, ?_⟩
    · rintro (i | i) (j | j)
      · exact hW i j
      · simp only [fromBlocks_apply₁₂, one_apply]; split_ifs <;> simp
      · simp only [fromBlocks_apply₂₁, one_apply]; split_ifs <;> simp
      · simp only [fromBlocks_apply₂₂, Matrix.neg_apply, transpose_apply]
        rcases hW j i with h | h | h <;> simp [h]
    · rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
      simp only [transpose_neg, transpose_transpose, transpose_one, Matrix.mul_one, Matrix.one_mul,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, h1, h2, smul_zero]
      push_cast
      congr 1 <;> module
    · rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
      simp only [transpose_neg, transpose_transpose, transpose_one, Matrix.mul_one, Matrix.one_mul,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, h1, h2, smul_zero]
      push_cast
      congr 1 <;> module

/-- In degree two the sum of the conjugates is an integer and the number satisfies the
corresponding quadratic equation. -/
theorem exists_quadratic (h : TotallyRealInt μ) (hd : deg μ = 2) :
    ∃ T b : ℤ, conjTrace μ = T ∧ 0 < T ^ 2 + 4 * b ∧ μ ≠ 0 ∧ μ ≠ T ∧
      ∀ z : ℝ, aeval z (minpoly ℚ μ) = 0 ↔ z ^ 2 = T * z + b := by
  obtain ⟨e, r, hr⟩ := h.exists_conj
  obtain rfl : e = 1 := by have := hr.deg_eq; omega
  set f := minpoly ℤ μ
  have hp : ∀ j, r j ^ 2 = -(f.coeff 0 + f.coeff 1 * r j) := fun j => by
    have := hr.roots.pow_eq j
    simpa [Fin.sum_univ_two] using this
  have hne : r 0 ≠ r 1 := fun h => by simpa using hr.mono.injective h
  have hsum : r 0 + r 1 = -(f.coeff 1 : ℝ) := by
    have h1 : (r 0 - r 1) * (r 0 + r 1 + f.coeff 1) = 0 := by linear_combination hp 0 - hp 1
    linarith [(mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne)]
  have hprod : r 0 * r 1 = f.coeff 0 := by
    linear_combination (-1 : ℝ) * hp 0 + r 0 * hsum
  have hnotint : ∀ c : ℤ, μ ≠ c := fun c hc => by
    have h1 : (c : ℝ) = algebraMap ℚ ℝ (c : ℚ) := by simp
    rw [deg, hc, h1, minpoly.eq_X_sub_C, natDegree_X_sub_C] at hd
    omega
  refine ⟨-f.coeff 1, -f.coeff 0, ?_, ?_, by simpa using hnotint 0, hnotint _, fun z => ?_⟩
  · rw [hr.conjTrace_eq, Fin.sum_univ_two, hsum]; push_cast; ring
  · have h1 : ((-f.coeff 1) ^ 2 + 4 * (-f.coeff 0) : ℝ) = (r 0 - r 1) ^ 2 := by
      rw [← hsum, ← hprod]; ring
    have h2 : (0 : ℝ) < (r 0 - r 1) ^ 2 := by
      have := sub_ne_zero.2 hne
      positivity
    rw [← h1] at h2
    exact_mod_cast h2
  · rw [hr.iff]
    constructor
    · rintro ⟨j, rfl⟩
      rw [hp]; push_cast; ring
    · intro hz
      push_cast at hz
      have : (z - r 0) * (z - r 1) = 0 := by
        linear_combination hz + hprod - z * hsum
      rcases mul_eq_zero.1 this with h | h
      · exact ⟨0, by linarith⟩
      · exact ⟨1, by linarith⟩

/-- The symmetric integer matrix with `H² = T H + b`. -/
def quadMat {ι : Type} [DecidableEq ι] (W : Matrix ι ι ℤ) (T : ℤ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ :=
  fromBlocks 0 W Wᵀ (T • 1)

theorem quadMat_isSymm {ι : Type} [DecidableEq ι] (W : Matrix ι ι ℤ) (T : ℤ) :
    (quadMat W T).IsSymm := by
  rw [quadMat, Matrix.IsSymm, fromBlocks_transpose, transpose_zero, transpose_transpose,
    transpose_smul, transpose_one]

theorem quadMat_sq {ι : Type} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℤ} {T b : ℤ}
    (h1 : W * Wᵀ = b • 1) (h2 : Wᵀ * W = b • 1) :
    quadMat W T * quadMat W T = T • quadMat W T + b • 1 := by
  rw [quadMat, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_smul,
    fromBlocks_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, h1, h2, zero_add, add_zero, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_zero]
  congr 1
  module

theorem mult_pos_iff {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {z : ℝ} :
    0 < mult A z ↔ ∃ x ≠ 0, A *ᵥ x = z • x := by
  rw [mult, Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.1, fun h => hx (Subtype.ext h), mem_eigenspace.1 x.2⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, mem_eigenspace.2 h⟩, fun h' => hx (congrArg Subtype.val h')⟩

theorem representable_of_type {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℤ) (hH : H.IsSymm)
    (h : ∀ z : ℝ, 0 < mult (H.map (Int.cast : ℤ → ℝ)) z → aeval z (minpoly ℚ μ) = 0) :
    Representable μ := by
  let ε := Fintype.equivFin ι
  refine ⟨Fintype.card ι, H.submatrix ε.symm ε.symm, Fintype.card_pos, ?_, fun z hz => h z ?_⟩
  · ext i j; exact congrFun (congrFun hH (ε.symm i)) (ε.symm j)
  · rwa [← Matrix.submatrix_map, mult_reindex ε] at hz

/-- Integer translates of representable numbers are representable. -/
theorem Representable.add_int (h : Representable μ) (c : ℤ) : Representable (μ + c) := by
  obtain ⟨n, H, hn, hH, hc⟩ := h
  refine ⟨n, H + c • 1, hn, ?_, fun z hz => ?_⟩
  · unfold Matrix.IsSymm; rw [transpose_add, hH.eq, transpose_smul, transpose_one]
  · rw [aeval_minpoly_add]
    refine hc _ (mult_pos_iff.2 ?_)
    obtain ⟨x, hx, hxz⟩ := mult_pos_iff.1 hz
    refine ⟨x, hx, ?_⟩
    have h1 : (H + c • (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.cast : ℤ → ℝ) =
        H.map (Int.cast : ℤ → ℝ) + (c : ℝ) • 1 := by
      ext i j
      rw [map_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        one_apply, one_apply, map_apply]
      split_ifs <;> simp
    rw [h1, add_mulVec, smul_mulVec, one_mulVec] at hxz
    rw [sub_smul, ← hxz]; abel

theorem quad_data (h : TotallyRealInt μ) (hd : deg μ = 2)
    (hT : conjTrace μ = 0 ∨ conjTrace μ = -1) :
    ∃ (T : ℤ) (b : ℕ), 1 ≤ b ∧ (T = 0 ∨ T = -1) ∧ μ ≠ 0 ∧
      ∀ z : ℝ, aeval z (minpoly ℚ μ) = 0 ↔ z ^ 2 = T * z + b := by
  obtain ⟨T, b, h1, h2, h3, h4, h5⟩ := exists_quadratic h hd
  have hT' : T = 0 ∨ T = -1 := by
    rw [h1] at hT
    rcases hT with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hb : 1 ≤ b := by
    have hb0 : 0 ≤ b := by rcases hT' with rfl | rfl <;> omega
    rcases hb0.lt_or_eq with h | h
    · omega
    · exfalso
      have h6 := (h5 μ).1 (minpoly.aeval ℚ μ)
      rw [← h] at h6
      have h7 : μ * (μ - T) = 0 := by push_cast at h6; linear_combination h6
      rcases mul_eq_zero.1 h7 with h | h
      · exact h3 h
      · exact h4 (by linarith)
  refine ⟨T, b.toNat, by omega, hT', h3, fun z => ?_⟩
  rw [h5]
  have : ((b.toNat : ℕ) : ℝ) = b := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ b)
  rw [this]

/-- Every totally real quadratic integer is representable. -/
theorem representable_of_deg_two (h : TotallyRealInt μ) (hd : deg μ = 2) : Representable μ := by
  -- the case of trace `0` or `-1`
  have key : ∀ {ν : ℝ}, TotallyRealInt ν → deg ν = 2 → conjTrace ν = 0 ∨ conjTrace ν = -1 →
      Representable ν := fun {ν} hν hdν hTν => by
    obtain ⟨T, b, hb, hT, -, hroot⟩ := quad_data hν hdν hTν
    obtain ⟨ι, _, _, _, W, -, hW1, hW2⟩ := exists_weighing b hb
    refine representable_of_type (quadMat W T) (quadMat_isSymm W T) fun z hz => ?_
    obtain ⟨x, hx, hxz⟩ := mult_pos_iff.1 hz
    rw [hroot]
    have h1 := congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ => M.map (Int.cast : ℤ → ℝ) *ᵥ x)
      (quadMat_sq (T := T) hW1 hW2)
    have h2 : (T • quadMat W T + (b : ℤ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)).map (Int.cast : ℤ → ℝ) =
        (T : ℝ) • (quadMat W T).map (Int.cast : ℤ → ℝ) + (b : ℝ) • 1 := by
      ext i j
      rw [map_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply, map_apply]
      split_ifs <;> simp
    simp only [cast_mul, h2, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hxz,
      mulVec_smul] at h1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h3 := congrFun h1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3
    refine mul_right_cancel₀ hi ?_
    linear_combination h3
  obtain ⟨T, b, hT, -⟩ := exists_quadratic h hd
  have h1 := conjTrace_add_int h (-((T + 1) / 2))
  rw [hT, hd] at h1
  have h2 := key (h.add_int (-((T + 1) / 2))) (by rw [deg_add_int, hd]) (by
    rw [h1]
    have : T + 2 * -((T + 1) / 2) = 0 ∨ T + 2 * -((T + 1) / 2) = -1 := by omega
    exact_mod_cast this)
  have h3 := h2.add_int ((T + 1) / 2)
  push_cast at h3
  simpa using h3

/-- The graph with adjacency matrix `I ⊗ H + J ⊗ C`, where `C` marks the entries `-1` of `H`. -/
def copiesGraph {κ : Type} [DecidableEq κ] (H : Matrix κ κ ℤ) (hH : H.IsSymm)
    (h0 : ∀ a, H a a ≠ 1) (t : ℕ) : SimpleGraph (Fin t × κ) where
  Adj u v := (u.1 = v.1 ∧ H u.2 v.2 = 1) ∨ (u.1 ≠ v.1 ∧ H u.2 v.2 = -1)
  symm := ⟨fun u v h => by rw [← hH.apply v.2 u.2, eq_comm (a := v.1), ne_comm (a := v.1)]; exact h⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · exact h0 _ h.2
    · exact h.1 rfl⟩

theorem copies_mult {κ : Type} [Fintype κ] [DecidableEq κ] (H : Matrix κ κ ℤ) (hH : H.IsSymm)
    (h0 : ∀ a, H a a ≠ 1) (h01 : ∀ a b, H a b = 0 ∨ H a b = 1 ∨ H a b = -1) (t : ℕ) (μ : ℝ) :
    t * mult (H.map (Int.cast : ℤ → ℝ)) μ ≤
      Es (t * Fintype.card κ) μ + mult (H.map (Int.cast : ℤ → ℝ)) μ := by
  classical
  let E := Module.End.eigenspace (toLin' (H.map (Int.cast : ℤ → ℝ))) μ
  let Λ : (Fin t → E) →ₗ[ℝ] E := ∑ i, LinearMap.proj i
  have hΛ : ∀ x, Λ x = ∑ i, x i := fun x => by simp [Λ]
  have hfr : t * mult (H.map (Int.cast : ℤ → ℝ)) μ ≤
      Module.finrank ℝ (LinearMap.ker Λ) + mult (H.map (Int.cast : ℤ → ℝ)) μ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Λ
    have h2 : Module.finrank ℝ (LinearMap.range Λ) ≤ mult (H.map (Int.cast : ℤ → ℝ)) μ :=
      Submodule.finrank_le _
    have h3 : Module.finrank ℝ (Fin t → E) = t * mult (H.map (Int.cast : ℤ → ℝ)) μ := by
      rw [Module.finrank_pi_fintype]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rfl
    omega
  refine hfr.trans (Nat.add_le_add_right ?_ _)
  have hEs := graphMult_le_Es (copiesGraph H hH h0 t) μ
  rw [Fintype.card_prod, Fintype.card_fin] at hEs
  refine le_trans ?_ hEs
  rw [graphMult_def]
  let L : LinearMap.ker Λ →ₗ[ℝ] (Fin t × κ → ℝ) :=
    { toFun := fun x u => (x.1 u.1).1 u.2
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hL : ∀ x u, L x u = (x.1 u.1).1 u.2 := fun _ _ => rfl
  refine le_mult_of_injective (V := LinearMap.ker Λ) L (fun x y hxy => ?_) fun x => ?_
  · exact Subtype.ext (funext fun p => Subtype.ext (funext fun i => congrFun hxy (p, i)))
  have hz : ∀ a, ∑ i, (x.1 i).1 a = 0 := fun a => by
    have h1 := LinearMap.mem_ker.1 x.2
    rw [hΛ] at h1
    have h2 := congrFun (congrArg Subtype.val h1) a
    rw [Submodule.coe_sum, Finset.sum_apply] at h2
    exact h2
  funext ⟨i, a⟩
  have hev := congrFun (mem_eigenspace.1 (x.1 i).2) a
  rw [Pi.smul_apply, hL, ← Pi.smul_apply, ← hev]
  simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Fintype.sum_prod_type, map_apply, hL]
  have hent : ∀ j b, (if (copiesGraph H hH h0 t).Adj (i, a) (j, b) then 1 else 0 : ℝ) =
      (if i = j then (H a b : ℝ) else 0) + if H a b = -1 then 1 else 0 := fun j b => by
    have hadj : (copiesGraph H hH h0 t).Adj (i, a) (j, b) ↔
      ((i = j ∧ H a b = 1) ∨ (i ≠ j ∧ H a b = -1)) := Iff.rfl
    simp only [hadj]
    by_cases hij : i = j <;> rcases h01 a b with h | h | h <;> simp [hij, h]
  simp only [hent, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j, ∑ b, (if H a b = -1 then 1 else 0 : ℝ) * (x.1 j).1 b = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.mul_sum, hz, mul_zero]
  rw [h1, add_zero, Finset.sum_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro j _ hj
    simp [hj.symm]

/-- Bounded deficit for trace `0` or `-1`. -/
theorem deficit_bounded_aux (h : TotallyRealInt μ) (hd : deg μ = 2)
    (hT : conjTrace μ = 0 ∨ conjTrace μ = -1) : ∃ C : ℝ, ∀ n : ℕ, deficit μ n ≤ C := by
  obtain ⟨T, b, hb, hT', hμ0, hroot⟩ := quad_data h hd hT
  obtain ⟨ι, _, _, _, W, hW, hW1, hW2⟩ := exists_weighing b hb
  set H := quadMat W T with hH
  have hHs : H.IsSymm := quadMat_isSymm W T
  have hμ2 : μ ^ 2 = T * μ + b := (hroot μ).1 (minpoly.aeval ℚ μ)
  have hmult : Fintype.card ι ≤ mult (H.map (Int.cast : ℤ → ℝ)) μ := by
    let L : (ι → ℝ) →ₗ[ℝ] (ι ⊕ ι → ℝ) :=
      { toFun := fun y => Sum.elim (W.map (Int.cast : ℤ → ℝ) *ᵥ y) (μ • y)
        map_add' := fun x y => by
          ext (i | i)
          · simp [mulVec_add]
          · simp
        map_smul' := fun c x => by
          ext (i | i)
          · simp [mulVec_smul]
          · simp; ring }
    have hL : ∀ y, L y = Sum.elim (W.map (Int.cast : ℤ → ℝ) *ᵥ y) (μ • y) := fun _ => rfl
    have h1 := le_mult_of_injective (A := H.map (Int.cast : ℤ → ℝ)) (μ := μ) L (fun x y hxy => ?_)
      fun y => ?_
    · simpa using h1
    · funext i
      have := congrFun hxy (Sum.inr i)
      simpa [hL, hμ0] using this
    · have h2 : (Wᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ (W.map (Int.cast : ℤ → ℝ) *ᵥ y) = (b : ℝ) • y := by
        rw [mulVec_mulVec, ← cast_mul, hW2]
        have : ((b : ℤ) • (1 : Matrix ι ι ℤ)).map (Int.cast : ℤ → ℝ) = (b : ℝ) • 1 := by
          ext i j
          rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
          split_ifs <;> simp
        rw [this, smul_mulVec, one_mulVec]
      have h3 : (T • (1 : Matrix ι ι ℤ)).map (Int.cast : ℤ → ℝ) = (T : ℝ) • 1 := by
        ext i j
        rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
        split_ifs <;> simp
      rw [hL, hH, quadMat, fromBlocks_map, fromBlocks_mulVec, h3]
      ext (i | i)
      · simp [mulVec_smul]
      · simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, h2, Pi.add_apply,
          smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
        linear_combination (-(y i)) * hμ2
  have h0 : ∀ a, H a a ≠ 1 := by
    rintro (a | a)
    · simp [hH, quadMat]
    · rcases hT' with rfl | rfl <;> simp [hH, quadMat]
  have h01 : ∀ a b, H a b = 0 ∨ H a b = 1 ∨ H a b = -1 := by
    rintro (a | a) (b | b)
    · simp [hH, quadMat]
    · exact hW a b
    · exact hW b a
    · by_cases hab : a = b <;> rcases hT' with rfl | rfl <;> simp [hH, quadMat, hab]
  set w := Fintype.card ι with hw
  have hw0 : 0 < w := Fintype.card_pos
  refine ⟨2 * w, fun n => ?_⟩
  have hcard : Fintype.card (ι ⊕ ι) = 2 * w := by simp [two_mul, hw]
  set t := n / (2 * w) with ht
  have h1 := copies_mult H hHs h0 h01 t μ
  rw [hcard] at h1
  have h2 : t * w ≤ Es (t * (2 * w)) μ + w := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h]; omega
    · obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [ht'] at h1 ⊢
      have h3 : t' * w ≤ t' * mult (H.map (Int.cast : ℤ → ℝ)) μ := Nat.mul_le_mul_left _ hmult
      rw [Nat.succ_mul] at h1 ⊢
      omega
  have h3 : Es (t * (2 * w)) μ ≤ Es n μ := by
    have := (Nat.le_add_right _ _).trans (Es_add_le (t * (2 * w)) (n % (2 * w)) μ)
    rwa [ht, Nat.div_add_mod'] at this
  have h4 : n < t * (2 * w) + 2 * w := Nat.lt_div_mul_add (by omega)
  have h5 : n ≤ 2 * Es n μ + 4 * w := by nlinarith
  have h6 : (n : ℝ) ≤ 2 * Es n μ + 4 * w := by exact_mod_cast h5
  unfold deficit
  rw [hd]; push_cast; linarith

/-- **The quadratic case, bounded.** -/
theorem deficit_bounded (h : TotallyRealInt μ) (hd : deg μ = 2)
    (hT : conjTrace μ = -2 ∨ conjTrace μ = -1 ∨ conjTrace μ = 0) :
    ∃ C : ℝ, ∀ n : ℕ, deficit μ n ≤ C := by
  rcases hT with hT | hT | hT
  · obtain ⟨C, hC⟩ := deficit_bounded_aux h.compl (by rw [deg_compl, hd])
      (by left; rw [conjTrace_compl h, hd, hT]; norm_num)
    exact ⟨C + 1, fun n => (deficit_le_compl μ n).trans (by linarith [hC n])⟩
  · exact deficit_bounded_aux h hd (Or.inr hT)
  · exact deficit_bounded_aux h hd (Or.inl hT)

/-- **The quadratic case, unbounded.** -/
theorem deficit_isTheta_of_deg_two (h : TotallyRealInt μ) (hd : deg μ = 2)
    (hT : ¬ (conjTrace μ = -2 ∨ conjTrace μ = -1 ∨ conjTrace μ = 0)) :
    deficit μ =Θ[Filter.atTop] fun n : ℕ => √(n : ℝ) := by
  refine deficit_isTheta_sqrt h ?_ (representable_of_deg_two h hd)
  obtain ⟨T, b, hTe, -⟩ := exists_quadratic h hd
  rw [hTe] at hT ⊢
  rw [hd]
  have h1 : ¬ (T = -2 ∨ T = -1 ∨ T = 0) := by exact_mod_cast hT
  have h2 : 0 < T ∨ T < -2 := by omega
  exact_mod_cast h2

end BukhGraphMultiplicity
