import Conjectures.ErdosRogersStarNumber.EightCount
import Conjectures.ErdosRogersStarNumber.Prism

/-!
# Centrally symmetric tilings below the conjectured star number

The eight-dimensional blocks give an exponential saving, and with eight blocks a tiling of
`ℝ^64` below the conjectured bound. Staggered prisms extend both to all larger dimensions.
-/

open Set Metric Topology Pointwise Filter

namespace ErdosRogersStarNumber

namespace CostFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {κ : Type*} [Finite κ] (C : CostFamily E κ)

/-- A continuous function that vanishes at all limiting minimizing points of a site is small on its
cell. -/
theorem eventually_small {z : E} (hz : z ∈ C.Z) {π : E → ℝ} (hπ : Continuous π)
    (h : ∀ x, (∀ w ∈ C.Z, ‖z - x‖ ^ 2 + C.a z ≤ ‖w - x‖ ^ 2 + C.a w) → π x = 0) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ C.cell ε z, π x < ρ := by
  obtain ⟨R, _, hgood⟩ := C.eventually_good
  by_contra hcon
  obtain ⟨ε, hε, hm⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually hgood)
  have h1 : ∀ n, ∃ x ∈ C.cell (ε n) z, ρ ≤ π x := fun n => by
    have := (hm n).1
    push Not at this
    exact this
  choose x hx hxρ using h1
  obtain ⟨x₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall z R).tendsto_subseq
    fun n => (hm n).2.cell_subset hz (hx n)
  have hε' : Tendsto (ε ∘ φ) atTop (𝓝 0) :=
    (hε.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
  have h2 := h x₀ (C.limit_mem hε' hlim fun n => hx _)
  have h3 : ρ ≤ π x₀ :=
    ge_of_tendsto' ((hπ.tendsto x₀).comp hlim) fun n => hxρ _
  linarith

omit [FiniteDimensional ℝ E] in
/-- The cells of a site that is strictly minimal at itself contain a fixed ball. -/
theorem eventually_ball {z : E} (hz : z ∈ C.Z)
    (h : ∀ w ∈ C.Z, ‖w - z‖ ^ 2 + C.a w ≤ C.a z → w = z) :
    ∃ ρ₀ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), closedBall z ρ₀ ⊆ C.cell ε z := by
  obtain ⟨R, _, hgood⟩ := C.eventually_good
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n : ℕ, ∃ ε, 0 < ε ∧ ε < 1 / ((n : ℝ) + 1) ∧ C.Good R ε ∧
      ∃ x ∈ closedBall z (1 / ((n : ℝ) + 1)), x ∉ C.cell ε z := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨ε, h2, h3, h4⟩ :=
      ((hcon _ hn).and_eventually (hgood.and (Ioo_mem_nhdsGT hn))).exists
    exact ⟨ε, h4.1, h4.2, h3, not_subset.1 h2⟩
  choose ε h0 h1 h2 x hx hxz using h1
  choose w hw hxw using fun n => (h2 n).exists_min (x n)
  have hfin : (C.Z ∩ closedBall z (R + 1)).Finite := C.finite_ball z _
  have hmem : ∀ n, w n ∈ C.Z ∩ closedBall z (R + 1) := by
    intro n
    refine ⟨hw n, ?_⟩
    have h3 := (h2 n).radius _ _ (hw n) (hxw n)
    have h4 := hx n
    rw [mem_closedBall, dist_eq_norm] at h4 ⊢
    have h5 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h6 := norm_add_le (w n - x n) (x n - z)
    rw [sub_add_sub_cancel] at h6
    linarith
  obtain ⟨w₁, hw₁, hinf⟩ : ∃ w₁ ∈ C.Z ∩ closedBall z (R + 1), ∃ᶠ n in atTop, w n = w₁ := by
    by_contra hno
    push Not at hno
    have h3 : ∀ᶠ n in atTop, ∀ v ∈ C.Z ∩ closedBall z (R + 1), w n ≠ v :=
      hfin.eventually_all.2 fun v hv => hno v hv
    obtain ⟨n, hn⟩ := h3.exists
    exact hn _ (hmem n) rfl
  obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_frequently_atTop hinf
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hε : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun n => (h0 n).le) (fun n => (h1 n).le) ht
  have hxl : Tendsto x atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => hx n) ht
  have h3 := C.limit_mem (hε.comp hψ.tendsto_atTop) (hxl.comp hψ.tendsto_atTop) (u := w₁)
    fun n => by
      have := hxw (ψ n)
      rwa [hψ' n] at this
  have h4 := h3 z hz
  rw [sub_self, norm_zero] at h4
  have h5 := h w₁ hw₁.1 (by linarith)
  have h6 := hxw (ψ 0)
  rw [hψ' 0, h5] at h6
  exact hxz _ h6

end CostFamily

namespace Eight

/-- The arithmetic behind the exponential bound. -/
theorem geom_aux {c X : ℕ} (h1 : (121 + c) * 121 ≤ X * 204)
    (h0 : 121 ≤ X) (h2 : (121 + c * 2) * 121 ^ 2 ≤ X * 204 ^ 2) (k : ℕ) :
    (121 + c * k) * 121 ^ k ≤ X * 204 ^ k := by
  have key : ∀ k, (121 + c * (k + 2)) * 121 ^ (k + 2) ≤ X * 204 ^ (k + 2) := by
    intro k
    induction k with
    | zero => simpa using h2
    | succ k ih =>
      have h3 : (121 + c * (k + 1 + 2)) * 121 ≤ (121 + c * (k + 2)) * 204 := by nlinarith
      calc (121 + c * (k + 1 + 2)) * 121 ^ (k + 1 + 2) =
            ((121 + c * (k + 1 + 2)) * 121) * 121 ^ (k + 2) := by ring
        _ ≤ ((121 + c * (k + 2)) * 204) * 121 ^ (k + 2) := by gcongr
        _ = ((121 + c * (k + 2)) * 121 ^ (k + 2)) * 204 := by ring
        _ ≤ (X * 204 ^ (k + 2)) * 204 := by gcongr
        _ = _ := by ring
  match k with
  | 0 => simpa using h0
  | 1 => simpa using h1
  | k + 2 => exact key k

/-- The bound behind the exponential estimate, for all powers of the lattice matrix at once. -/
theorem pathCount_le (r : ℕ) (t : Fin r → Bool) (k : ℕ) :
    (121 * pathCount r t (fun i => if t i then 1 else 121) (fun i => if t i then 16 else 2160) false +
        2160 * k * pathCount r t (fun i => if t i then 1 else 121)
          (fun i => if t i then 16 else 2160) true) * 121 ^ k ≤ 121 * 13 * 204 ^ (k + r) ∧
      12 * 121 ^ k * pathCount r t (fun i => if t i then 1 else 121)
        (fun i => if t i then 16 else 2160) true ≤ 13 * 204 ^ (k + r) := by
  induction r generalizing k with
  | zero =>
    have h1 := geom_aux (c := 2160) (X := 121 * 13) (by norm_num) (by norm_num)
      (by norm_num) k
    have h2 : 121 ^ k ≤ 204 ^ k := Nat.pow_le_pow_left (by norm_num) k
    simp only [pathCount, add_zero, mul_one]
    exact ⟨h1, by linarith [Nat.zero_le (204 ^ k)]⟩
  | succ r ih =>
    have e1 : (Fin.tail fun i => if t i then 1 else 121 : Fin r → ℕ) =
        fun i => if Fin.tail t i then 1 else 121 := rfl
    have e2 : (Fin.tail fun i => if t i then 16 else 2160 : Fin r → ℕ) =
        fun i => if Fin.tail t i then 16 else 2160 := rfl
    unfold pathCount
    rw [e1, e2]
    cases h6 : t 0
    · obtain ⟨h1, h2⟩ := ih (Fin.tail t) (k + 1)
      have h7 : k + 1 + r = k + (r + 1) := by ring
      rw [h7] at h1 h2
      set p := pathCount r (Fin.tail t) (fun i => if Fin.tail t i then 1 else 121)
        (fun i => if Fin.tail t i then 16 else 2160) false
      set q := pathCount r (Fin.tail t) (fun i => if Fin.tail t i then 1 else 121)
        (fun i => if Fin.tail t i then 16 else 2160) true
      simp only [h6, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, add_zero]
      constructor
      · refine le_trans (le_of_eq ?_) h1; ring
      · refine le_trans (le_of_eq ?_) h2; ring
    · obtain ⟨h1, h2⟩ := ih (Fin.tail t) 0
      set p := pathCount r (Fin.tail t) (fun i => if Fin.tail t i then 1 else 121)
        (fun i => if Fin.tail t i then 16 else 2160) false
      set q := pathCount r (Fin.tail t) (fun i => if Fin.tail t i then 1 else 121)
        (fun i => if Fin.tail t i then 16 else 2160) true
      simp only [pow_zero, mul_zero, zero_mul, add_zero, mul_one, zero_add] at h1 h2
      simp only [h6, ite_true, Bool.not_true, reduceCtorEq, ite_false, add_zero, one_mul]
      have h3 := geom_aux (c := 34740) (X := 121 * 204) (by norm_num) (by norm_num)
        (by norm_num) k
      have h4 : 121 ^ k ≤ 204 ^ k := Nat.pow_le_pow_left (by norm_num) k
      have hp : p ≤ 13 * 204 ^ r := by linarith
      constructor
      · have h5 : 12 * (121 * p + 2160 * k * (q + 16 * p)) ≤
            12 * (13 * 204 ^ r * (121 + 34740 * k)) := by
          have h7 : k * (12 * q) ≤ k * (13 * 204 ^ r) := by gcongr
          have h8 : k * p ≤ k * (13 * 204 ^ r) := by gcongr
          nlinarith
        calc (121 * p + 2160 * k * (q + 16 * p)) * 121 ^ k ≤
              (13 * 204 ^ r * (121 + 34740 * k)) * 121 ^ k := by gcongr; linarith
          _ = 13 * 204 ^ r * ((121 + 34740 * k) * 121 ^ k) := by ring
          _ ≤ 13 * 204 ^ r * (121 * 204 * 204 ^ k) := by gcongr
          _ = _ := by ring
      · calc 12 * 121 ^ k * (q + 16 * p) = 121 ^ k * (12 * q + 192 * p) := by ring
          _ ≤ 204 ^ k * (204 * (13 * 204 ^ r)) := by gcongr; linarith
          _ = _ := by ring

theorem pathTotal_le (r : ℕ) (t : Fin r → Bool) :
    12 * pathTotal r t (fun i => if t i then 1 else 121) (fun i => if t i then 16 else 2160) ≤
      169 * 204 ^ r := by
  obtain ⟨h1, h2⟩ := pathCount_le r t 0
  simp only [pow_zero, mul_zero, zero_mul, add_zero, mul_one, zero_add] at h1 h2
  rw [pathTotal]
  linarith

/-- The numbers of selected classes for the example in dimension 64. -/
def sizes : Fin 8 → ℕ := ![88, 88, 135, 135, 135, 135, 128, 128]

/-- All 256 products of eight transfer matrices satisfy the bound for dimension 64. -/
theorem pathTotal_eight_lt : ∀ t : Fin 8 → Bool,
    625 * pathTotal 8 t (fun i => if t i then 1 else 256 - sizes i)
      (fun i => if t i then 16 else 16 * sizes i) < 624 * 2 ^ 65 := by
  decide +kernel

theorem finrank_Sp (n r : ℕ) :
    Module.finrank ℝ (BlockData.Sp (EuclideanSpace ℝ (Fin n)) r) = n * r := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin r → EuclideanSpace ℝ (Fin n))).finrank_eq]
  simp [Module.finrank_pi_fintype, mul_comm]

section Tiling

variable {r : ℕ} (sel : Fin r → Finset (Fin 135)) (co : Fin r × Fin 8 → ℝ)

theorem allSymmetric (ε : ℝ) : AllSymmetric ((data sel co).family.cells ε) := by
  have hA : ∀ {x : V}, x ∈ A → -x ∈ A := fun h => lattice.neg_mem h
  refine BlockData.allSymmetric ?_ ?_ ?_ ε
  · rintro i x (h | h)
    · exact Or.inl (hA h)
    · exact Or.inr (Ctr_neg h)
  · intro i x
    change isCtr (sel i) (-x) = isCtr (sel i) x
    rw [Bool.eq_iff_iff, isCtr_true, isCtr_true]
    exact ⟨fun h => by simpa using Ctr_neg h, Ctr_neg⟩
  · intro i x hx
    change _ ∈ Submodule.span ℤ (range basis)
    rw [basis_span, mem_lattice]
    rcases hx with ⟨u, hu, rfl⟩ | ⟨c, -, u, hu, rfl⟩
    · exact ⟨u + u, hu.add hu, by rw [toV_add]; module⟩
    · exact ⟨u + u + fr c 0, (hu.add hu).add (fr_lat c 0), by rw [toV_add, toV_add]; module⟩

/-- For small `ε` the cell of the origin contains a ball that fits in no cell with a center
block. -/
theorem hasDistinctInradii {i : Fin r} (hi : (sel i).Nonempty) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasDistinctInradii ((data sel co).family.cells ε) := by
  have h0A : (0 : V) ∈ A := lattice.zero_mem
  have h0 : (0 : BlockData.Sp V r) ∈ (data sel co).family.Z := fun k => Or.inl h0A
  obtain ⟨c, hc⟩ := hi
  set b : V := toV 0 + (1 / 2 : ℝ) • toV (fr c 0) with hb
  have hbC : b ∈ Ctr (sel i) := ⟨c, hc, 0, lat_zero, rfl⟩
  set z : BlockData.Sp V r := BlockData.setBlock 0 i b
  have hz : z ∈ (data sel co).family.Z := BlockData.setBlock_mem h0 (Or.inr hbC)
  have hzi : z i = b := BlockData.setBlock_self _ _ _
  obtain ⟨ρ₀, hρ₀, hball⟩ := (data sel co).family.eventually_ball h0 (by
    intro w hw h
    have h1 : (data sel co).family.a 0 = 0 := by
      change (1 : ℝ) * ((data sel co).P 0 : ℤ) = 0
      have : (data sel co).P 0 = 0 := Finset.sum_eq_zero fun k _ => ty_A h0A
      rw [this]; simp
    have h2 : 0 ≤ (data sel co).family.a w := by
      change 0 ≤ (1 : ℝ) * ((data sel co).P w : ℤ)
      have : 0 ≤ (data sel co).P w :=
        Finset.sum_nonneg fun k _ => ((data sel co).ty_mem k _).1
      rw [one_mul]; exact_mod_cast this
    rw [h1, sub_zero] at h
    have h3 : ‖w‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    simpa using h3)
  set ρ := min ρ₀ (1 / 2)
  have hρ : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hsmall := (data sel co).family.eventually_small hz
    (π := fun x => ‖x i - z i‖) (by fun_prop) (fun x hx => by
      have : x i = z i := center_minimal hz hx (hzi ▸ hbC)
      simp [this]) hρ
  filter_upwards [hball, hsmall] with ε h1 h2
  refine ⟨_, ⟨0, h0, rfl⟩, _, ⟨z, hz, rfl⟩, ρ, hρ, min_le_right _ _,
    ⟨0, (closedBall_subset_closedBall (min_le_left _ _)).trans h1⟩, fun x hx => ?_⟩
  -- two opposite points of the ball
  let e : BlockData.Sp V r := BlockData.setBlock 0 i (EuclideanSpace.single 0 ρ)
  have hei : e i = EuclideanSpace.single 0 ρ := BlockData.setBlock_self _ _ _
  have he : ‖e‖ = ρ := by
    have := BlockData.norm_setBlock (0 : BlockData.Sp V r) i (EuclideanSpace.single 0 ρ)
    rw [PiLp.zero_apply, norm_zero, norm_zero, PiLp.norm_single, Real.norm_eq_abs,
      sq_abs] at this
    have h4 : ‖e‖ ^ 2 = ρ ^ 2 := by rw [this]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) hρ.le).1 h4
  have h3 := h2 (x + e) (hx (by simp [he]))
  have h4 := h2 (x - e) (hx (by simp [he]))
  have h5 : ‖(x + e) i - (x - e) i‖ = 2 * ρ := by
    have : (x + e) i - (x - e) i = (2 : ℝ) • e i := by
      rw [PiLp.add_apply, PiLp.sub_apply]; module
    rw [this, norm_smul, hei, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hρ]
    norm_num
  have h6 : ‖(x + e) i - (x - e) i‖ ≤ ‖(x + e) i - z i‖ + ‖(x - e) i - z i‖ := by
    have := norm_sub_le ((x + e) i - z i) ((x - e) i - z i)
    rwa [sub_sub_sub_cancel_right] at this
  linarith

end Tiling

/-- **The construction from eight-dimensional blocks.** A bound for all products of transfer
matrices gives a tiling. -/
theorem exists_tiling {r : ℕ} (hr : 0 < r) {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i ∧ s i ≤ 135) {N : ℕ}
    (hN : ∀ t : Fin r → Bool, pathTotal r t (fun i => if t i then 1 else 256 - s i)
      (fun i => if t i then 16 else 16 * s i) ≤ N) :
    ∃ T : Set (Set (EuclideanSpace ℝ (Fin (8 * r)))), IsConvexTiling T ∧ AllSymmetric T ∧
      HasDistinctInradii T ∧ ∃ S : ℕ, starNumber T = S ∧ S + 1 ≤ N := by
  let sel : Fin r → Finset (Fin 135) := fun i => Finset.univ.filter fun c => (c : ℕ) < s i
  have hcard : ∀ i, (sel i).card = s i := fun i => by
    rw [Fin.card_filter_val_lt]; exact min_eq_right (hs i).2
  obtain ⟨co, hco⟩ := exists_coef r
  have hcount : ∀ u ∈ (data sel co).family.Z, {v ∈ (data sel co).family.Z |
      ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data sel co).family.Meet δ u v}.encard ≤ ((N - 1 : ℕ) : ℕ∞) := by
    intro u hu
    have h1 := count hco hu
    simp only [hcard] at h1
    have h2 := h1.trans (Nat.cast_le.2 (hN fun i => isCtr (sel i) (u i)))
    have h3 := le_self_add.trans h2
    obtain ⟨m, hm, -⟩ := ENat.le_natCast_iff.1 h3
    rw [hm] at h2 ⊢
    have h4 : m + 1 ≤ N := by exact_mod_cast h2
    exact_mod_cast (by omega : m ≤ N - 1)
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := (((data sel co).family.eventually_tiling hcount).and
    (hasDistinctInradii sel co (i := ⟨0, hr⟩)
      (Finset.card_pos.1 (by rw [hcard]; exact (hs _).1)))).exists
  obtain ⟨e⟩ := exists_isometry (E := BlockData.Sp V r)
    (F := EuclideanSpace ℝ (Fin (8 * r))) (by rw [finrank_Sp]; simp)
  refine ⟨mapFamily e _, mapFamily_isConvexTiling e h1,
    allSymmetric_mapFamily e (allSymmetric sel co ε), hasDistinctInradii_mapFamily e h3, ?_⟩
  rw [starNumber_mapFamily]
  obtain ⟨S, hS, hS'⟩ := ENat.le_natCast_iff.1 h2
  refine ⟨S, hS, ?_⟩
  have hpos : 0 < N := by
    obtain ⟨C₀, hC₀, -⟩ := h1.exists_mem 0
    by_contra h0
    have h4 : N = 0 := by omega
    have h5 := count hco (sel := sel) (u := 0) fun k => Or.inl lattice.zero_mem
    simp only [hcard] at h5
    have h6 := h5.trans (Nat.cast_le.2 (hN fun i => isCtr (sel i) ((0 : BlockData.Sp V r) i)))
    rw [h4] at h6
    simp at h6
  omega

end Eight

/-- **Dimension `8 r + t`.** For `r ≥ 1` there is a periodic locally finite tiling of
`ℝ^(8 r + t)` by centrally symmetric convex polytopes, two of them noncongruent, whose star number
`S` satisfies `S + 1 ≤ (169 / 12) 2 ^ t 204 ^ r`. -/
theorem exists_symmetric_tiling_exponential {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    ∃ T : Set (Set (EuclideanSpace ℝ (Fin (8 * r + t)))), IsConvexTiling T ∧ AllSymmetric T ∧
      HasNoncongruentTiles T ∧
      ∃ S : ℕ, starNumber T = S ∧ 12 * (S + 1) ≤ 169 * 2 ^ t * 204 ^ r := by
  obtain ⟨T, h1, h2, h3, S, hS, hS'⟩ := Eight.exists_tiling (r := r) hr (s := fun _ => 135)
    (fun _ => by norm_num) (N := 169 * 204 ^ r / 12) fun t => by
      rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
      exact Eight.pathTotal_le r t
  obtain ⟨T', h1', h4, h2', h3'⟩ := exists_add h1 t
  refine ⟨T', h1', h2' h2, (h3' h3).noncongruent, 2 ^ t * (S + 1) - 1, ?_, ?_⟩
  · have hp : 1 ≤ 2 ^ t * (S + 1) := Nat.mul_pos (by positivity) (by omega)
    rw [hS] at h4
    have h5 : starNumber T' + 1 = ((2 ^ t * (S + 1) - 1 : ℕ) : ℕ∞) + 1 := by
      rw [h4]
      exact_mod_cast (Nat.sub_add_cancel hp).symm
    exact (ENat.addLECancellable_of_ne_top ENat.one_ne_top).inj_left.1 h5
  · have hp : 1 ≤ 2 ^ t * (S + 1) := Nat.mul_pos (by positivity) (by omega)
    rw [Nat.sub_add_cancel hp]
    have h6 : 12 * (S + 1) ≤ 169 * 204 ^ r := by omega
    calc 12 * (2 ^ t * (S + 1)) = 2 ^ t * (12 * (S + 1)) := by ring
      _ ≤ 2 ^ t * (169 * 204 ^ r) := by gcongr
      _ = _ := by ring

/-- **All dimensions from 64.** For `n ≥ 64` there is a periodic locally finite tiling of `ℝⁿ` by
centrally symmetric convex polytopes, two of them noncongruent, whose star number `S` satisfies
`S + 1 < (624 / 625) 2 ^ (n + 1)`. -/
theorem exists_symmetric_tiling {n : ℕ} (hn : 64 ≤ n) :
    ∃ T : Set (Set (EuclideanSpace ℝ (Fin n))), IsConvexTiling T ∧ AllSymmetric T ∧
      HasNoncongruentTiles T ∧
      ∃ S : ℕ, starNumber T = S ∧ 625 * (S + 1) < 624 * 2 ^ (n + 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨T, h1, h2, h3, S, hS, hS'⟩ := Eight.exists_tiling (r := 8) (by norm_num)
    (s := Eight.sizes) (by decide) (N := (624 * 2 ^ 65 - 1) / 625) fun t => by
      rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
      exact Nat.le_sub_one_of_lt (Eight.pathTotal_eight_lt t)
  obtain ⟨T', h1', h4, h2', h3'⟩ := exists_add h1 t
  have hp : 1 ≤ 2 ^ t * (S + 1) := Nat.mul_pos (by positivity) (by omega)
  refine ⟨T', h1', h2' h2, (h3' h3).noncongruent, 2 ^ t * (S + 1) - 1, ?_, ?_⟩
  · rw [hS] at h4
    have h5 : starNumber T' + 1 = ((2 ^ t * (S + 1) - 1 : ℕ) : ℕ∞) + 1 := by
      rw [h4]
      exact_mod_cast (Nat.sub_add_cancel hp).symm
    exact (ENat.addLECancellable_of_ne_top ENat.one_ne_top).inj_left.1 h5
  · rw [Nat.sub_add_cancel hp]
    have h6 : 625 * (S + 1) < 624 * 2 ^ 65 := by
      have := Nat.mul_le_mul_left 625 hS'
      have h7 := Nat.mul_div_le (624 * 2 ^ 65 - 1) 625
      omega
    calc 625 * (2 ^ t * (S + 1)) = 2 ^ t * (625 * (S + 1)) := by ring
      _ < 2 ^ t * (624 * 2 ^ 65) := by gcongr
      _ = _ := by ring

end ErdosRogersStarNumber
