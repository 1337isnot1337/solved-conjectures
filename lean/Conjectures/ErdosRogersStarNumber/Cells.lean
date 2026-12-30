import Conjectures.ErdosRogersStarNumber.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cells of a perturbed squared distance

Every point of space is assigned to the sites of least cost, with all ties kept. The cost of the
site `z` at the point `x` is `‖z - x‖² + a z + ε * g ε x z`, where the differences between the
costs of two sites are affine in `x`. For all sufficiently small positive `ε` the cells form a
periodic tiling by convex polytopes (`CostFamily.isConvexTiling`), and two cells can only meet if
the same two sites meet for a sequence of perturbations tending to zero
(`CostFamily.eventually_frequently_meet`). In that case the two sites also have a common
minimizing point at `ε = 0` (`CostFamily.meet_zero`).
-/

open Set Metric Topology Pointwise Filter

namespace ErdosRogersStarNumber

/-- A periodic set of sites with a perturbed squared distance cost. -/
structure CostFamily (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : Type*) where
  /-- the sites -/
  Z : Set E
  /-- a basis of periods -/
  b : Module.Basis κ ℝ E
  /-- the weight at `ε = 0` -/
  a : E → ℝ
  /-- the perturbation, as a function of `ε`, the point and the site -/
  g : ℝ → E → E → ℝ
  /-- a growth constant for the perturbation -/
  K : ℝ
  nonempty : Z.Nonempty
  periodic : ∀ i z, z + b i ∈ Z ↔ z ∈ Z
  a_periodic : ∀ i z, a (z + b i) = a z
  g_periodic : ∀ ε i x z, g ε (x + b i) (z + b i) = g ε x z
  finite : ∀ r, (Z ∩ closedBall 0 r).Finite
  K_nonneg : 0 ≤ K
  g_bound : ∀ ε, 0 < ε → ε ≤ 1 → ∀ x, ∀ z ∈ Z, |g ε x z| ≤ K * (1 + ‖z - x‖ ^ 2)
  g_affine : ∀ ε z w, ∃ φ : E →ᵃ[ℝ] ℝ, ∀ x, g ε x z - g ε x w = φ x
  g_continuous : ∀ z, Continuous fun p : ℝ × E => g p.1 p.2 z
  strict : ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    a z + ε * g ε z z < ‖w - z‖ ^ 2 + a w + ε * g ε z w

/-- The strictness condition holds as soon as it holds at `ε = 0`. -/
theorem strict_of_lt {E : Type*} [NormedAddCommGroup E] {a : E → ℝ} {g : ℝ → E → E → ℝ}
    (hg : ∀ z, Continuous fun p : ℝ × E => g p.1 p.2 z) {z w : E}
    (h : a z < ‖w - z‖ ^ 2 + a w) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      a z + ε * g ε z z < ‖w - z‖ ^ 2 + a w + ε * g ε z w := by
  have h1 : ∀ v, Continuous fun ε : ℝ => g ε z v := fun v =>
    (hg v).comp (by fun_prop : Continuous fun ε : ℝ => (ε, z))
  have h2 : Continuous fun ε : ℝ => a z + ε * g ε z z := by have := h1 z; fun_prop
  have h3 : Continuous fun ε : ℝ => ‖w - z‖ ^ 2 + a w + ε * g ε z w := by
    have := h1 w; fun_prop
  refine mem_nhdsWithin_of_mem_nhds ((isOpen_lt h2 h3).mem_nhds ?_)
  simpa using h

namespace CostFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Type*}
  (C : CostFamily E κ)

/-- The cost of the site `z` at the point `x`. -/
def cost (ε : ℝ) (x z : E) : ℝ := ‖z - x‖ ^ 2 + C.a z + ε * C.g ε x z

/-- The closed cell of the site `z`: the points where `z` has least cost, ties included. -/
def cell (ε : ℝ) (z : E) : Set E := {x | ∀ w ∈ C.Z, C.cost ε x z ≤ C.cost ε x w}

/-- The family of all cells. -/
def cells (ε : ℝ) : Set (Set E) := C.cell ε '' C.Z

/-- The cells of two sites have a common point. -/
def Meet (ε : ℝ) (u v : E) : Prop := (C.cell ε u ∩ C.cell ε v).Nonempty

theorem period_mem {v : E} (hv : v ∈ Submodule.span ℤ (range C.b)) :
    (∀ z, z + v ∈ C.Z ↔ z ∈ C.Z) ∧ (∀ z, C.a (z + v) = C.a z) ∧
      ∀ ε x z, C.g ε (x + v) (z + v) = C.g ε x z := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨C.periodic i, C.a_periodic i, fun ε => C.g_periodic ε i⟩
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨fun z => ?_, fun z => ?_, fun ε p z => ?_⟩
    · rw [← add_assoc, hy.1, hx.1]
    · rw [← add_assoc, hy.2.1, hx.2.1]
    · rw [← add_assoc, ← add_assoc, hy.2.2, hx.2.2]
  | smul n x _ hx =>
    have key : ∀ n : ℕ, (∀ z, z + n • x ∈ C.Z ↔ z ∈ C.Z) ∧ (∀ z, C.a (z + n • x) = C.a z) ∧
        ∀ ε p z, C.g ε (p + n • x) (z + n • x) = C.g ε p z := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        refine ⟨fun z => ?_, fun z => ?_, fun ε p z => ?_⟩
        · rw [succ_nsmul, ← add_assoc, hx.1, ih.1]
        · rw [succ_nsmul, ← add_assoc, hx.2.1, ih.2.1]
        · rw [succ_nsmul, ← add_assoc, ← add_assoc, hx.2.2, ih.2.2]
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using key n
    · obtain ⟨h1, h2, h3⟩ := key n
      refine ⟨fun z => ?_, fun z => ?_, fun ε p z => ?_⟩
      · rw [← h1]; simp
      · rw [← h2]; simp
      · rw [← h3]; simp

theorem cost_add {v : E} (hv : v ∈ Submodule.span ℤ (range C.b)) (ε : ℝ) (x z : E) :
    C.cost ε (x + v) (z + v) = C.cost ε x z := by
  obtain ⟨_, h2, h3⟩ := C.period_mem hv
  simp [cost, h2, h3]

theorem mem_cell_add {v : E} (hv : v ∈ Submodule.span ℤ (range C.b)) (ε : ℝ) (x z : E) :
    x + v ∈ C.cell ε (z + v) ↔ x ∈ C.cell ε z := by
  constructor
  · intro h w hw
    have := h (w + v) (((C.period_mem hv).1 w).2 hw)
    rwa [C.cost_add hv, C.cost_add hv] at this
  · intro h w hw
    have := h (w - v) (((C.period_mem hv).1 _).1 (by simpa using hw))
    rw [← C.cost_add hv, ← C.cost_add hv ε x (w - v)] at this
    simpa using this

theorem meet_add {v : E} (hv : v ∈ Submodule.span ℤ (range C.b)) (ε : ℝ) (z w : E) :
    C.Meet ε (z + v) (w + v) ↔ C.Meet ε z w := by
  constructor
  · rintro ⟨x, h1, h2⟩
    refine ⟨x - v, ?_, ?_⟩
    · rw [← C.mem_cell_add hv]; simpa using h1
    · rw [← C.mem_cell_add hv]; simpa using h2
  · rintro ⟨x, h1, h2⟩
    exact ⟨x + v, (C.mem_cell_add hv ..).2 h1, (C.mem_cell_add hv ..).2 h2⟩

theorem cost_affine (ε : ℝ) (z w : E) :
    ∃ φ : E →ᵃ[ℝ] ℝ, ∀ x, C.cost ε x z - C.cost ε x w = φ x := by
  obtain ⟨φ, hφ⟩ := C.g_affine ε z w
  refine ⟨((-2 : ℝ) • (innerₛₗ ℝ (z - w))).toAffineMap +
    AffineMap.const ℝ E (‖z‖ ^ 2 - ‖w‖ ^ 2 + C.a z - C.a w) + ε • φ, fun x => ?_⟩
  simp only [cost, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
    LinearMap.smul_apply, innerₛₗ_apply_apply, smul_eq_mul, AffineMap.const_apply,
    AffineMap.coe_smul, Pi.smul_apply, ← hφ, norm_sub_sq_real, inner_sub_left]
  ring

theorem cost_continuous (z : E) : Continuous fun p : ℝ × E => C.cost p.1 p.2 z := by
  have := C.g_continuous z
  unfold cost
  fun_prop

theorem cost_continuous_right (ε : ℝ) (z : E) : Continuous fun x : E => C.cost ε x z :=
  (C.cost_continuous z).comp (by fun_prop : Continuous fun x : E => (ε, x))

theorem isClosed_cell (ε : ℝ) (z : E) : IsClosed (C.cell ε z) := by
  have : C.cell ε z = ⋂ w ∈ C.Z, {x | C.cost ε x z ≤ C.cost ε x w} := by
    ext; simp [cell]
  rw [this]
  exact isClosed_biInter fun w _ =>
    isClosed_le (C.cost_continuous_right ε z) (C.cost_continuous_right ε w)

theorem convex_cell (ε : ℝ) (z : E) : Convex ℝ (C.cell ε z) := by
  have : C.cell ε z = ⋂ w ∈ C.Z, {x | C.cost ε x z ≤ C.cost ε x w} := by
    ext; simp [cell]
  rw [this]
  refine convex_iInter₂ fun w _ => ?_
  obtain ⟨φ, hφ⟩ := C.cost_affine ε z w
  have h2 : {x | C.cost ε x z ≤ C.cost ε x w} = φ ⁻¹' Iic 0 := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic, ← hφ]
    exact sub_nonpos.symm
  rw [h2]
  exact (convex_Iic 0).affine_preimage φ

theorem finite_ball (x : E) (r : ℝ) : (C.Z ∩ closedBall x r).Finite := by
  refine (C.finite (‖x‖ + r)).subset fun z hz => ⟨hz.1, ?_⟩
  have h1 := hz.2
  rw [mem_closedBall, dist_eq_norm] at h1
  rw [mem_closedBall, dist_zero_right]
  have := norm_add_le x (z - x)
  rw [add_sub_cancel] at this
  linarith

/-- The three facts about a value of `ε` from which the geometry of the cells follows. -/
structure Good (R ε : ℝ) : Prop where
  radius : ∀ x, ∀ z ∈ C.Z, x ∈ C.cell ε z → ‖z - x‖ ≤ R
  exists_min : ∀ x, ∃ z ∈ C.Z, x ∈ C.cell ε z
  strict : ∀ z ∈ C.Z, ∀ w ∈ C.Z, z ≠ w → C.cost ε z z < C.cost ε z w

section Exists

variable [Finite κ]

theorem exists_rep (z : E) : ∃ v ∈ Submodule.span ℤ (range C.b),
    ‖z + v‖ ≤ ∑ᶠ i, ‖C.b i‖ := by
  have := Fintype.ofFinite κ
  refine ⟨-(ZSpan.floor C.b z : E), neg_mem (ZSpan.floor C.b z).2, ?_⟩
  rw [finsum_eq_sum_of_fintype, ← sub_eq_add_neg, ← ZSpan.fract_apply]
  exact ZSpan.norm_fract_le C.b z

theorem exists_bound_a : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ C.Z, |C.a z| ≤ M := by
  obtain ⟨M, hM⟩ := ((C.finite (∑ᶠ i, ‖C.b i‖)).image fun z => |C.a z|).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  obtain ⟨v, hv, hb⟩ := C.exists_rep z
  obtain ⟨h1, h2, _⟩ := C.period_mem hv
  rw [← h2 z]
  exact (hM ⟨z + v, ⟨(h1 z).2 hz, by simpa using hb⟩, rfl⟩).trans (le_max_left _ _)

theorem exists_cover : ∃ r : ℝ, 0 ≤ r ∧ ∀ x, ∃ z ∈ C.Z, ‖z - x‖ ≤ r := by
  obtain ⟨z₀, hz₀⟩ := C.nonempty
  refine ⟨∑ᶠ i, ‖C.b i‖, finsum_nonneg fun _ => norm_nonneg _, fun x => ?_⟩
  obtain ⟨v, hv, hb⟩ := C.exists_rep (z₀ - x)
  exact ⟨z₀ + v, ((C.period_mem hv).1 z₀).2 hz₀, by rwa [add_sub_right_comm]⟩

/-- All sufficiently small positive values of `ε` are good, with a common radius. -/
theorem eventually_good : ∃ R, 0 ≤ R ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), C.Good R ε := by
  obtain ⟨M, hM0, hM⟩ := C.exists_bound_a
  obtain ⟨r, hr0, hr⟩ := C.exists_cover
  have hK := C.K_nonneg
  set R : ℝ := r + 4 * M + 4 + 2 * r ^ 2 with hR
  have hR0 : 0 ≤ R := by positivity
  have hrR : r ≤ R := by rw [hR]; nlinarith [sq_nonneg r]
  have hRsq : 3 * r ^ 2 + 4 * M + 4 ≤ R ^ 2 := by
    rw [hR]; nlinarith [sq_nonneg r, mul_nonneg hr0 hM0, mul_nonneg hM0 hM0,
      mul_nonneg hr0 (sq_nonneg r), mul_nonneg hM0 (sq_nonneg r)]
  -- two sided bounds for the cost
  have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, ∀ z ∈ C.Z,
      ‖z - x‖ ^ 2 / 2 - M - 1 ≤ C.cost ε x z ∧ C.cost ε x z ≤ 3 * ‖z - x‖ ^ 2 / 2 + M + 1 := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min 1 (1 / (2 * C.K + 2)) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [h1, self_mem_nhdsWithin] with ε h1 h0 x z hz
    have h0 : 0 < ε := h0
    have hε1 : ε ≤ 1 := (h1.trans_le (min_le_left _ _)).le
    have hε2 : ε * (2 * C.K + 2) ≤ 1 := by
      have := (h1.trans_le (min_le_right _ _)).le
      rwa [le_div_iff₀ (by positivity)] at this
    have hg := C.g_bound ε h0 hε1 x z hz
    have ha := abs_le.1 (hM z hz)
    have hg2 : |ε * C.g ε x z| ≤ (1 + ‖z - x‖ ^ 2) / 2 := by
      rw [abs_mul, abs_of_pos h0]
      calc ε * |C.g ε x z| ≤ ε * (C.K * (1 + ‖z - x‖ ^ 2)) := by gcongr
        _ = (ε * C.K) * (1 + ‖z - x‖ ^ 2) := by ring
        _ ≤ (1 / 2) * (1 + ‖z - x‖ ^ 2) := by gcongr; nlinarith
        _ = _ := by ring
    have hg3 := abs_le.1 hg2
    unfold cost
    constructor <;> linarith [ha.1, ha.2, hg3.1, hg3.2]
  have hstr : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ C.Z ∩ closedBall 0 (∑ᶠ i, ‖C.b i‖),
      ∀ w ∈ C.Z ∩ closedBall z R, z ≠ w → C.cost ε z z < C.cost ε z w := by
    rw [(C.finite _).eventually_all]
    intro z hz
    rw [(C.finite_ball z R).eventually_all]
    intro w hw
    rw [eventually_imp_distrib_left]
    intro hzw
    filter_upwards [C.strict z hz.1 w hw.1 hzw] with ε h
    simpa [cost] using h
  refine ⟨R, hR0, ?_⟩
  filter_upwards [hbd, hstr] with ε hbd hstr
  refine ⟨fun x z hz hx => ?_, fun x => ?_, fun z hz w hw hzw => ?_⟩
  · obtain ⟨w, hw, hwr⟩ := hr x
    have h1 := (hbd x z hz).1
    have h2 := (hbd x w hw).2
    have h3 := hx w hw
    have h4 : ‖w - x‖ ^ 2 ≤ r ^ 2 := by gcongr
    refine abs_le_of_sq_le_sq' ?_ hR0 |>.2
    linarith
  · obtain ⟨w, hw, hwr⟩ := hr x
    have hwF : w ∈ C.Z ∩ closedBall x R := ⟨hw, by
      rw [mem_closedBall, dist_eq_norm]; exact hwr.trans hrR⟩
    obtain ⟨z, hz, hmin⟩ := (C.finite_ball x R).exists_minimalFor (C.cost ε x) _ ⟨w, hwF⟩
    have hle : ∀ y ∈ C.Z ∩ closedBall x R, C.cost ε x z ≤ C.cost ε x y := fun y hy =>
      (le_total (C.cost ε x z) (C.cost ε x y)).elim id (hmin hy)
    refine ⟨z, hz.1, fun y hy => ?_⟩
    by_cases hyF : y ∈ closedBall x R
    · exact hle y ⟨hy, hyF⟩
    · refine (hle w hwF).trans ?_
      rw [mem_closedBall, dist_eq_norm, not_le] at hyF
      have h1 := (hbd x y hy).1
      have h2 := (hbd x w hw).2
      have h4 : ‖w - x‖ ^ 2 ≤ r ^ 2 := by gcongr
      have h5 : R ^ 2 ≤ ‖y - x‖ ^ 2 := by gcongr
      linarith
  · by_cases hwz : w ∈ closedBall z R
    · obtain ⟨v, hv, hb⟩ := C.exists_rep z
      obtain ⟨h1, -, -⟩ := C.period_mem hv
      rw [← C.cost_add hv, ← C.cost_add hv ε z w]
      refine hstr (z + v) ⟨(h1 z).2 hz, by simpa using hb⟩ (w + v) ⟨(h1 w).2 hw, ?_⟩
        (by simpa using hzw)
      rw [mem_closedBall, dist_add_right]; exact hwz
    · rw [mem_closedBall, dist_eq_norm, not_le] at hwz
      have h1 := (hbd z w hw).1
      have h2 := (hbd z z hz).2
      have h5 : R ^ 2 ≤ ‖w - z‖ ^ 2 := by gcongr
      simp only [sub_self, norm_zero] at h2
      nlinarith

end Exists

variable {C} {R ε : ℝ}

/-- Near `x` only the cells through `x` occur. -/
theorem Good.eventually_mem (h : C.Good R ε) (x : E) :
    ∀ᶠ y in 𝓝 x, ∀ w ∈ C.Z, y ∈ C.cell ε w → x ∈ C.cell ε w := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ w ∈ C.Z ∩ closedBall x (R + 1), y ∈ C.cell ε w → x ∈ C.cell ε w := by
    rw [(C.finite_ball x _).eventually_all]
    intro w _
    by_cases hx : x ∈ C.cell ε w
    · exact Eventually.of_forall fun _ _ => hx
    · filter_upwards [(C.isClosed_cell ε w).isOpen_compl.mem_nhds hx] with y hy hy'
      exact absurd hy' hy
  filter_upwards [h1, ball_mem_nhds x one_pos] with y h1 hy w hw hyw
  refine h1 w ⟨hw, ?_⟩ hyw
  have h2 := h.radius y w hw hyw
  rw [mem_ball] at hy
  rw [mem_closedBall]
  calc dist w x ≤ dist w y + dist y x := dist_triangle _ _ _
    _ ≤ R + 1 := by rw [dist_eq_norm]; linarith

theorem Good.self_mem_cell (h : C.Good R ε) {z : E} (hz : z ∈ C.Z) : z ∈ C.cell ε z := by
  intro w hw
  rcases eq_or_ne z w with rfl | hzw
  · exact le_rfl
  · exact (h.strict z hz w hw hzw).le

theorem Good.eq_of_mem (h : C.Good R ε) {z w : E} (hz : z ∈ C.Z) (hw : w ∈ C.Z)
    (hzw : z ∈ C.cell ε w) : w = z := by
  by_contra hne
  exact (h.strict z hz w hw (Ne.symm hne)).not_ge (hzw z hz)

theorem Good.mem_interior (h : C.Good R ε) {z : E} (hz : z ∈ C.Z) :
    z ∈ interior (C.cell ε z) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h.eventually_mem z] with y hy
  obtain ⟨w, hw, hyw⟩ := h.exists_min y
  rwa [← h.eq_of_mem hz hw (hy w hw hyw)]

theorem Good.injOn (h : C.Good R ε) : InjOn (C.cell ε) C.Z := fun _ hz _ hw hzw =>
  (h.eq_of_mem hz hw (hzw ▸ h.self_mem_cell hz)).symm

theorem Good.disjoint_interior (h : C.Good R ε) {z w : E} (hz : z ∈ C.Z) (hw : w ∈ C.Z)
    (hzw : z ≠ w) : Disjoint (interior (C.cell ε z)) (interior (C.cell ε w)) := by
  rw [Set.disjoint_left]
  intro x hxz hxw
  obtain ⟨φ, hφ⟩ := C.cost_affine ε z w
  have h0 : ∀ y ∈ interior (C.cell ε z) ∩ interior (C.cell ε w), φ y = 0 := by
    intro y hy
    rw [← hφ, sub_eq_zero]
    exact le_antisymm (interior_subset hy.1 w hw) (interior_subset hy.2 z hz)
  have hopen : IsOpen (interior (C.cell ε z) ∩ interior (C.cell ε w)) :=
    isOpen_interior.inter isOpen_interior
  have htop : affineSpan ℝ (interior (C.cell ε z) ∩ interior (C.cell ε w)) = ⊤ :=
    hopen.affineSpan_eq_top ⟨x, hxz, hxw⟩
  have h2 : φ = AffineMap.const ℝ E 0 := AffineMap.ext_on htop fun y hy => by simp [h0 y hy]
  have h3 := hφ z
  rw [h2] at h3
  have := h.strict z hz w hw hzw
  simp at h3
  linarith

theorem Good.cell_subset (h : C.Good R ε) {z : E} (hz : z ∈ C.Z) :
    C.cell ε z ⊆ closedBall z R := fun x hx => by
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  exact h.radius x z hz hx

theorem Good.isPolytope [FiniteDimensional ℝ E] (h : C.Good R ε) {z : E} (hz : z ∈ C.Z) :
    IsPolytope (C.cell ε z) := by
  have hcomp : IsCompact (C.cell ε z) :=
    (isCompact_closedBall z R).of_isClosed_subset (C.isClosed_cell ε z) (h.cell_subset hz)
  set act : E → Set E := fun x => {w ∈ C.Z | x ∈ C.cell ε w} with hact
  have hinj : InjOn act ((C.cell ε z).extremePoints ℝ) := by
    intro x hx y hy hxy
    have hxC := extremePoints_subset hx
    have hyC := extremePoints_subset hy
    have htend : Tendsto (fun t : ℝ => x + t • (x - y)) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun t : ℝ => x + t • (x - y) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    obtain ⟨t, ht, ht0⟩ := ((htend.eventually (h.eventually_mem x)).and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht0
    have hp : x + t • (x - y) ∈ C.cell ε z := by
      obtain ⟨w, hw, hpw⟩ := h.exists_min (x + t • (x - y))
      have hxw : x ∈ C.cell ε w := ht w hw hpw
      have hyw : y ∈ C.cell ε w := by
        have : w ∈ act y := hxy ▸ ⟨hw, hxw⟩
        exact this.2
      obtain ⟨φ, hφ⟩ := C.cost_affine ε z w
      have h1 : φ x = 0 := by
        rw [← hφ, sub_eq_zero]; exact le_antisymm (hxC w hw) (hxw z hz)
      have h2 : φ y = 0 := by
        rw [← hφ, sub_eq_zero]; exact le_antisymm (hyC w hw) (hyw z hz)
      have h3 : φ (x + t • (x - y)) = 0 := by
        have : x + t • (x - y) = AffineMap.lineMap x y (-t) := by
          rw [AffineMap.lineMap_apply_module']; module
        rw [this, φ.apply_lineMap, h1, h2]; simp
      rw [← hφ, sub_eq_zero] at h3
      intro v hv
      rw [h3]
      exact hpw v hv
    have hseg : x ∈ openSegment ℝ y (x + t • (x - y)) := by
      refine ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, by field_simp; ring, ?_⟩
      have h1 : (1 / (1 + t)) * t = t / (1 + t) := by ring
      have h2 : 1 / (1 + t) + t / (1 + t) = 1 := by field_simp
      calc (t / (1 + t)) • y + (1 / (1 + t)) • (x + t • (x - y))
          = (1 / (1 + t) + (1 / (1 + t)) * t) • x + (t / (1 + t) - (1 / (1 + t)) * t) • y := by
            module
        _ = x := by rw [h1, h2]; simp
    exact (hx.2 hyC hp hseg).symm
  have hfin : ((C.cell ε z).extremePoints ℝ).Finite := by
    refine Finite.of_finite_image ?_ hinj
    refine ((C.finite_ball z (R + R)).finite_subsets).subset ?_
    rintro _ ⟨x, hx, rfl⟩ w ⟨hw, hxw⟩
    refine ⟨hw, ?_⟩
    have h1 := h.cell_subset hz (extremePoints_subset hx)
    have h2 := h.cell_subset hw hxw
    rw [mem_closedBall] at *
    calc dist w z ≤ dist w x + dist x z := dist_triangle _ _ _
      _ ≤ R + R := by rw [dist_comm w x]; linarith
  refine ⟨_, hfin, ?_⟩
  rw [← (hfin.isClosed_convexHull ℝ).closure_eq,
    closure_convexHull_extremePoints hcomp (C.convex_cell ε z)]

theorem cell_add {v : E} (hv : v ∈ Submodule.span ℤ (range C.b)) (z : E) :
    v +ᵥ C.cell ε z = C.cell ε (z + v) := by
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, ← C.mem_cell_add hv]
  simp

theorem Good.isConvexTiling [Finite κ] [FiniteDimensional ℝ E] (h : C.Good R ε) :
    IsConvexTiling (C.cells ε) where
  polytope := by
    rintro _ ⟨z, hz, rfl⟩
    exact h.isPolytope hz
  nonempty_interior := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, h.mem_interior hz⟩
  cover := eq_univ_of_forall fun x => by
    obtain ⟨z, hz, hx⟩ := h.exists_min x
    exact ⟨_, ⟨z, hz, rfl⟩, hx⟩
  interiors_disjoint := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    exact h.disjoint_interior hz hw fun hh => hne (by rw [hh])
  locallyFinite := by
    intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    refine ((C.finite (r + R)).image (C.cell ε)).subset ?_
    rintro _ ⟨⟨z, hz, rfl⟩, x, hxK, hx⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    have h1 := hr hxK
    have h2 := h.cell_subset hz hx
    rw [mem_closedBall] at *
    calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle _ _ _
      _ ≤ r + R := by rw [dist_comm z x]; linarith
  bounded := by
    refine ⟨R + R, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ x hx y hy
    have h1 := h.cell_subset hz hx
    have h2 := h.cell_subset hz hy
    rw [mem_closedBall] at *
    calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
      _ ≤ R + R := by rw [dist_comm z y]; linarith
  periodic := by
    refine ⟨Submodule.span ℤ (range C.b), inferInstance, inferInstance, ?_⟩
    rintro v hv _ ⟨z, hz, rfl⟩
    exact ⟨z + v, ((C.period_mem hv).1 z).2 hz, (cell_add hv z).symm⟩

theorem Good.star_eq (h : C.Good R ε) (u : E) :
    star (C.cells ε) (C.cell ε u) = {v ∈ C.Z | C.Meet ε u v}.encard := by
  rw [star, ← (h.injOn.mono (sep_subset _ _)).encard_image]
  congr 1
  ext D
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hm⟩
    exact ⟨v, ⟨hv, hm⟩, rfl⟩
  · rintro ⟨v, ⟨hv, hm⟩, rfl⟩
    exact ⟨⟨v, hv, rfl⟩, hm⟩

/-- If the reflection `w ↦ 2 z - w` respects sites and costs, the cell of `z` is symmetric. -/
theorem cell_symmetric {z : E} (hZ : ∀ w ∈ C.Z, (2 : ℝ) • z - w ∈ C.Z)
    (hc : ∀ x, ∀ w ∈ C.Z, C.cost ε ((2 : ℝ) • z - x) ((2 : ℝ) • z - w) = C.cost ε x w)
    (hz : z ∈ C.Z) {x : E} (hx : x ∈ C.cell ε z) : (2 : ℝ) • z - x ∈ C.cell ε z := by
  intro w hw
  have h1 := hc x z hz
  have h2 := hc x _ (hZ w hw)
  rw [show (2 : ℝ) • z - z = z by module] at h1
  rw [sub_sub_cancel] at h2
  rw [h1, h2]
  exact hx _ (hZ w hw)

variable (C)

/-- For small `ε`, two cells meet only if the same sites meet for arbitrarily small `ε`. -/
theorem eventually_frequently_meet [Finite κ] : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ u ∈ C.Z, ∀ v ∈ C.Z, C.Meet ε u v → ∃ᶠ δ in 𝓝[>] (0 : ℝ), C.Meet δ u v := by
  obtain ⟨R, hR0, hgood⟩ := C.eventually_good
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ C.Z ∩ closedBall 0 (∑ᶠ i, ‖C.b i‖),
      ∀ v ∈ C.Z ∩ closedBall u (R + R), C.Meet ε u v → ∃ᶠ δ in 𝓝[>] (0 : ℝ), C.Meet δ u v := by
    rw [(C.finite _).eventually_all]
    intro u _
    rw [(C.finite_ball u _).eventually_all]
    intro v _
    by_cases hf : ∃ᶠ δ in 𝓝[>] (0 : ℝ), C.Meet δ u v
    · exact Eventually.of_forall fun _ _ => hf
    · filter_upwards [not_frequently.1 hf] with ε hε hm
      exact absurd hm hε
  filter_upwards [h1, hgood] with ε h1 hg u hu v hv hm
  obtain ⟨t, ht, hb⟩ := C.exists_rep u
  obtain ⟨hp, -, -⟩ := C.period_mem ht
  have h2 := h1 (u + t) ⟨(hp u).2 hu, by simpa using hb⟩ (v + t) ⟨(hp v).2 hv, ?_⟩
    ((C.meet_add ht ..).2 hm)
  · simpa only [C.meet_add ht] using h2
  · obtain ⟨x, hxu, hxv⟩ := hm
    have h3 := hg.cell_subset hu hxu
    have h4 := hg.cell_subset hv hxv
    rw [mem_closedBall] at *
    rw [dist_add_right]
    calc dist v u ≤ dist v x + dist x u := dist_triangle _ _ _
      _ ≤ R + R := by rw [dist_comm v x]; linarith

/-- The tiling and its star number, for all sufficiently small `ε`. -/
theorem eventually_tiling [Finite κ] [FiniteDimensional ℝ E] {N : ℕ∞}
    (hN : ∀ u ∈ C.Z, {v ∈ C.Z | ∃ᶠ δ in 𝓝[>] (0 : ℝ), C.Meet δ u v}.encard ≤ N) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsConvexTiling (C.cells ε) ∧ starNumber (C.cells ε) ≤ N := by
  obtain ⟨R, _, hgood⟩ := C.eventually_good
  filter_upwards [hgood, C.eventually_frequently_meet] with ε hg hm
  refine ⟨hg.isConvexTiling, starNumber_le_iff.2 ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [hg.star_eq]
  refine le_trans (encard_le_encard ?_) (hN u hu)
  exact fun v hv => ⟨hv.1, hm u hu v hv.1 hv.2⟩

/-- If points of the cells of the sites `u i` tend to a limit as `ε` tends to zero along a
sequence, the limit minimizes at `ε = 0`. -/
theorem limit_mem {ε : ℕ → ℝ} {x : ℕ → E} {x₀ : E} (hε : Tendsto ε atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 x₀)) {u : E} (hu : ∀ n, x n ∈ C.cell (ε n) u) :
    ∀ w ∈ C.Z, ‖u - x₀‖ ^ 2 + C.a u ≤ ‖w - x₀‖ ^ 2 + C.a w := by
  intro w hw
  have key : ∀ z, Tendsto (fun n => C.cost (ε n) (x n) z) atTop (𝓝 (‖z - x₀‖ ^ 2 + C.a z)) := by
    intro z
    have h1 : Tendsto (fun n => (ε n, x n)) atTop (𝓝 ((0 : ℝ), x₀)) := hε.prodMk_nhds hx
    have := ((C.cost_continuous z).tendsto ((0 : ℝ), x₀)).comp h1
    simpa [cost, Function.comp_def] using this
  exact le_of_tendsto_of_tendsto' (key u) (key w) fun n => hu n w hw

/-- Sites that meet for arbitrarily small `ε` have a common minimizing point at `ε = 0`. -/
theorem meet_zero [Finite κ] [FiniteDimensional ℝ E] {u v : E} (hu : u ∈ C.Z)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), C.Meet δ u v) :
    ∃ x, (∀ w ∈ C.Z, ‖u - x‖ ^ 2 + C.a u ≤ ‖w - x‖ ^ 2 + C.a w) ∧
      ∀ w ∈ C.Z, ‖v - x‖ ^ 2 + C.a v ≤ ‖w - x‖ ^ 2 + C.a w := by
  obtain ⟨R, _, hgood⟩ := C.eventually_good
  obtain ⟨ε, hε, hm⟩ := exists_seq_forall_of_frequently (h.and_eventually hgood)
  choose x hxu hxv using fun n => (hm n).1
  obtain ⟨x₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall u R).tendsto_subseq
    fun n => (hm n).2.cell_subset hu (hxu n)
  have hε' : Tendsto (ε ∘ φ) atTop (𝓝 0) :=
    (hε.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
  exact ⟨x₀, C.limit_mem hε' hlim fun n => hxu _, C.limit_mem hε' hlim fun n => hxv _⟩

end CostFamily

end ErdosRogersStarNumber
