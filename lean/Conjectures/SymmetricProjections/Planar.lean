import Conjectures.SymmetricProjections.Body
import Mathlib.Analysis.Real.Sqrt

/-!
# The example for planar projections

Let `e` be an orthonormal triple in `E`. For small `ε > 0` the function
`‖x‖ + ε ⟪e 0, x⟫ ⟪e 1, x⟫ ⟪e 2, x⟫ / ‖x‖ ^ 2` is the support function of a convex body that is not
a ball. The restriction of the cubic term to a plane is the sum of a linear function and a function
with the symmetry of an equilateral triangle. So all planar projections of the body are translates
of completely symmetric sets.
-/

open Set
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cubic form. -/
def cub (e : Fin 3 → E) (x : E) : ℝ := ⟪e 0, x⟫ * ⟪e 1, x⟫ * ⟪e 2, x⟫

/-- The support function of the example. -/
noncomputable def hex (e : Fin 3 → E) (ε : ℝ) (x : E) : ℝ := ‖x‖ + ε * (cub e x / ‖x‖ ^ 2)

/-- The gradient of the cubic form. -/
def gcub (e : Fin 3 → E) (x : E) : E :=
  (⟪e 1, x⟫ * ⟪e 2, x⟫) • e 0 + (⟪e 0, x⟫ * ⟪e 2, x⟫) • e 1 + (⟪e 0, x⟫ * ⟪e 1, x⟫) • e 2

lemma abs_coord_le {e : Fin 3 → E} (he : Orthonormal ℝ e) (i : Fin 3) (x : E) :
    |⟪e i, x⟫| ≤ ‖x‖ := by
  have := abs_real_inner_le_norm (e i) x
  rwa [he.1 i, one_mul] at this

lemma abs_mul₃_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b * c| ≤ A * B * C := by
  rw [abs_mul, abs_mul]
  have hA := (abs_nonneg a).trans ha
  have hB := (abs_nonneg b).trans hb
  gcongr

/-- The second-order estimate for the cubic form. -/
lemma cub_estimate {e : Fin 3 → E} (he : Orthonormal ℝ e) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪gcub e x, y⟫ - 2 * cub e x * ⟪x, y⟫ - cub e y ≤ 12 * (1 - ⟪x, y⟫) := by
  set d := y - x with hd
  have hyd : y = x + d := by rw [hd]; abel
  have hdn : ‖d‖ ^ 2 = 2 * (1 - ⟪x, y⟫) := by
    rw [hd, norm_sub_sq_real, hx, hy, real_inner_comm]; ring
  have hd2 : ‖d‖ ≤ 2 := by
    have := norm_sub_le y x
    rw [hx, hy] at this; linarith
  have X : ∀ i, |⟪e i, x⟫| ≤ 1 := fun i => hx ▸ abs_coord_le he i x
  have Dd : ∀ i, |⟪e i, d⟫| ≤ ‖d‖ := fun i => abs_coord_le he i d
  have b0 := abs_le.1 (abs_mul₃_le (X 0) (X 1) (X 2))
  have b1 := abs_le.1 (abs_mul₃_le (X 0) (Dd 1) (Dd 2))
  have b2 := abs_le.1 (abs_mul₃_le (X 1) (Dd 0) (Dd 2))
  have b3 := abs_le.1 (abs_mul₃_le (X 2) (Dd 0) (Dd 1))
  have b4 := abs_le.1 (abs_mul₃_le (Dd 0) (Dd 1) (Dd 2))
  have b5 : ‖d‖ * ‖d‖ * ‖d‖ ≤ 2 * ‖d‖ ^ 2 := by nlinarith [norm_nonneg d, sq_nonneg ‖d‖]
  have ht : 0 ≤ 1 - ⟪x, y⟫ := by nlinarith [sq_nonneg ‖d‖]
  have b6 := mul_le_mul_of_nonneg_right b0.2 ht
  have key : ⟪gcub e x, y⟫ - 2 * cub e x * ⟪x, y⟫ - cub e y =
      2 * (⟪e 0, x⟫ * ⟪e 1, x⟫ * ⟪e 2, x⟫ * (1 - ⟪x, y⟫)) - ⟪e 0, x⟫ * ⟪e 1, d⟫ * ⟪e 2, d⟫
        - ⟪e 1, x⟫ * ⟪e 0, d⟫ * ⟪e 2, d⟫ - ⟪e 2, x⟫ * ⟪e 0, d⟫ * ⟪e 1, d⟫
        - ⟪e 0, d⟫ * ⟪e 1, d⟫ * ⟪e 2, d⟫ := by
    have hc : ∀ i, ⟪e i, y⟫ = ⟪e i, x⟫ + ⟪e i, d⟫ := fun i => by rw [← inner_add_right, ← hyd]
    simp only [gcub, cub, inner_add_left, inner_smul_left, conj_trivial, hc]
    ring
  rw [key]
  nlinarith

lemma cub_smul (e : Fin 3 → E) (c : ℝ) (x : E) : cub e (c • x) = c ^ 3 * cub e x := by
  simp only [cub, inner_smul_right]; ring

lemma hex_smul (e : Fin 3 → E) (ε : ℝ) {c : ℝ} (hc : 0 < c) (x : E) :
    hex e ε (c • x) = c * hex e ε x := by
  rw [hex, hex, cub_smul, norm_smul, Real.norm_of_nonneg hc.le]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have := norm_ne_zero_iff.2 hx
  field_simp

lemma abs_cub_div_le {e : Fin 3 → E} (he : Orthonormal ℝ e) (x : E) :
    |cub e x / ‖x‖ ^ 2| ≤ ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h := norm_pos_iff.2 hx
  have h1 := abs_mul₃_le (abs_coord_le he 0 x) (abs_coord_le he 1 x) (abs_coord_le he 2 x)
  rw [abs_div, abs_of_pos (by positivity : 0 < ‖x‖ ^ 2), div_le_iff₀ (by positivity)]
  calc _ ≤ ‖x‖ * ‖x‖ * ‖x‖ := h1
    _ = _ := by ring

lemma hex_bounds {e : Fin 3 → E} (he : Orthonormal ℝ e) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12)
    (x : E) : 1 / 2 * ‖x‖ ≤ hex e ε x ∧ hex e ε x ≤ 2 * ‖x‖ := by
  have h1 := abs_le.1 (abs_cub_div_le he x)
  have h2 := mul_le_mul_of_nonneg_left h1.1 hε.le
  have h3 := mul_le_mul_of_nonneg_left h1.2 hε.le
  have h4 := mul_le_mul_of_nonneg_right hε' (norm_nonneg x)
  have h5 := norm_nonneg x
  rw [hex]
  constructor <;> linarith

/-- The point of the body in the direction of a unit vector. -/
noncomputable def pex (e : Fin 3 → E) (ε : ℝ) (x : E) : E :=
  x + ε • (gcub e x - (2 * cub e x) • x)

lemma inner_pex_le {e : Fin 3 → E} (he : Orthonormal ℝ e) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12)
    {x : E} (hx : ‖x‖ = 1) (y : E) : ⟪pex e ε x, y⟫ ≤ hex e ε y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [hex]
  have hy0 := norm_pos_iff.2 hy
  -- it is enough to consider unit vectors
  have key : ∀ z : E, ‖z‖ = 1 → ⟪pex e ε x, z⟫ ≤ hex e ε z := by
    intro z hz
    have h1 := cub_estimate he hx hz
    have h2 : 0 ≤ 1 - ⟪x, z⟫ := by
      have := real_inner_le_norm x z
      rw [hx, hz] at this; linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hε.le
    have h4 := mul_le_mul_of_nonneg_right hε' h2
    rw [pex, hex, inner_add_left, inner_smul_left, inner_sub_left, inner_smul_left, hz]
    simp only [conj_trivial, one_pow, div_one]
    linarith
  have h1 := key (‖y‖⁻¹ • y) (norm_normalize hy)
  rw [inner_smul_right, hex_smul e ε (inv_pos.2 hy0)] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 hy0)

lemma inner_pex_self {e : Fin 3 → E} {ε : ℝ} {x : E} (hx : ‖x‖ = 1) :
    ⟪pex e ε x, x⟫ = hex e ε x := by
  have h1 : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  simp only [pex, hex, gcub, cub, inner_add_left, inner_smul_left, inner_sub_left, conj_trivial,
    h1, hx]
  ring

/-- The body with the support function `hex e ε`. -/
def bodySet (e : Fin 3 → E) (ε : ℝ) : Set E := {y | ∀ x, ⟪y, x⟫ ≤ hex e ε x}

lemma convex_bodySet (e : Fin 3 → E) (ε : ℝ) : Convex ℝ (bodySet e ε) := by
  intro y hy z hz a b ha hb hab x
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have h1 := mul_le_mul_of_nonneg_left (hy x) ha
  have h2 := mul_le_mul_of_nonneg_left (hz x) hb
  have h3 : a * hex e ε x + b * hex e ε x = hex e ε x := by rw [← add_mul, hab, one_mul]
  linarith

lemma ball_subset_bodySet {e : Fin 3 → E} (he : Orthonormal ℝ e) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 12) : Metric.ball 0 (1 / 2) ⊆ bodySet e ε := by
  intro y hy x
  rw [mem_ball_zero_iff] at hy
  have h1 := mul_le_mul_of_nonneg_right hy.le (norm_nonneg x)
  exact (real_inner_le_norm y x).trans (h1.trans (hex_bounds he hε hε' x).1)

variable [FiniteDimensional ℝ E]

lemma isCompact_bodySet {e : Fin 3 → E} (he : Orthonormal ℝ e) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 12) : IsCompact (bodySet e ε) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : E)) (r := 2)).subset fun y hy => ?_)
  · have : bodySet e ε = ⋂ x, {y | ⟪y, x⟫ ≤ hex e ε x} := by ext y; simp [bodySet]
    rw [this]
    exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
  · rw [mem_closedBall_zero_iff]
    have h1 := (hy y).trans (hex_bounds he hε hε' y).2
    rw [real_inner_self_eq_norm_mul_norm] at h1
    rcases (norm_nonneg y).eq_or_lt with h2 | h2
    · rw [← h2]; norm_num
    · exact le_of_mul_le_mul_right h1 h2

lemma supp_bodySet {e : Fin 3 → E} (he : Orthonormal ℝ e) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12)
    (x : E) : supp (bodySet e ε) x = hex e ε x := by
  have h0 : (0 : E) ∈ bodySet e ε :=
    ball_subset_bodySet he hε hε' (Metric.mem_ball_self (by norm_num))
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_supp (isCompact_bodySet he hε hε') ⟨0, h0⟩
  refine le_antisymm (by rw [← hp2]; exact hp1 x x) ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [← hp2, inner_zero_right]; simp [hex]
  have hx0 := norm_pos_iff.2 hx
  have h1 := hp3 x _ (inner_pex_le he hε hε' (norm_normalize hx))
  have h2 : ⟪pex e ε (‖x‖⁻¹ • x), x⟫ = hex e ε x := by
    have h3 := inner_pex_self (e := e) (ε := ε) (norm_normalize hx)
    rw [inner_smul_right, hex_smul e ε (inv_pos.2 hx0)] at h3
    exact mul_left_cancel₀ (inv_ne_zero hx0.ne') h3
  rwa [h2] at h1

/-- The restriction of a cubic form to a plane, in coordinates: the rotation by 120 degrees changes
it by the product of the square of the norm and a linear function. -/
lemma cubic_rotation (a₀ b₀ a₁ b₁ a₂ b₂ X Y s : ℝ) (hs : s ^ 2 = 3) :
    ∃ p q : ℝ, (p = (3 * (a₀ * a₁ * a₂) + (a₀ * b₁ * b₂ + b₀ * a₁ * b₂ + b₀ * b₁ * a₂)) / 4 ∧
      q = ((a₀ * a₁ * b₂ + a₀ * b₁ * a₂ + b₀ * a₁ * a₂) + 3 * (b₀ * b₁ * b₂)) / 4) ∧
      (a₀ * (-(X + s * Y) / 2) + b₀ * ((s * X - Y) / 2)) *
          (a₁ * (-(X + s * Y) / 2) + b₁ * ((s * X - Y) / 2)) *
          (a₂ * (-(X + s * Y) / 2) + b₂ * ((s * X - Y) / 2)) -
        (a₀ * X + b₀ * Y) * (a₁ * X + b₁ * Y) * (a₂ * X + b₂ * Y) =
      (X ^ 2 + Y ^ 2) *
        (p * (-(X + s * Y) / 2) + q * ((s * X - Y) / 2) - (p * X + q * Y)) := by
  refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
  set a := a₀ * a₁ * a₂ with ha
  set b := a₀ * a₁ * b₂ + a₀ * b₁ * a₂ + b₀ * a₁ * a₂ with hb
  set c := a₀ * b₁ * b₂ + b₀ * a₁ * b₂ + b₀ * b₁ * a₂ with hc
  set d := b₀ * b₁ * b₂ with hd
  have expand : ∀ x y : ℝ, (a₀ * x + b₀ * y) * (a₁ * x + b₁ * y) * (a₂ * x + b₂ * y) =
      a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3 := by
    intro x y; rw [ha, hb, hc, hd]; ring
  rw [expand, expand]
  linear_combination (-X ^ 3 * c / 8 + X ^ 2 * Y * b / 4 - 3 * X ^ 2 * Y * d / 8 -
    3 * X * Y ^ 2 * a / 8 + X * Y ^ 2 * c / 4 - Y ^ 3 * b / 8 +
    s * (X ^ 3 * d / 8 - X ^ 2 * Y * c / 8 + X * Y ^ 2 * b / 8 - Y ^ 3 * a / 8)) * hs

/-- In a plane there is a rotation by 120 degrees that generates an irreducible group and changes
the cubic term by a linear function. -/
lemma exists_rotation (e : Fin 3 → E) (W : Submodule ℝ E) (hW : Module.finrank ℝ W = 2) :
    ∃ (R : W ≃ₗᵢ[ℝ] W) (w : W),
      (∀ V : Submodule ℝ W, (∀ x ∈ V, R x ∈ V) → V = ⊥ ∨ V = ⊤) ∧
      ∀ x : W, cub e (R x : E) - cub e x = ‖x‖ ^ 2 * (⟪w, R x⟫ - ⟪w, x⟫) := by
  let b : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  set s := Real.sqrt 3
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h00 : ⟪b 0, b 0⟫ = 1 := by rw [b.inner_eq_ite]; simp
  have h11 : ⟪b 1, b 1⟫ = 1 := by rw [b.inner_eq_ite]; simp
  have h01 : ⟪b 0, b 1⟫ = 0 := by rw [b.inner_eq_ite]; simp
  have h10 : ⟪b 1, b 0⟫ = 0 := by rw [b.inner_eq_ite]; simp
  have hx : ∀ x : W, x = ⟪b 0, x⟫ • b 0 + ⟪b 1, x⟫ • b 1 := fun x => by
    have := b.sum_repr' x
    rw [Fin.sum_univ_two] at this
    exact this.symm
  have hn : ∀ X Y : ℝ, ‖X • b 0 + Y • b 1‖ ^ 2 = X ^ 2 + Y ^ 2 := fun X Y => by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h00, h11, h01,
      h10, conj_trivial]
    ring
  let L : W →ₗ[ℝ] W :=
    { toFun := fun x => (-(⟪b 0, x⟫ + s * ⟪b 1, x⟫) / 2) • b 0 +
        ((s * ⟪b 0, x⟫ - ⟪b 1, x⟫) / 2) • b 1
      map_add' := fun x y => by simp only [inner_add_right]; module
      map_smul' := fun c x => by simp only [inner_smul_right, RingHom.id_apply]; module }
  have hL : ∀ x, L x = (-(⟪b 0, x⟫ + s * ⟪b 1, x⟫) / 2) • b 0 +
      ((s * ⟪b 0, x⟫ - ⟪b 1, x⟫) / 2) • b 1 := fun _ => rfl
  have hLn : ∀ x, ‖L x‖ = ‖x‖ := by
    intro x
    have h1 : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h2 : ‖x‖ ^ 2 = ⟪b 0, x⟫ ^ 2 + ⟪b 1, x⟫ ^ 2 := by
        conv_lhs => rw [hx x]
        rw [hn]
      rw [hL, hn, h2]
      linear_combination ((⟪b 0, x⟫ ^ 2 + ⟪b 1, x⟫ ^ 2) / 4) * hs
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  set p := (3 * (⟪e 0, (b 0 : E)⟫ * ⟪e 1, (b 0 : E)⟫ * ⟪e 2, (b 0 : E)⟫) +
    (⟪e 0, (b 0 : E)⟫ * ⟪e 1, (b 1 : E)⟫ * ⟪e 2, (b 1 : E)⟫ +
      ⟪e 0, (b 1 : E)⟫ * ⟪e 1, (b 0 : E)⟫ * ⟪e 2, (b 1 : E)⟫ +
      ⟪e 0, (b 1 : E)⟫ * ⟪e 1, (b 1 : E)⟫ * ⟪e 2, (b 0 : E)⟫)) / 4 with hp
  set q := ((⟪e 0, (b 0 : E)⟫ * ⟪e 1, (b 0 : E)⟫ * ⟪e 2, (b 1 : E)⟫ +
      ⟪e 0, (b 0 : E)⟫ * ⟪e 1, (b 1 : E)⟫ * ⟪e 2, (b 0 : E)⟫ +
      ⟪e 0, (b 1 : E)⟫ * ⟪e 1, (b 0 : E)⟫ * ⟪e 2, (b 0 : E)⟫) +
    3 * (⟪e 0, (b 1 : E)⟫ * ⟪e 1, (b 1 : E)⟫ * ⟪e 2, (b 1 : E)⟫)) / 4 with hq
  have hcoord : ∀ (i : Fin 3) (X Y : ℝ), ⟪e i, ((X • b 0 + Y • b 1 : W) : E)⟫ =
      ⟪e i, (b 0 : E)⟫ * X + ⟪e i, (b 1 : E)⟫ * Y := fun i X Y => by
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, inner_add_right,
      inner_smul_right, inner_smul_right]
    ring
  have hlin : ∀ X Y : ℝ, ⟪p • b 0 + q • b 1, X • b 0 + Y • b 1⟫ = p * X + q * Y := fun X Y => by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h00, h11, h01,
      h10, conj_trivial]
    ring
  refine ⟨LinearIsometry.toLinearIsometryEquiv ⟨L, hLn⟩ rfl, p • b 0 + q • b 1, ?_, ?_⟩
  · intro V hV
    by_contra! hcon
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcon.1
    apply hcon.2
    set X := ⟪b 0, v⟫ with hX
    set Y := ⟪b 1, v⟫ with hY
    have hs0 : 0 < s := Real.sqrt_pos.2 (by norm_num)
    have hvXY : v = X • b 0 + Y • b 1 := hx v
    have hN : 0 < X ^ 2 + Y ^ 2 := by
      rw [← hn, ← hvXY]
      have := norm_pos_iff.2 hv0
      positivity
    have hRv : L v ∈ V := hV v hv
    -- the vector orthogonal to `v`
    have hJ : (-Y) • b 0 + X • b 1 ∈ V := by
      have h1 : (2 / s) • L v + (1 / s) • v = (-Y) • b 0 + X • b 1 := by
        rw [hL, ← hX, ← hY]
        conv_lhs => rw [hvXY]
        have h2 : (2 / s) * (-(X + s * Y) / 2) + 1 / s * X = -Y := by field_simp; ring
        have h3 : (2 / s) * ((s * X - Y) / 2) + 1 / s * Y = X := by field_simp; ring
        have h4 : (2 / s) • ((-(X + s * Y) / 2) • b 0 + ((s * X - Y) / 2) • b 1) +
            (1 / s) • (X • b 0 + Y • b 1) = ((2 / s) * (-(X + s * Y) / 2) + 1 / s * X) • b 0 +
              ((2 / s) * ((s * X - Y) / 2) + 1 / s * Y) • b 1 := by module
        rw [h4, h2, h3]
      rw [← h1]
      exact V.add_mem (V.smul_mem _ hRv) (V.smul_mem _ hv)
    refine eq_top_iff.2 fun z _ => ?_
    have h1 : z = ((X * ⟪b 0, z⟫ + Y * ⟪b 1, z⟫) / (X ^ 2 + Y ^ 2)) • v +
        ((X * ⟪b 1, z⟫ - Y * ⟪b 0, z⟫) / (X ^ 2 + Y ^ 2)) • ((-Y) • b 0 + X • b 1) := by
      rw [hvXY, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      conv_lhs => rw [hx z]
      have h2 : ⟪b 0, z⟫ = (X * ⟪b 0, z⟫ + Y * ⟪b 1, z⟫) / (X ^ 2 + Y ^ 2) * X +
          (X * ⟪b 1, z⟫ - Y * ⟪b 0, z⟫) / (X ^ 2 + Y ^ 2) * (-Y) := by field_simp; ring
      have h3 : ⟪b 1, z⟫ = (X * ⟪b 0, z⟫ + Y * ⟪b 1, z⟫) / (X ^ 2 + Y ^ 2) * Y +
          (X * ⟪b 1, z⟫ - Y * ⟪b 0, z⟫) / (X ^ 2 + Y ^ 2) * X := by field_simp; ring
      generalize (X * ⟪b 0, z⟫ + Y * ⟪b 1, z⟫) / (X ^ 2 + Y ^ 2) = A at *
      generalize (X * ⟪b 1, z⟫ - Y * ⟪b 0, z⟫) / (X ^ 2 + Y ^ 2) = B at *
      rw [h2, h3]; module
    rw [h1]
    exact V.add_mem (V.smul_mem _ hv) (V.smul_mem _ hJ)
  · intro x
    change cub e ((L x : W) : E) - cub e x = ‖x‖ ^ 2 * (⟪_, L x⟫ - ⟪_, x⟫)
    obtain ⟨p', q', ⟨hp', hq'⟩, h1⟩ := cubic_rotation ⟪e 0, (b 0 : E)⟫ ⟪e 0, (b 1 : E)⟫
      ⟪e 1, (b 0 : E)⟫ ⟪e 1, (b 1 : E)⟫ ⟪e 2, (b 0 : E)⟫ ⟪e 2, (b 1 : E)⟫ ⟪b 0, x⟫ ⟪b 1, x⟫ s hs
    rw [← hp] at hp'
    rw [← hq] at hq'
    rw [hp', hq'] at h1
    have hxc : cub e (x : E) = (⟪e 0, (b 0 : E)⟫ * ⟪b 0, x⟫ + ⟪e 0, (b 1 : E)⟫ * ⟪b 1, x⟫) *
        (⟪e 1, (b 0 : E)⟫ * ⟪b 0, x⟫ + ⟪e 1, (b 1 : E)⟫ * ⟪b 1, x⟫) *
        (⟪e 2, (b 0 : E)⟫ * ⟪b 0, x⟫ + ⟪e 2, (b 1 : E)⟫ * ⟪b 1, x⟫) := by
      rw [cub, ← hcoord, ← hcoord, ← hcoord, ← hx]
    have hxn : ‖x‖ ^ 2 = ⟪b 0, x⟫ ^ 2 + ⟪b 1, x⟫ ^ 2 := by
      conv_lhs => rw [hx x]
      rw [hn]
    have hxl : ⟪p • b 0 + q • b 1, x⟫ = p * ⟪b 0, x⟫ + q * ⟪b 1, x⟫ := by
      conv_lhs => rw [hx x]
      rw [hlin]
    rw [hxc, hxl, hxn, hL, hlin, cub, hcoord, hcoord, hcoord]
    exact h1

/-- The projections of the example to planes are translates of completely symmetric sets. -/
lemma planar_symmetry {e : Fin 3 → E} (he : Orthonormal ℝ e) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 12) (W : Submodule ℝ E) (hW : Module.finrank ℝ W = 2) :
    ∃ s : W, CompletelySymmetric ((fun x => x + s) '' proj W (bodySet e ε)) := by
  obtain ⟨R, w, hR, hRw⟩ := exists_rotation e W hW
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set f : W → ℝ := fun x => hex e ε x - ε * ⟪w, x⟫ with hf
  -- the group of all isometries that preserve the function
  let G : Subgroup (W ≃ₗᵢ[ℝ] W) :=
    { carrier := {φ | ∀ x, f (φ x) = f x}
      one_mem' := fun x => rfl
      mul_mem' := fun {φ ψ} hφ hψ x => (hφ (ψ x)).trans (hψ x)
      inv_mem' := fun {φ} hφ x => by
        have h1 := hφ (φ⁻¹ x)
        rw [show φ (φ⁻¹ x) = x from φ.apply_symm_apply x] at h1
        exact h1.symm }
  have hRG : R ∈ G := by
    intro x
    have h1 := hRw x
    have h2 : ‖(R x : E)‖ = ‖(x : E)‖ := R.norm_map x
    have h3 : cub e (R x : E) / ‖(x : E)‖ ^ 2 - cub e x / ‖(x : E)‖ ^ 2 = ⟪w, R x⟫ - ⟪w, x⟫ := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have h4 : ‖(x : E)‖ ≠ 0 := by simpa using hx
        rw [← sub_div, h1, div_eq_iff (by positivity)]
        change ‖(x : E)‖ ^ 2 * _ = _
        ring
    simp only [hf, hex, h2]
    linear_combination ε * h3
  have hG : Complete G := Irreducible.complete fun V hV => hR V (hV R hRG)
  have hK := isCompact_bodySet he hε hε'
  have hK0 : (bodySet e ε).Nonempty :=
    ⟨0, ball_subset_bodySet he hε hε' (Metric.mem_ball_self (by norm_num))⟩
  have hsupp : ∀ x : W, supp (proj W (bodySet e ε)) x = hex e ε x := by
    intro x
    rw [← supp_bodySet he hε hε' x, supp, supp, proj, image_image]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have hmem : ∀ z : W, z ∈ (fun x => x + (-(ε • w))) '' proj W (bodySet e ε) ↔
      ∀ x, ⟪z, x⟫ ≤ f x := by
    intro z
    have h1 : z ∈ (fun x => x + (-(ε • w))) '' proj W (bodySet e ε) ↔
        z + ε • w ∈ proj W (bodySet e ε) := by
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · exact fun h => ⟨_, h, by simp⟩
    rw [h1, mem_iff_supp (K := proj W (bodySet e ε)) (hK.image W.orthogonalProjectionOnto.continuous)
      ((convex_bodySet e ε).linear_image W.orthogonalProjectionOnto.toLinearMap) (hK0.image _)]
    refine forall_congr' fun x => ?_
    rw [hsupp, inner_add_left, inner_smul_left, conj_trivial, le_sub_iff_add_le]
  refine ⟨-(ε • w), G, hG, fun φ hφ => ?_⟩
  ext z
  rw [hmem]
  constructor
  · rintro ⟨y, hy, rfl⟩ x
    have h1 := (hmem y).1 hy (φ.symm x)
    rw [← hφ (φ.symm x), φ.apply_symm_apply, ← φ.inner_map_map, φ.apply_symm_apply] at h1
    exact h1
  · intro hz
    refine ⟨φ.symm z, (hmem _).2 fun x => ?_, φ.apply_symm_apply z⟩
    rw [← φ.inner_map_map, φ.apply_symm_apply, ← hφ x]
    exact hz _

/-- **The example for `j = 2`.** Let `e` be an orthonormal triple and `0 < ε ≤ 1/12`. There is a
convex body with nonempty interior whose support function on the unit sphere is
`1 + ε ⟪e 0, x⟫ ⟪e 1, x⟫ ⟪e 2, x⟫`. It is not a ball, and each of its projections to planes is a
translate of a completely symmetric set. -/
theorem planar_example {e : Fin 3 → E} (he : Orthonormal ℝ e) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 12) :
    ∃ K : ConvexBody E, (interior (K : Set E)).Nonempty ∧
      (∀ x : E, ‖x‖ = 1 → supp (K : Set E) x = 1 + ε * (⟪e 0, x⟫ * ⟪e 1, x⟫ * ⟪e 2, x⟫)) ∧
      (¬ ∃ (b : E) (r : ℝ), (K : Set E) = Metric.closedBall b r) ∧
      ∀ P : Submodule ℝ E, Module.finrank ℝ P = 2 →
        ∃ s : P, CompletelySymmetric ((fun x => x + s) '' proj P (K : Set E)) := by
  have hsub := ball_subset_bodySet he hε hε'
  have h0 : (0 : E) ∈ Metric.ball (0 : E) (1 / 2) := Metric.mem_ball_self (by norm_num)
  refine ⟨⟨bodySet e ε, convex_bodySet e ε, isCompact_bodySet he hε hε', ⟨0, hsub h0⟩⟩,
    ⟨0, interior_maximal hsub Metric.isOpen_ball h0⟩, fun x hx => ?_, ?_, planar_symmetry he hε hε'⟩
  · change supp (bodySet e ε) x = _
    rw [supp_bodySet he hε hε', hex, hx, cub, one_pow, div_one]
  · rintro ⟨b, r, hb⟩
    change bodySet e ε = _ at hb
    -- the width in the direction `x`
    have hr : 0 ≤ r := by
      by_contra! hr
      rw [Metric.closedBall_eq_empty.2 hr] at hb
      exact (hb ▸ hsub h0 : (0 : E) ∈ (∅ : Set E))
    have hle : ∀ x : E, ‖x‖ = 1 → r + ⟪b, x⟫ ≤ hex e ε x := by
      intro x hx
      have h1 : b + r • x ∈ bodySet e ε := by
        rw [hb, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hx, mul_one,
          Real.norm_of_nonneg hr]
      have h2 := h1 x
      rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hx] at h2
      simp only [conj_trivial] at h2
      linarith
    have hge : ∀ x : E, ‖x‖ = 1 → hex e ε x ≤ r + ⟪b, x⟫ := by
      intro x hx
      have h1 : pex e ε x ∈ bodySet e ε := inner_pex_le he hε hε' hx
      rw [hb, mem_closedBall_iff_norm] at h1
      have h2 := real_inner_le_norm (pex e ε x - b) x
      rw [inner_sub_left, inner_pex_self hx, hx, mul_one] at h2
      linarith
    have heq : ∀ x : E, hex e ε x = r * ‖x‖ + ⟪b, x⟫ := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp [hex]
      have hx0 := norm_pos_iff.2 hx
      have h1 := le_antisymm (hge _ (norm_normalize hx)) (hle _ (norm_normalize hx))
      rw [hex_smul e ε (inv_pos.2 hx0), inner_smul_right] at h1
      field_simp at h1
      linarith
    have hij : ∀ i j, ⟪e i, e j⟫ = if i = j then (1 : ℝ) else 0 := fun i j =>
      (orthonormal_iff_ite.1 he) i j
    have hc : ∀ i, r = 1 ∧ ⟪b, e i⟫ = 0 := by
      intro i
      have hcub : ∀ σ : ℝ, cub e (σ • e i) = 0 := fun σ => by
        rw [cub_smul]
        fin_cases i <;> simp [cub, hij]
      have h1 := heq ((1 : ℝ) • e i)
      have h2 := heq ((-1 : ℝ) • e i)
      rw [hex, hcub, inner_smul_right, norm_smul, he.1 i] at h1 h2
      norm_num at h1 h2
      constructor <;> linarith
    have h1 := heq (e 0 + e 1 + e 2)
    have h2 : cub e (e 0 + e 1 + e 2) = 1 := by
      simp only [cub, inner_add_right, hij]; simp
    have h3 : 0 < ‖e 0 + e 1 + e 2‖ := norm_pos_iff.2 fun h => by
      rw [h, cub, inner_zero_right] at h2; norm_num at h2
    rw [hex, h2, inner_add_right, inner_add_right, (hc 0).2, (hc 1).2, (hc 2).2, (hc 0).1] at h1
    have h4 : 0 < ε * (1 / ‖e 0 + e 1 + e 2‖ ^ 2) := by positivity
    linarith

end SymmetricProjections
