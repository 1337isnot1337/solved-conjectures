import Conjectures.PythagoreanAverages.Vanishing
import Mathlib.Data.PNat.Basic

/-!
# Pythagorean averages: multiplicative actions

Multiplicative actions on a probability space, their extension to the positive rationals, the
Koopman representation, and the multiplication operators of bounded functions.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ENNReal NNReal
open OAI.EuclideanFiveColor.BoundedMeasurable

/-! ### Extension from positive integers to positive rationals -/

section extend

variable {Γ : Type*} [Group Γ] (τ : ℕ+ →* Γ)

/-- The numerator of a positive rational. -/
def PosRat.num (r : PosRat) : ℕ+ := ⟨r.val.num.toNat, by
  have := Rat.num_pos.mpr r.val_pos; omega⟩

/-- The denominator of a positive rational. -/
def PosRat.den (r : PosRat) : ℕ+ := ⟨r.val.den, r.val.den_pos⟩

theorem PosRat.eq_num_div_den (r : PosRat) : r = pr r.num / pr r.den := by
  rw [eq_div_iff_mul_eq']
  refine PosRat.ext ?_
  rw [PosRat.val_mul, val_pr r.num.pos, val_pr r.den.pos]
  change r.val * (r.val.den : ℚ) = ((r.val.num.toNat : ℕ) : ℚ)
  rw [Rat.mul_den_eq_num]
  have h := Rat.num_pos.mpr r.val_pos
  have : ((r.val.num.toNat : ℤ) : ℚ) = (r.val.num : ℚ) := by rw [Int.toNat_of_nonneg h.le]
  exact_mod_cast this.symm

theorem pr_injective {a b : ℕ+} (h : pr a = pr b) : a = b := by
  have := congrArg PosRat.val h
  rw [val_pr a.pos, val_pr b.pos] at this
  exact PNat.coe_inj.mp (by exact_mod_cast this)

theorem map_comm_pnat (a b : ℕ+) : τ a * τ b = τ b * τ a := by rw [← map_mul, mul_comm, map_mul]

theorem map_quot_eq {a b c d : ℕ+} (h : pr a / pr b = pr c / pr d) :
    τ a * (τ b)⁻¹ = τ c * (τ d)⁻¹ := by
  have h1 : a * d = c * b := by
    refine pr_injective ?_
    rw [PNat.mul_coe, PNat.mul_coe, pr_mul a.pos d.pos, pr_mul c.pos b.pos]
    exact div_eq_div_iff_mul_eq_mul.mp h
  have h2 : τ a * τ d = τ c * τ b := by rw [← map_mul, h1, map_mul]
  have h3 : (τ d)⁻¹ * τ b = τ b * (τ d)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, map_comm_pnat τ d b, mul_inv_cancel_right]
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, h3, ← mul_assoc, ← h2, mul_inv_cancel_right]

/-- The extension of a homomorphism from the positive integers to the positive rationals. -/
def extendHom : PosRat →* Γ where
  toFun r := τ r.num * (τ r.den)⁻¹
  map_one' := by
    have h : pr (PosRat.num 1) / pr (PosRat.den 1) = pr (1 : ℕ+) / pr (1 : ℕ+) := by
      rw [← PosRat.eq_num_div_den, div_self']
    rw [map_quot_eq τ h, mul_inv_cancel]
  map_mul' r s := by
    have h : pr (r * s).num / pr (r * s).den = pr (r.num * s.num : ℕ+) / pr (r.den * s.den : ℕ+) := by
      rw [← PosRat.eq_num_div_den, PNat.mul_coe, PNat.mul_coe, pr_mul r.num.pos s.num.pos,
        pr_mul r.den.pos s.den.pos, mul_div_mul_comm, ← PosRat.eq_num_div_den,
        ← PosRat.eq_num_div_den]
    rw [map_quot_eq τ h, map_mul, map_mul, mul_inv_rev]
    have h3 : τ s.num * (τ r.den)⁻¹ = (τ r.den)⁻¹ * τ s.num := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, map_comm_pnat τ, mul_inv_cancel_right]
    have h4 : (τ s.den)⁻¹ * (τ r.den)⁻¹ = (τ r.den)⁻¹ * (τ s.den)⁻¹ := by
      rw [← mul_inv_rev, ← mul_inv_rev, map_comm_pnat τ]
    rw [h4, mul_assoc, ← mul_assoc (τ s.num), h3]
    simp only [mul_assoc]

theorem extendHom_div (a b : ℕ+) : extendHom τ (pr a / pr b) = τ a * (τ b)⁻¹ :=
  map_quot_eq τ (PosRat.eq_num_div_den _).symm

theorem extendHom_pr (a : ℕ+) : extendHom τ (pr a) = τ a := by
  have h := extendHom_div τ a 1
  rwa [PNat.one_coe, pr_one, div_one, map_one, inv_one, mul_one] at h

end extend

variable {X : Type*} [MeasurableSpace X]

/-- A **multiplicative action** by measure-preserving transformations: invertible measurable maps
`T n` with measurable inverse that preserve `μ`, with `T 1` the identity and
`T (m n) = T m ∘ T n`. -/
structure MultAction (μ : Measure X) where
  /-- The transformations. -/
  T : ℕ+ → Equiv.Perm X
  map_one : T 1 = 1
  map_mul : ∀ m n, T (m * n) = T m * T n
  preserves : ∀ n, MeasurePreserving (T n) μ μ
  measurable_symm : ∀ n, Measurable (T n).symm

namespace MultAction

variable {μ : Measure X} (A : MultAction μ)

/-- The action as a homomorphism. -/
def hom : ℕ+ →* Equiv.Perm X where
  toFun := A.T
  map_one' := A.map_one
  map_mul' := A.map_mul

/-- The action of the positive rationals, `T (a / b) = T a ∘ (T b)⁻¹`. -/
def rat : PosRat →* Equiv.Perm X := extendHom A.hom

theorem rat_pr (n : ℕ+) : A.rat (pr n) = A.T n := extendHom_pr A.hom n

theorem rat_div (a b : ℕ+) : A.rat (pr a / pr b) = A.T a * (A.T b)⁻¹ := extendHom_div A.hom a b

theorem preserves_symm (n : ℕ+) : MeasurePreserving (A.T n).symm μ μ := by
  refine ⟨A.measurable_symm n, ?_⟩
  have h := Measure.map_map (μ := μ) (A.measurable_symm n) (A.preserves n).measurable
  rw [(A.preserves n).map_eq] at h
  rw [h, Equiv.symm_comp_self, Measure.map_id]

theorem preserves_rat (r : PosRat) : MeasurePreserving (A.rat r) μ μ :=
  (A.preserves r.num).comp (A.preserves_symm r.den)

/-- Composition with the transformation of a positive rational on `L²`. -/
def koop (r : PosRat) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (A.rat r) (A.preserves_rat r)).toContinuousLinearMap

theorem koop_ae (r : PosRat) (f : Lp ℂ 2 μ) : A.koop r f =ᵐ[μ] fun x => f (A.rat r x) :=
  Lp.coeFn_compMeasurePreserving f (A.preserves_rat r)

theorem koop_one : A.koop 1 = 1 := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [A.koop_ae 1 f] with x hx
  rw [hx, _root_.map_one]; rfl

theorem koop_mul (r s : PosRat) : A.koop (r * s) = A.koop r * A.koop s := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  have h := (A.preserves_rat r).quasiMeasurePreserving.ae (A.koop_ae s f)
  filter_upwards [A.koop_ae (r * s) f, A.koop_ae r (A.koop s f), h] with x h1 h2 h3
  rw [h1, mul_comm r s, _root_.map_mul]
  exact (h2.trans h3).symm

theorem koop_isometry (r : PosRat) (f : Lp ℂ 2 μ) : ‖A.koop r f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (A.rat r) (A.preserves_rat r)).norm_map f

theorem star_koop_mul (r : PosRat) : star (A.koop r) * A.koop r = 1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (A.koop r)).mp (A.koop_isometry r)

/-- The Koopman representation. -/
def rep : Rep (Lp ℂ 2 μ) where
  toFun r := ⟨A.koop r, A.star_koop_mul r, by
    have h1 : A.koop r * A.koop r⁻¹ = 1 := by rw [← koop_mul, mul_inv_cancel, koop_one]
    have h2 : star (A.koop r) = A.koop r⁻¹ := by
      calc star (A.koop r) = star (A.koop r) * (A.koop r * A.koop r⁻¹) := by rw [h1, mul_one]
        _ = A.koop r⁻¹ := by rw [← mul_assoc, star_koop_mul, one_mul]
    rw [h2, h1]⟩
  map_one' := Subtype.ext A.koop_one
  map_mul' r s := Subtype.ext (A.koop_mul r s)

theorem rep_ae (r : PosRat) (f : Lp ℂ 2 μ) : A.rep.op r f =ᵐ[μ] fun x => f (A.rat r x) :=
  A.koop_ae r f

variable [IsFiniteMeasure μ]

/-- The translate of a bounded function. -/
def shift (r : PosRat) (F : Func X) : Func X := comp F (A.rat r) (A.preserves_rat r).measurable

theorem rep_l2 (r : PosRat) (F : Func X) : A.rep.op r (l2 μ F) = l2 μ (A.shift r F) := by
  refine Lp.ext ?_
  filter_upwards [A.rep_ae r (l2 μ F), l2_ae μ (A.shift r F),
    (A.preserves_rat r).quasiMeasurePreserving.ae (l2_ae μ F)] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

end MultAction

/-- Bounded functions are dense in `L²`. -/
theorem exists_bounded_approx {μ : Measure X} [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) {ε : ℝ}
    (hε : 0 < ε) : ∃ h : Func X, ‖f - l2 μ h‖ ≤ ε := by
  obtain ⟨g, hg, _⟩ := (Lp.memLp f).exists_simpleFunc_eLpNorm_sub_lt (by norm_num)
    (ε := ENNReal.ofReal ε) (by simpa using hε)
  obtain ⟨C, hC⟩ := g.exists_forall_norm_le
  obtain ⟨h, hh⟩ : ∃ h : Func X, ∀ x, h x = g x :=
    ⟨⟨g, g.measurable, ⟨max C 0, le_max_right _ _⟩, fun x => (hC x).trans (le_max_left _ _)⟩,
      fun _ => rfl⟩
  refine ⟨h, ?_⟩
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans (le_of_eq (eLpNorm_congr_ae ?_)) hg.le)
  filter_upwards [Lp.coeFn_sub f (l2 μ h), l2_ae μ h] with x h1 h2
  rw [h1, Pi.sub_apply, h2, hh]; rfl

theorem norm_mulLpCLM_le {μ : Measure X} [IsFiniteMeasure μ] (F : Func X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖F x‖ ≤ C) : ‖mulLpCLM μ F‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun g => mulLp_norm_le μ F g h

theorem MultAction.multiplier_split {μ : Measure X} [IsFiniteMeasure μ] (A : MultAction μ)
    (G h : Func X) (f : Lp ℂ 2 μ) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (b : ι → PosRat)
    (g : PosRat) :
    ∑ i ∈ s, c i • mulLpCLM μ (A.shift (b i) G) (A.rep.op g f) =
      ∑ i ∈ s, c i • mulLpCLM μ (A.shift (b i) G) (A.rep.op g (f - l2 μ h)) +
      mulLpCLM μ (A.shift g h) (∑ i ∈ s, c i • A.rep.op (b i) (l2 μ G)) := by
  rw [map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, ← smul_add, map_sub, map_sub, A.rep_l2, A.rep_l2, mulLp_l2, mulLp_l2,
    mul_comm (A.shift g h), sub_add_cancel]

theorem norm_sum_smul_le {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (s : Finset ι)
    (c : ι → ℂ) (v : ι → H) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hc : ∑ i ∈ s, ‖c i‖ ≤ 2)
    (hv : ∀ i, ‖v i‖ ≤ B * (ε / (2 * B + 1))) : ‖∑ i ∈ s, c i • v i‖ ≤ ε := by
  refine (norm_sum_le_of_le _ (fun i _ => ?_ :
    ∀ i ∈ s, _ ≤ ‖c i‖ * (B * (ε / (2 * B + 1))))).trans ?_
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)
  · rw [← sum_mul]
    calc _ ≤ 2 * (B * (ε / (2 * B + 1))) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ε * ((2 * B) / (2 * B + 1)) := by ring
      _ ≤ ε * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hε.le
          rw [div_le_one (by positivity)]; linarith
      _ = ε := mul_one ε

theorem MultAction.multiplier_approx {μ : Measure X} [IsFiniteMeasure μ] (A : MultAction μ)
    (G : Func X) (f : Lp ℂ 2 μ) (ε : ℝ) (hε : 0 < ε) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (b : ℕ × ℕ → PosRat) (g : PosRat),
      ∑ i ∈ s, ‖c i‖ ≤ 2 →
      ‖∑ i ∈ s, c i • mulLpCLM μ (A.shift (b i) G) (A.rep.op g f)‖ ≤
        D * ‖∑ i ∈ s, c i • A.rep.op (b i) (l2 μ G)‖ + ε := by
  obtain ⟨B, hB, hGB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖G x‖ ≤ B :=
    ⟨bound G, (bound G).coe_nonneg, norm_le_bound G⟩
  obtain ⟨h, hh⟩ := exists_bounded_approx f (show 0 < ε / (2 * B + 1) by positivity)
  refine ⟨bound h, (bound h).coe_nonneg, fun s c b g hc => ?_⟩
  have hh' : ∀ i, ‖mulLpCLM μ (A.shift (b i) G) (A.rep.op g (f - l2 μ h))‖ ≤
      B * (ε / (2 * B + 1)) := fun i => by
    have h1 : ‖mulLpCLM μ (A.shift (b i) G) (A.rep.op g (f - l2 μ h))‖ ≤
        B * ‖A.rep.op g (f - l2 μ h)‖ := mulLp_norm_le μ _ _ fun x => hGB _
    rw [norm_op] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hh hB)
  have e2 := norm_sum_smul_le s c _ hB hε hc hh'
  have e3 : ‖mulLpCLM μ (A.shift g h) (∑ i ∈ s, c i • A.rep.op (b i) (l2 μ G))‖ ≤
      bound h * ‖∑ i ∈ s, c i • A.rep.op (b i) (l2 μ G)‖ :=
    mulLp_norm_le μ _ _ fun x => norm_le_bound h _
  calc _ = _ := congrArg norm (A.multiplier_split G h f s c b g)
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add e2 e3
    _ = _ := add_comm _ _

/-- Multiplication by the translates of a bounded function. -/
def MultAction.multiplier {μ : Measure X} [IsFiniteMeasure μ] (A : MultAction μ) (G : Func X) :
    Multiplier A.rep (l2 μ G) where
  op b := mulLpCLM μ (A.shift b G)
  bound := bound G
  bound_nonneg := (bound G).coe_nonneg
  norm_le _b := norm_mulLpCLM_le _ (bound G).coe_nonneg fun _ => norm_le_bound G _
  approx := A.multiplier_approx G

end PythagoreanAverages

end
