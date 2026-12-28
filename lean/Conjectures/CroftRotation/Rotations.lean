import Conjectures.CroftRotation.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Paths of rotations

Two facts about the special orthogonal group: a path of unit vectors lifts to a path of rotations
(`exists_lift`), and the rotations that fix a subspace pointwise form a path connected set
(`stabilizer_path`). Both use the rotation `rot a b` that takes the unit vector `a` to the unit
vector `b` and fixes the orthogonal complement of both.
-/

namespace CroftRotation

open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The matrix of the reflection in the hyperplane orthogonal to `z`. -/
noncomputable def reflMat (z : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (2 / ‖z‖ ^ 2) • Matrix.vecMulVec z.ofLp z.ofLp

lemma dot_self (z : Space d) : z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

lemma reflMat_det {z : Space d} (hz : z ≠ 0) : (reflMat z).det = -1 := by
  have hn : ‖z‖ ^ 2 ≠ 0 := by simpa using hz
  have e : reflMat z = 1 + Matrix.replicateCol Unit (-(2 / ‖z‖ ^ 2) • z.ofLp) *
      Matrix.replicateRow Unit z.ofLp := by
    ext i j
    simp [reflMat, Matrix.vecMulVec_apply, Matrix.mul_apply]
    ring
  rw [e, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, dot_self, smul_eq_mul]
  field_simp; ring

lemma reflMat_mul_self {z : Space d} (hz : z ≠ 0) : reflMat z * reflMat z = 1 := by
  have hn : ‖z‖ ^ 2 ≠ 0 := by simpa using hz
  have e : Matrix.vecMulVec z.ofLp z.ofLp * Matrix.vecMulVec z.ofLp z.ofLp =
      ‖z‖ ^ 2 • Matrix.vecMulVec z.ofLp z.ofLp := by
    rw [Matrix.vecMulVec_mul_vecMulVec, dot_self, Matrix.vecMulVec_smul]
  rw [reflMat, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, e,
    smul_smul]
  have : 2 / ‖z‖ ^ 2 * (2 / ‖z‖ ^ 2) * ‖z‖ ^ 2 = 2 / ‖z‖ ^ 2 + 2 / ‖z‖ ^ 2 := by field_simp; ring
  rw [this, add_smul]; abel

lemma reflMat_transpose (z : Space d) : (reflMat z).transpose = reflMat z := by
  simp [reflMat, Matrix.transpose_vecMulVec]

lemma mul_mem_SO {a b : Space d} (ha : a ≠ 0) (hb : b ≠ 0) :
    reflMat a * reflMat b ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, by rw [Matrix.det_mul, reflMat_det ha, reflMat_det hb]; norm_num⟩
  rw [Matrix.transpose_mul, reflMat_transpose, reflMat_transpose, mul_assoc,
    ← mul_assoc (reflMat b), reflMat_mul_self hb, one_mul, reflMat_mul_self ha]

lemma toLin_reflMat (z x : Space d) :
    Matrix.toEuclideanLin (reflMat z) x = x - (2 / ‖z‖ ^ 2 * ⟪z, x⟫) • z := by
  have h : ⟪z, x⟫ = z.ofLp ⬝ᵥ x.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  ext i
  rw [h]
  simp [reflMat, Matrix.vecMulVec_mulVec]
  ring

open Classical in
/-- The rotation in the plane of `a` and `b` that takes `a` to `b`. -/
noncomputable def rot (a b : Space d) : SO d :=
  if h : a + b ≠ 0 ∧ a ≠ 0 then ⟨reflMat (a + b) * reflMat a, mul_mem_SO h.1 h.2⟩ else 1

lemma act_rot {a b : Space d} (h : a + b ≠ 0 ∧ a ≠ 0) (x : Space d) :
    act (rot a b) x = Matrix.toEuclideanLin (reflMat (a + b))
      (Matrix.toEuclideanLin (reflMat a) x) := by
  rw [rot, dite_eq_left h, act]
  simp

lemma act_rot_left {a b : Space d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : a + b ≠ 0) :
    act (rot a b) a = b := by
  have ha0 : a ≠ 0 := by rw [← norm_ne_zero_iff, ha]; norm_num
  have hn : ‖a + b‖ ^ 2 ≠ 0 := by simpa using h
  rw [act_rot ⟨h, ha0⟩, toLin_reflMat, toLin_reflMat, real_inner_self_eq_norm_sq, ha]
  have e1 : a - (2 / (1 : ℝ) ^ 2 * 1 ^ 2) • a = -a := by module
  have e2 : ‖a + b‖ ^ 2 = 2 * ⟪a + b, a⟫ := by
    rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm, ha, hb]
    ring
  have e3 : 2 / ‖a + b‖ ^ 2 * ⟪a + b, -a⟫ = -1 := by
    rw [inner_neg_right]; field_simp; linarith
  rw [e1, e3]; module

lemma act_rot_orth {a b x : Space d} (h : a + b ≠ 0 ∧ a ≠ 0) (ha : ⟪x, a⟫ = 0) (hb : ⟪x, b⟫ = 0) :
    act (rot a b) x = x := by
  have h1 : ⟪a, x⟫ = 0 := by rw [real_inner_comm, ha]
  have h2 : ⟪a + b, x⟫ = 0 := by rw [real_inner_comm, inner_add_right, ha, hb, add_zero]
  rw [act_rot h, toLin_reflMat a, h1, mul_zero, zero_smul, sub_zero, toLin_reflMat, h2, mul_zero,
    zero_smul, sub_zero]

lemma rot_self {a : Space d} (ha : ‖a‖ = 1) : rot a a = 1 := by
  have ha0 : a ≠ 0 := by rw [← norm_ne_zero_iff, ha]; norm_num
  have h2 : a + a ≠ 0 := by rw [← two_smul ℝ a]; exact smul_ne_zero two_ne_zero ha0
  refine act_injective fun x => ?_
  rw [act_rot ⟨h2, ha0⟩, act_one, toLin_reflMat, toLin_reflMat]
  have hn : ‖a + a‖ ^ 2 = 4 := by rw [← two_smul ℝ a, norm_smul, ha]; norm_num
  rw [hn, ha, inner_sub_right, inner_add_left, real_inner_smul_right, inner_add_left,
    real_inner_self_eq_norm_sq, ha]
  module

lemma continuous_rot {X : Type*} [TopologicalSpace X] {a b : X → Space d} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ x, a x + b x ≠ 0 ∧ a x ≠ 0) :
    Continuous fun x => rot (a x) (b x) := by
  have c : ∀ z : X → Space d, Continuous z → (∀ x, z x ≠ 0) →
      Continuous fun x => reflMat (z x) := by
    intro z hz h0
    have hz' : Continuous fun x => (z x).ofLp := (PiLp.continuous_ofLp 2 _).comp hz
    unfold reflMat
    refine continuous_const.sub (Continuous.fun_smul ?_ (hz'.matrix_vecMulVec hz'))
    exact continuous_const.div (by fun_prop) fun x => by simpa using h0 x
  refine continuous_induced_rng.2 ?_
  have e : (Subtype.val ∘ fun x => rot (a x) (b x)) =
      fun x => reflMat (a x + b x) * reflMat (a x) := by
    funext x; simp only [Function.comp, rot, dite_eq_left (h x)]
  rw [e]
  exact (c _ (ha.add hb) fun x => (h x).1).matrix_mul (c _ ha fun x => (h x).2)

/-- A path of unit vectors lifts to a path of rotations starting at the identity, which fixes
every vector orthogonal to the path. -/
theorem exists_lift {v : unitInterval → Space d} (hv : Continuous v) (h1 : ∀ t, ‖v t‖ = 1) :
    ∃ γ : unitInterval → SO d, Continuous γ ∧ γ 0 = 1 ∧ (∀ t, act (γ t) (v 0) = v t) ∧
      ∀ x, (∀ t, ⟪x, v t⟫ = 0) → ∀ t, act (γ t) x = x := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hv) 2 two_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  set c : ℕ → unitInterval := fun k => Set.projIcc 0 1 zero_le_one ((k : ℝ) / N)
  have hc : ∀ k t, dist (min t (c k)) (min t (c (k + 1))) < δ := by
    intro k t
    rw [Subtype.dist_eq, Real.dist_eq]
    have a : |((min t (c k) : unitInterval) : ℝ) - (min t (c (k + 1)) : unitInterval)| ≤
        |(c k : ℝ) - c (k + 1)| := by
      have := abs_min_sub_min_le_max (t : ℝ) (c k) t (c (k + 1))
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this
      exact this
    have b : |(c k : ℝ) - c (k + 1)| ≤ |(k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N| :=
      Set.abs_projIcc_sub_projIcc zero_le_one
    have e : |(k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N| = 1 / N := by
      rw [← sub_div, abs_div, abs_of_pos hN0]; push_cast; congr 1
      rw [sub_add_cancel_left, abs_neg, abs_one]
    have : 1 / (N : ℝ) < δ := by rw [div_lt_iff₀ hN0]; rwa [div_lt_iff₀' hδ] at hN
    linarith
  have hne : ∀ k t, v (min t (c k)) + v (min t (c (k + 1))) ≠ 0 ∧ v (min t (c k)) ≠ 0 := by
    intro k t
    refine ⟨fun h => ?_, by rw [← norm_ne_zero_iff, h1]; norm_num⟩
    have := hu (hc k t)
    rw [dist_eq_norm, eq_neg_of_add_eq_zero_right h, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
      h1] at this
    norm_num at this
  have hvc : ∀ k, Continuous fun t => v (min t (c k)) := fun k =>
    hv.comp (continuous_id.min continuous_const)
  have key : ∀ k, ∃ γ : unitInterval → SO d, Continuous γ ∧ γ 0 = 1 ∧
      (∀ t, act (γ t) (v 0) = v (min t (c k))) ∧
      ∀ x, (∀ t, ⟪x, v t⟫ = 0) → ∀ t, act (γ t) x = x := by
    intro k
    induction k with
    | zero =>
      have : c 0 = 0 := by simp [c]
      refine ⟨fun _ => 1, continuous_const, rfl, fun t => ?_, fun x _ t => act_one x⟩
      rw [this, min_eq_right unitInterval.nonneg', act_one]
    | succ k ih =>
      obtain ⟨γ, g1, g2, g3, g4⟩ := ih
      refine ⟨fun t => rot (v (min t (c k))) (v (min t (c (k + 1)))) * γ t,
        (continuous_rot (hvc k) (hvc (k + 1)) (hne k)).mul g1, ?_, fun t => ?_, fun x hx t => ?_⟩
      · change rot (v (min 0 (c k))) (v (min 0 (c (k + 1)))) * γ 0 = 1
        rw [min_eq_left unitInterval.nonneg', min_eq_left unitInterval.nonneg',
          rot_self (h1 0), g2, one_mul]
      · rw [act_mul, g3, act_rot_left (h1 _) (h1 _) (hne k t).1]
      · rw [act_mul, g4 x hx, act_rot_orth (hne k t) (hx _) (hx _)]
  obtain ⟨γ, g1, g2, g3, g4⟩ := key N
  refine ⟨γ, g1, g2, fun t => ?_, g4⟩
  have : c N = 1 := by
    simp only [c, div_self hN0.ne']; exact Set.projIcc_right _
  rw [g3, this, min_eq_left unitInterval.le_one']

lemma act_fix_of_line {g : SO d} {V : Submodule ℝ (Space d)} (hg : ∀ x ∈ V, act g x = x)
    {a : Space d} (ha : ‖a‖ = 1) (haV : a ∈ Vᗮ) (hline : ∀ w ∈ Vᗮ, ∃ c : ℝ, c • a = w) :
    act g a = a := by
  have ha0 : a ≠ 0 := by rw [← norm_ne_zero_iff, ha]; norm_num
  have hga : act g a ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [← hg x hx, inner_act]
    exact (Submodule.mem_orthogonal _ _).1 haV x hx
  obtain ⟨c, hc⟩ := hline _ hga
  have hc1 : |c| = 1 := by
    have := congrArg norm hc
    rwa [norm_smul, norm_act, ha, mul_one, Real.norm_eq_abs] at this
  rcases eq_or_eq_neg_of_abs_eq hc1 with rfl | rfl
  · rw [← hc, one_smul]
  · exfalso
    have hd : reflMat a * g.1 = 1 := by
      refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x => ?_)
      have e : Matrix.toEuclideanLin (reflMat a * g.1) x =
          Matrix.toEuclideanLin (reflMat a) (act g x) := by simp [act]
      have hx : x - ⟪a, x⟫ • a ∈ V := by
        rw [← Submodule.orthogonal_orthogonal V, Submodule.mem_orthogonal]
        intro w hw
        obtain ⟨c, rfl⟩ := hline w hw
        rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, ha]
        ring
      have hx' := hg _ hx
      rw [map_sub, map_smul, ← hc] at hx'
      have h3 : act g x = x - (2 * ⟪a, x⟫) • a := by
        rw [sub_eq_iff_eq_add] at hx'; rw [hx']; module
      rw [e, h3, toLin_reflMat, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ha]
      simp only [Matrix.toLpLin_one, LinearMap.id_apply]
      module
    have := congrArg Matrix.det hd
    rw [Matrix.det_mul, reflMat_det ha0, (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).2,
      Matrix.det_one] at this
    norm_num at this

/-- A rotation that fixes a subspace pointwise is joined to the identity by a path of rotations
that fix the subspace pointwise. -/
theorem stabilizer_path (g : SO d) (V : Submodule ℝ (Space d)) (hg : ∀ x ∈ V, act g x = x) :
    ∃ σ : unitInterval → SO d, Continuous σ ∧ σ 0 = 1 ∧ σ 1 = g ∧
      ∀ t, ∀ x ∈ V, act (σ t) x = x := by
  induction hn : d - Module.finrank ℝ V using Nat.strong_induction_on generalizing g V with
  | _ n ih =>
  by_cases hV : V = ⊤
  · have : g = 1 := act_injective fun x => by rw [act_one, hg x (hV ▸ Submodule.mem_top)]
    exact ⟨fun _ => 1, continuous_const, rfl, this.symm, fun _ x _ => act_one x⟩
  obtain ⟨b, hb, hb0⟩ : ∃ b ∈ Vᗮ, b ≠ 0 :=
    (Submodule.ne_bot_iff _).1 fun h => hV (Submodule.orthogonal_eq_bot_iff.1 h)
  set a := ‖b‖⁻¹ • b with ha_def
  have ha : ‖a‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hb0)]
  have ha0 : a ≠ 0 := by rw [← norm_ne_zero_iff, ha]; norm_num
  have haV : a ∈ Vᗮ := Submodule.smul_mem _ _ hb
  have hga : act g a ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [← hg x hx, inner_act]
    exact (Submodule.mem_orthogonal _ _).1 haV x hx
  obtain ⟨v, hv, hv0, hv1, hvn, hvV⟩ : ∃ v : unitInterval → Space d, Continuous v ∧ v 0 = a ∧
      v 1 = act g a ∧ (∀ t, ‖v t‖ = 1) ∧ ∀ t, v t ∈ Vᗮ := by
    by_cases hr : 1 < Module.finrank ℝ Vᗮ
    · have hp := isPathConnected_sphere (E := Vᗮ)
        (by rw [← Module.finrank_eq_rank]; exact_mod_cast hr) 0 zero_le_one
      obtain ⟨p, hp⟩ := hp.joinedIn ⟨a, haV⟩ (by simpa using ha) ⟨act g a, hga⟩
        (by simpa [norm_act] using ha)
      exact ⟨fun t => (p t : Vᗮ), continuous_subtype_val.comp p.continuous, by simp, by simp,
        fun t => by simpa using hp t, fun t => (p t).2⟩
    · have h1 : Module.finrank ℝ Vᗮ = 1 := by
        have : 0 < Module.finrank ℝ Vᗮ := Module.finrank_pos_iff_exists_ne_zero.2
          ⟨⟨a, haV⟩, fun h => ha0 (congrArg Subtype.val h)⟩
        omega
      have hl := (finrank_eq_one_iff_of_nonzero' (⟨a, haV⟩ : Vᗮ)
        fun h => ha0 (congrArg Subtype.val h)).1 h1
      have := act_fix_of_line hg ha haV fun w hw => by
        obtain ⟨c, hc⟩ := hl ⟨w, hw⟩
        exact ⟨c, congrArg Subtype.val hc⟩
      exact ⟨fun _ => a, continuous_const, rfl, this.symm, fun _ => ha, fun _ => haV⟩
  obtain ⟨γ, c1, c2, c3, c4⟩ := exists_lift hv hvn
  have hfixV : ∀ t, ∀ x ∈ V, act (γ t) x = x := fun t x hx =>
    c4 x (fun s => (Submodule.mem_orthogonal _ _).1 (hvV s) x hx) t
  have hg' : ∀ x ∈ V ⊔ Submodule.span ℝ {a}, act ((γ 1)⁻¹ * g) x = x := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have e1 : act (γ 1)⁻¹ y = y := by
      conv_lhs => rw [← hfixV 1 y hy]
      exact act_inv_act _ _
    have e2 : act (γ 1)⁻¹ (act g a) = a := by
      rw [← hv1, ← c3 1, act_inv_act, hv0]
    rw [act_mul, map_add, map_add, hg y hy, e1, map_smul, map_smul, e2]
  have hlt : V < V ⊔ Submodule.span ℝ {a} := by
    refine lt_of_le_of_ne le_sup_left fun h => ?_
    have haV' : a ∈ V := by
      rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)
    have := (Submodule.mem_orthogonal _ _).1 haV a haV'
    rw [real_inner_self_eq_norm_sq, ha] at this
    norm_num at this
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_le (V ⊔ Submodule.span ℝ {a})
  rw [finrank_euclideanSpace_fin] at h2
  obtain ⟨σ, s1, s2, s3, s4⟩ := ih (d - Module.finrank ℝ ↥(V ⊔ Submodule.span ℝ {a})) (by omega)
    ((γ 1)⁻¹ * g) _ hg' rfl
  refine ⟨fun t => γ t * σ t, c1.mul s1, by simp [c2, s2], by simp [s3], fun t x hx => ?_⟩
  rw [act_mul, s4 t x (Submodule.mem_sup_left hx), hfixV t x hx]

end CroftRotation
