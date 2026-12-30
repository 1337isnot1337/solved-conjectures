import Conjectures.ErdosRogersStarNumber.Weighted

/-!
# Integer dilations

The face equations of `Q` pass to `m Q` when the faces satisfy them after a difference. For
zonotopes this gives multiplicity `m ^ d c` from multiplicity `c`, for every locally finite
weight.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : Set E} {V : Submodule ℝ E} {η : E → ℝ}

/-- The integral of the multiplicity over a bounded set. -/
theorem integral_mult (hη : LocallyFiniteWeight η) (hQ : IsCompact Q) {A : Set V}
    (hA : IsCompact A) (z : E) :
    ∃ T : Finset E, ∀ T' : Finset E, T ⊆ T' → ∫ v in A, mult Q η (z - v) =
      ∑ x ∈ T', η x * volume.real {v ∈ A | z - v - x ∈ Q} := by
  obtain ⟨r, hr⟩ := hA.isBounded.subset_closedBall 0
  obtain ⟨T, -, hT⟩ := exists_finset hη hQ.isBounded (‖z‖ + r)
  refine ⟨T, fun T' hT' => ?_⟩
  have hm : ∀ x, MeasurableSet {v : V | z - v - x ∈ Q} := fun x =>
    (hQ.isClosed.preimage (by fun_prop : Continuous fun v : V => z - v - x)).measurableSet
  have h1 : ∀ v ∈ A, mult Q η (z - v) =
      ∑ x ∈ T', η x * {v : V | z - v - x ∈ Q}.indicator (fun _ => (1 : ℝ)) v := by
    intro v hv
    have h2 := hr hv
    rw [mem_closedBall, dist_zero_right] at h2
    rw [hT T' hT' _ ((norm_sub_le _ _).trans (by gcongr; exact h2))]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : z - v - x ∈ Q
    · rw [ind_of_mem h, indicator_of_mem (show v ∈ {v : V | z - v - x ∈ Q} from h)]
    · rw [ind_of_notMem h, indicator_of_notMem (show v ∉ {v : V | z - v - x ∈ Q} from h)]
  have hfin : volume A ≠ ⊤ := hA.measure_lt_top.ne
  have h3 : ∀ x, Integrable ({v : V | z - v - x ∈ Q}.indicator fun _ => (1 : ℝ))
      (volume.restrict A) := fun x =>
    (integrable_indicator_iff (hm x)).2 (integrableOn_const
      (by rw [Measure.restrict_apply (hm x)]; exact measure_ne_top_of_subset inter_subset_right hfin))
  rw [setIntegral_congr_fun hA.isClosed.measurableSet h1,
    integral_finsetSum _ fun x _ => (h3 x).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, setIntegral_indicator (hm x), setIntegral_const, smul_eq_mul, mul_one]
  rfl

/-- The part of `V` that a translate of `Q` occupies. -/
theorem slice_smul (hV : InFlat Q V) {p : E} (hp : p ∈ Q) {m : ℝ} (hm : 0 < m) (y : E) :
    volume.real {v : V | y + v ∈ m • Q} = 0 ∨
      volume.real {v : V | y + v ∈ m • Q} =
        m ^ Module.finrank ℝ V * volume.real {v : V | p + v ∈ Q} := by
  by_cases h : y - m • p ∈ V
  · right
    set w : V := ⟨y - m • p, h⟩ with hw
    have h1 : {v : V | y + v ∈ m • Q} = (w + ·) ⁻¹' (m • {v : V | p + v ∈ Q}) := by
      ext v
      rw [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ hm.ne', Set.mem_ofPred_eq,
        mem_smul_set_iff_inv_smul_mem₀ hm.ne', Set.mem_ofPred_eq]
      have : p + ((m⁻¹ • (w + v) : V) : E) = m⁻¹ • (y + v) := by
        change p + m⁻¹ • ((y - m • p) + (v : E)) = _
        rw [show m⁻¹ • ((y - m • p) + (v : E)) = m⁻¹ • (y + v) - m⁻¹ • m • p by module,
          inv_smul_smul₀ hm.ne']
        abel
      rw [this]
    rw [measureReal_def, h1, measure_preimage_add, Measure.addHaar_smul, abs_of_pos (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]
  · left
    have h1 : {v : V | y + v ∈ m • Q} = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => h ?_
      obtain ⟨q, hq, hqv⟩ := hv
      have hqv : m • q = y + v := hqv
      have h2 := V.sub_mem (V.smul_mem m (hV q hq p hp)) v.2
      rwa [smul_sub, hqv, show y + v - m • p - v = y - m • p by abel] at h2
    rw [h1, measureReal_empty]

/-- The two constants attached to `Q` and `m Q`. -/
theorem recover (hQ : IsCompact Q) (hV : InFlat Q V) (hη : LocallyFiniteWeight η) {p : E}
    (hp : p ∈ Q) {m : ℝ} (hm : 0 < m) {z : E} {c c' : ℝ}
    (hc : ∀ᵐ v : V, mult Q η (z - m • p + p + v) = c)
    (hc' : ∀ᵐ v : V, mult (m • Q) η (z + v) = c') :
    c' * volume.real {v : V | p + v ∈ Q} =
      m ^ Module.finrank ℝ V * c * volume.real {v : V | p + v ∈ Q} := by
  classical
  have hcomp : ∀ {Q' : Set E} (_ : IsCompact Q') (y : E), IsCompact {v : V | y + v ∈ Q'} := by
    intro Q' hQ' y
    have h1 : Topology.IsClosedEmbedding fun v : V => y + (v : E) :=
      (Homeomorph.addLeft y).isClosedEmbedding.comp
        V.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal
    exact h1.isCompact_preimage hQ'
  have hneg : ∀ {P : V → Prop}, (∀ᵐ v : V, P v) → ∀ᵐ v : V, P (-v) := fun h =>
    (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.ae h
  obtain ⟨T₁, h₁⟩ := integral_mult hη (hQ.smul m) (hcomp hQ p) z
  obtain ⟨T₂, h₂⟩ := integral_mult hη hQ (hcomp (hQ.smul m) (m • p)) (z - m • p + p)
  have h₁ := h₁ (T₁ ∪ T₂) (by grind)
  have h₂ := h₂ (T₁ ∪ T₂) (by grind)
  have h3 : ∫ v in {v : V | p + v ∈ Q}, mult (m • Q) η (z - v) =
      volume.real {v : V | p + v ∈ Q} * c' := by
    rw [setIntegral_congr_ae (g := fun _ => c') (hcomp hQ p).isClosed.measurableSet
      (by filter_upwards [hneg hc'] with v hv _; simpa [sub_eq_add_neg] using hv),
      setIntegral_const, smul_eq_mul]
  have h4 : ∫ v in {v : V | m • p + v ∈ m • Q}, mult Q η (z - m • p + p - v) =
      volume.real {v : V | m • p + v ∈ m • Q} * c := by
    rw [setIntegral_congr_ae (g := fun _ => c) (hcomp (hQ.smul m) _).isClosed.measurableSet
      (by filter_upwards [hneg hc] with v hv _; simpa [sub_eq_add_neg] using hv),
      setIntegral_const, smul_eq_mul]
  have h5 : volume.real {v : V | m • p + v ∈ m • Q} =
      m ^ Module.finrank ℝ V * volume.real {v : V | p + v ∈ Q} := by
    rw [measureReal_def, show {v : V | m • p + v ∈ m • Q} = m • {v : V | p + v ∈ Q} by
      ext v
      rw [mem_smul_set_iff_inv_smul_mem₀ hm.ne', Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        mem_smul_set_iff_inv_smul_mem₀ hm.ne', smul_add, inv_smul_smul₀ hm.ne']
      rfl, Measure.addHaar_smul, abs_of_pos (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have h6 : ∀ x, volume.real {v ∈ {v : V | p + v ∈ Q} | z - v - x ∈ m • Q} =
      volume.real {v ∈ {v : V | m • p + v ∈ m • Q} | z - m • p + p - v - x ∈ Q} := by
    intro x
    by_cases h : z - x - m • p ∈ V
    · set w : V := ⟨z - x - m • p, h⟩
      have h7 : {v ∈ {v : V | p + v ∈ Q} | z - v - x ∈ m • Q} =
          (fun v => w - v) ⁻¹'
            {v ∈ {v : V | m • p + v ∈ m • Q} | z - m • p + p - v - x ∈ Q} := by
        ext v
        have e1 : m • p + ((w - v : V) : E) = z - v - x := by
          change m • p + (z - x - m • p - v) = _; abel
        have e2 : z - m • p + p - ((w - v : V) : E) - x = p + v := by
          change z - m • p + p - (z - x - m • p - v) - x = _; abel
        simp only [mem_preimage, Set.mem_ofPred_eq, e1, e2]
        exact and_comm
      rw [h7]
      have hmp := Measure.measurePreserving_sub_left (volume : Measure V) w
      rw [measureReal_def, measureReal_def, hmp.measure_preimage]
      exact (((hcomp (hQ.smul m) _).isClosed.inter (hQ.isClosed.preimage
        (by fun_prop : Continuous fun v : V => z - m • p + p - v - x))).measurableSet).nullMeasurableSet
    · have h7 : {v ∈ {v : V | p + v ∈ Q} | z - v - x ∈ m • Q} = ∅ := by
        refine eq_empty_of_forall_notMem fun v hv => h ?_
        obtain ⟨q, hq, hqv⟩ := hv.2
        have hqv : m • q = z - v - x := hqv
        have h2 := V.add_mem (V.smul_mem m (hV q hq p hp)) v.2
        rwa [smul_sub, hqv, show z - v - x - m • p + v = z - x - m • p by abel] at h2
      have h8 : {v ∈ {v : V | m • p + v ∈ m • Q} | z - m • p + p - v - x ∈ Q} = ∅ := by
        refine eq_empty_of_forall_notMem fun v hv => h ?_
        have h2 := V.add_mem (hV _ hv.2 p hp) v.2
        rwa [show z - m • p + p - v - x - p + v = z - x - m • p by abel] at h2
      rw [h7, h8]
  rw [h3] at h₁
  rw [h4, h5] at h₂
  have h7 := h₁.trans ((Finset.sum_congr rfl fun x _ => by rw [h6 x]).trans h₂.symm)
  linarith

/-- If `Q` has zero multiplicity along `V` and `m Q` has constant multiplicity, then that constant
is zero. -/
theorem ZeroAlong.smul (hQ : IsCompact Q) (hV : InFlat Q V) (hη : LocallyFiniteWeight η) {m : ℝ}
    (hm : 0 < m) (h0 : ZeroAlong V (mult Q η)) (h : ConstAlong V (mult (m • Q) η)) :
    ZeroAlong V (mult (m • Q) η) := by
  intro z
  rcases Q.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact Eventually.of_forall fun v => by simp [mult, ind]
  by_cases hvol : volume.real {v : V | p + v ∈ Q} = 0
  · have h1 : ∀ᵐ v : V, ∀ x ∈ {x | η x ≠ 0}, z + v - x ∉ m • Q := by
      rw [ae_ball_iff hη.countable]
      intro x _
      have h2 : volume.real {v : V | z - x + v ∈ m • Q} = 0 := by
        rcases slice_smul hV hp hm (z - x) with h2 | h2
        · exact h2
        · rw [h2, hvol, mul_zero]
      have h3 : IsCompact {v : V | z - x + v ∈ m • Q} := by
        have h1 : Topology.IsClosedEmbedding fun v : V => z - x + (v : E) :=
          (Homeomorph.addLeft (z - x)).isClosedEmbedding.comp
            V.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal
        exact h1.isCompact_preimage (hQ.smul m)
      rw [measureReal_eq_zero_iff h3.measure_lt_top.ne] at h2
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with v hv hv'
      exact hv (by rwa [← sub_add_eq_add_sub] at hv')
    filter_upwards [h1] with v hv
    refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    by_cases hx : η x = 0
    · rw [hx, zero_mul]
    · rw [ind_of_notMem (hv x hx), mul_zero]
  · obtain ⟨c', hc'⟩ := h z
    have h1 := recover hQ hV hη hp hm (h0 _) hc'
    rw [mul_zero, zero_mul] at h1
    rwa [(mul_eq_zero.1 h1).resolve_right hvol] at hc'

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem mem_smul_translate {G H : Set E} {t : E} (h : ∀ u, u ∈ H ↔ u + t ∈ G) {m : ℝ}
    (hm : m ≠ 0) (u : E) : u ∈ m • H ↔ u + m • t ∈ m • G := by
  rw [mem_smul_set_iff_inv_smul_mem₀ hm, mem_smul_set_iff_inv_smul_mem₀ hm, h, smul_add,
    inv_smul_smul₀ hm]

/-- **Telescoping.** A zero equation for the difference of a dilated face gives equal
multiplicities of the dilates of two translated faces. -/
theorem telescope {W : Submodule ℝ E} {G H : Set E} (hG : Bornology.IsBounded G) {t : E}
    (h : ∀ u, u ∈ H ↔ u + t ∈ G) (hη : LocallyFiniteWeight η) {m : ℕ} (hm : m ≠ 0)
    (h0 : ZeroAlong W (mult ((m : ℝ) • G) (diff t η))) (z : E) :
    ∀ᵐ w : W, mult ((m : ℝ) • G) η (z + w) = mult ((m : ℝ) • H) η (z + w) := by
  have h1 : ∀ᵐ w : W, ∀ j : ℕ, mult ((m : ℝ) • G) (diff t η) (z + j • t + w) = 0 :=
    ae_all_iff.2 fun j => h0 _
  filter_upwards [h1] with w hw
  rw [mult_translate (mem_smul_translate h (Nat.cast_ne_zero.2 hm))]
  have h2 : ∀ j : ℕ, mult ((m : ℝ) • G) η (z + w + j • t) = mult ((m : ℝ) • G) η (z + w) := by
    intro j
    induction j with
    | zero => rw [zero_smul, add_zero]
    | succ j ih =>
      have := hw j
      rw [mult_diff hη (hG.smul₀ _), sub_eq_zero, add_right_comm, ih] at this
      rw [this, succ_nsmul, add_assoc, add_assoc, add_assoc]
  rw [Nat.cast_smul_eq_nsmul, h2]

/-- Integer dilation preserves zero multiplicity along `V`, for every locally finite weight. -/
def Dilates (V : Submodule ℝ E) (Q : Set E) : Prop :=
  ∀ η : E → ℝ, LocallyFiniteWeight η → ZeroAlong V (mult Q η) → ∀ m : ℕ, m ≠ 0 →
    ZeroAlong V (mult ((m : ℝ) • Q) η)

omit [MeasurableSpace E] [BorelSpace E] in
theorem finrank_inf_lt {n : E} (hn : n ∈ V) (hn0 : n ≠ 0) :
    Module.finrank ℝ (V ⊓ (ℝ ∙ n)ᗮ : Submodule ℝ E) < Module.finrank ℝ V := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => hn0 ?_)
  have h1 : n ∈ (ℝ ∙ n)ᗮ := (h.symm.le hn).2
  exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1)

/-- If opposite faces are translates and dilate well, then the face equations dilate. -/
theorem FaceEq.smul_of_translate (hQ : IsPolytope Q) (hη : LocallyFiniteWeight η)
    (h : FaceEq V Q η) (hF : ∀ n ∈ V, n ≠ 0 →
      ∃ t, (∀ u, u ∈ face Q (-n) ↔ u + t ∈ face Q n) ∧
        Dilates (V ⊓ (ℝ ∙ n)ᗮ) (face Q n)) {m : ℕ} (hm : m ≠ 0) :
    FaceEq V ((m : ℝ) • Q) η := by
  intro n hn hn0 z
  have hm0 : (0 : ℝ) < m := by positivity
  obtain ⟨t, ht, hd⟩ := hF n hn hn0
  rw [face_smul hm0, face_smul hm0]
  have hb := (hQ.face n).isCompact.isBounded
  refine telescope hb ht hη hm (hd _ (hη.diff t) (fun y => ?_) m hm) z
  filter_upwards [h n hn hn0 y] with w hw
  rw [mult_diff hη hb, hw, mult_translate ht, sub_self]

theorem dilates_of_translate (hQ : IsPolytope Q) (hV : InFlat Q V)
    (hF : ∀ n ∈ V, n ≠ 0 → ∃ t, (∀ u, u ∈ face Q (-n) ↔ u + t ∈ face Q n) ∧
      Dilates (V ⊓ (ℝ ∙ n)ᗮ) (face Q n)) : Dilates V Q := by
  intro η hη h0 m hm
  have hm0 : (0 : ℝ) < m := by positivity
  exact h0.smul hQ.isCompact hV hη hm0
    (((h0.constAlong.faceEq hQ hV hη).smul_of_translate hQ hη hF hm).constAlong (hQ.smul _)
      (hV.smul _) hη)

end ErdosRogersStarNumber
