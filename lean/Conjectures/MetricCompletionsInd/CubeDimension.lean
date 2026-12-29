import Conjectures.MetricCompletionsInd.Cuts
import Conjectures.MetricCompletionsInd.Decomposition
import Conjectures.CompactPerfectSetSquare.SmoothFixedPoint
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.NumberTheory.Real.Irrational

/-!
# The dimension of the cube

The cube `I^n` satisfies `ind I^n = dim I^n = n`. The lower bounds follow from the theorem of
Poincaré and Miranda, which is derived from the smooth fixed point theorem in
`Conjectures/CompactPerfectSetSquare/SmoothFixedPoint.lean`.
-/

open Set Topology WeakSelectionsMetrizable

namespace MetricCompletionsInd

/-- **The theorem of Poincaré and Miranda.** -/
theorem poincare_miranda {n : ℕ} {f : Cube n → Fin n → ℝ} (hf : Continuous f)
    (h0 : ∀ x l, x l = 0 → 0 ≤ f x l) (h1 : ∀ x l, x l = 1 → f x l ≤ 0) : ∃ x, f x = 0 := by
  by_contra! hne
  obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := Cube n))
    hf.norm.continuousOn
  have hδ : 0 < ‖f x0‖ := norm_pos_iff.2 (hne x0)
  obtain ⟨x1, -, hx1⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Cube n))
    hf.norm.continuousOn
  let E := EuclideanSpace ℝ (Fin n)
  let c : E → Cube n := fun x l => projIcc 0 1 zero_le_one (x l)
  have hc : Continuous c := continuous_pi fun l =>
    continuous_projIcc.comp (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  let G : E → E := fun x => WithLp.toLp 2 fun l => (c x l : ℝ) + f (c x) l
  have hG : Continuous G := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l =>
    (continuous_subtype_val.comp ((continuous_apply l).comp hc)).add
      ((continuous_apply l).comp (hf.comp hc)))
  obtain ⟨g, hg, hgG, -⟩ := hG.exists_contDiff_approx 1 (ε := fun _ => ‖f x0‖) continuous_const
    fun _ => hδ
  have hbd : ∃ R, ∀ x, ‖G x‖ ≤ R := by
    refine ⟨Real.sqrt (∑ _ : Fin n, (1 + ‖f x1‖) ^ 2), fun x => ?_⟩
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => ?_)
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) 2
    · rw [Real.norm_of_nonneg (c x l).2.1]; exact (c x l).2.2
    · exact (norm_le_pi_norm _ l).trans (hx1 (mem_univ (c x)))
  obtain ⟨R, hR⟩ := hbd
  obtain ⟨x, hx⟩ := CompactPerfectSetSquare.exists_fixedPoint_of_bounded (E := E) (G := g)
    (R := R + ‖f x0‖) hg fun x => by
      have h2 : ‖g x‖ ≤ ‖g x - G x‖ + ‖G x‖ := norm_le_norm_sub_add _ _
      have h3 := hgG x
      rw [dist_eq_norm] at h3
      linarith [hR x]
  have hlt : ‖f (c x)‖ < ‖f x0‖ := by
    refine (pi_norm_lt_iff hδ).2 fun l => ?_
    have h2 : |x l - ((c x l : ℝ) + f (c x) l)| < ‖f x0‖ := by
      have h3 := hgG x
      rw [hx, dist_eq_norm] at h3
      exact (PiLp.norm_apply_le (x - G x) l).trans_lt h3
    rw [Real.norm_eq_abs]
    rcases lt_or_ge (x l) 0 with h | h
    · have e : c x l = 0 := projIcc_of_le_left _ h.le
      have h4 := h0 (c x) l e
      rw [e] at h2
      rw [abs_lt] at h2 ⊢
      have : ((0 : unitInterval) : ℝ) = 0 := rfl
      constructor <;> linarith [h2.1, h2.2]
    · rcases lt_or_ge 1 (x l) with h' | h'
      · have e : c x l = 1 := projIcc_of_right_le _ h'.le
        have h4 := h1 (c x) l e
        rw [e] at h2
        rw [abs_lt] at h2 ⊢
        have : ((1 : unitInterval) : ℝ) = 1 := rfl
        constructor <;> linarith [h2.1, h2.2]
      · have e : (c x l : ℝ) = x l := congrArg Subtype.val (projIcc_of_mem _ ⟨h, h'⟩)
        rw [e] at h2
        rwa [sub_add_cancel_left, abs_neg] at h2
  exact absurd (hx0 (mem_univ (c x))) (not_le.2 hlt)

/-- The `n` pairs of opposite faces of `I^n` cannot be separated by separators with empty
intersection. -/
theorem faces_essential {n : ℕ} {G H : Fin n → Set (Cube n)} (hG : ∀ l, IsOpen (G l))
    (hH : ∀ l, IsOpen (H l)) (hGH : ∀ l, Disjoint (G l) (H l)) (h0 : ∀ x l, x l = 0 → x ∉ H l)
    (h1 : ∀ x l, x l = 1 → x ∉ G l) : ∃ x, ∀ l, x ∉ G l ∧ x ∉ H l := by
  have hG' : ∀ l, (G l)ᶜ.Nonempty := fun l => ⟨fun _ => 1, h1 _ l rfl⟩
  have hH' : ∀ l, (H l)ᶜ.Nonempty := fun l => ⟨fun _ => 0, h0 _ l rfl⟩
  obtain ⟨x, hx⟩ := poincare_miranda
    (f := fun x l => Metric.infDist x (G l)ᶜ - Metric.infDist x (H l)ᶜ)
    (continuous_pi fun l => (Metric.continuous_infDist_pt _).sub (Metric.continuous_infDist_pt _))
    (fun x l hl => by
      rw [Metric.infDist_zero_of_mem (s := (H l)ᶜ) (h0 x l hl), sub_zero]
      exact Metric.infDist_nonneg)
    (fun x l hl => by
      rw [Metric.infDist_zero_of_mem (s := (G l)ᶜ) (h1 x l hl), zero_sub]
      exact neg_nonpos.2 Metric.infDist_nonneg)
  refine ⟨x, fun l => ?_⟩
  have hl : Metric.infDist x (G l)ᶜ = Metric.infDist x (H l)ᶜ := sub_eq_zero.1 (congrFun hx l)
  constructor
  · intro h
    have h2 := ((hG l).isClosed_compl.notMem_iff_infDist_pos (hG' l)).1 (notMem_compl_iff.2 h)
    rw [hl, Metric.infDist_zero_of_mem (s := (H l)ᶜ) fun h' => (hGH l).le_bot ⟨h, h'⟩] at h2
    exact lt_irrefl _ h2
  · intro h
    have h2 := ((hH l).isClosed_compl.notMem_iff_infDist_pos (hH' l)).1 (notMem_compl_iff.2 h)
    rw [← hl, Metric.infDist_zero_of_mem (s := (G l)ᶜ) fun h' => (hGH l).le_bot ⟨h', h⟩] at h2
    exact lt_irrefl _ h2

/-- `dim I^(n+1)` is not at most `n`. -/
theorem not_dimLE_cube (n : ℕ) : ¬ DimLE (Cube (n + 1)) n := by
  intro h
  have ha : ∀ l : Fin (n + 1), Continuous fun x : Cube (n + 1) => x l := continuous_apply
  obtain ⟨N, hN, hNe⟩ := h.inessential (fun l => {x | x l = 0}) (fun l => {x | x l = 1})
    (fun l => isClosed_eq (ha l) continuous_const) (fun l => isClosed_eq (ha l) continuous_const)
    fun l => disjoint_left.2 fun x h0 h1 => zero_ne_one ((mem_ofPred.1 h0).symm.trans h1)
  choose hNc G H hG hH hGH hAG hBH hNGH using hN
  obtain ⟨x, hx⟩ := faces_essential hG hH hGH
    (fun x l hl h => (hGH l).le_bot ⟨hAG l hl, h⟩) (fun x l hl h => (hGH l).le_bot ⟨h, hBH l hl⟩)
  have : x ∈ ⋂ l, N l := mem_iInter.2 fun l => by
    by_contra hn
    have : x ∈ G l ∪ H l := hNGH l ▸ hn
    exact this.elim (hx l).1 (hx l).2
  rw [hNe] at this
  exact this

/-- The cube `I^n` is the union of `n + 1` subspaces with a base of clopen sets. -/
theorem cube_decomposition (n : ℕ) : ∃ Z : Fin (n + 1) → Set (Cube n), ⋃ j, Z j = univ ∧
    ∀ j, ZeroDim (Z j) := by
  let t : Fin (n + 1) → ℚ → ℝ := fun j q => q + (j : ℕ) * Real.sqrt 2
  have ht : ∀ i j q r, t i q = t j r → i = j := by
    intro i j q r h
    by_contra hij
    have hne : (((i : ℕ) : ℚ) - ((j : ℕ) : ℚ)) ≠ 0 := sub_ne_zero.2 fun h' =>
      hij (Fin.ext (by exact_mod_cast h'))
    refine irrational_sqrt_two ⟨(r - q) / (((i : ℕ) : ℚ) - ((j : ℕ) : ℚ)), ?_⟩
    have hne' : (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hne
    push_cast
    rw [div_eq_iff hne']
    simp only [t] at h
    linarith
  have hd : ∀ j (a b : ℝ), a < b → ∃ q, a < t j q ∧ t j q < b := by
    intro j a b hab
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (sub_lt_sub_right hab ((j : ℕ) * Real.sqrt 2))
    exact ⟨q, by simp only [t]; linarith, by simp only [t]; linarith⟩
  refine ⟨fun j => {x | ∀ l q, (x l : ℝ) ≠ t j q}, ?_, fun j => ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    by_contra hn
    have : ∀ j, ∃ l q, (x l : ℝ) = t j q := by
      intro j
      by_contra h
      push Not at h
      exact hn (mem_iUnion.2 ⟨j, h⟩)
    choose l q hq using this
    obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt l (by simp)
    exact hij (ht i j (q i) (q j) ((hq i).symm.trans (e ▸ hq j)))
  · have hco : ∀ l, Continuous fun x : {x : Cube n | ∀ l q, (x l : ℝ) ≠ t j q} => (x.1 l : ℝ) :=
      fun l => continuous_subtype_val.comp ((continuous_apply l).comp continuous_subtype_val)
    have hfine : Fine fun (x : {x : Cube n | ∀ l q, (x l : ℝ) ≠ t j q}) l => (x.1 l : ℝ) := by
      refine Fine.pi fun l x O hO hx => ?_
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ hx
      obtain ⟨q, q1, q2⟩ := hd j ((x.1 l : ℝ) - ε) (x.1 l) (by linarith)
      obtain ⟨r, r1, r2⟩ := hd j (x.1 l : ℝ) ((x.1 l : ℝ) + ε) (by linarith)
      refine ⟨{y | t j q < (y.1 l : ℝ) ∧ (y.1 l : ℝ) < t j r}, ⟨?_, ?_⟩, ⟨q2, r1⟩, fun y hy =>
        hb ?_⟩
      · have : {y : {x : Cube n | ∀ l q, (x l : ℝ) ≠ t j q} |
            t j q < (y.1 l : ℝ) ∧ (y.1 l : ℝ) < t j r} =
            {y | t j q ≤ (y.1 l : ℝ)} ∩ {y | (y.1 l : ℝ) ≤ t j r} := by
          ext y
          exact ⟨fun h => ⟨h.1.le, h.2.le⟩, fun h => ⟨lt_of_le_of_ne h.1 (y.2 l q).symm,
            lt_of_le_of_ne h.2 (y.2 l r)⟩⟩
        rw [this]
        exact (isClosed_le continuous_const (hco l)).inter (isClosed_le (hco l) continuous_const)
      · exact (isOpen_lt continuous_const (hco l)).inter (isOpen_lt (hco l) continuous_const)
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2]
    refine hfine.zeroDim ?_
    have : IsInducing fun (x : Cube n) l => (x l : ℝ) :=
      IsInducing.piMap fun _ => IsInducing.subtypeVal
    exact this.comp IsInducing.subtypeVal

/-- `dim I^n = n`. -/
theorem covDim_cube (n : ℕ) : covDim (Cube n) = n := by
  refine le_antisymm (covDim_le_iff.2 ?_) ?_
  · obtain ⟨Z, h1, h2⟩ := cube_decomposition n
    exact dimLE_of_decomposition Z h1 fun k =>
      covDim_eq_zero_iff.1 (covDim_eq_zero_iff_clopen.2 (clopenSeparated_of_zeroDim (h2 k)))
  · cases n with
    | zero => simp
    | succ n =>
      have h := covDim_le_iff.not.2 (not_dimLE_cube n)
      exact_mod_cast Order.add_one_le_of_lt (not_le.1 h)

/-- A second countable metrizable space with `ind ≤ n` satisfies `dim ≤ n`. -/
theorem dimLE_of_ind {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X] {n : ℕ} (h : HasSmallInductiveDimensionLE X n) : DimLE X n := by
  obtain ⟨Z, h1, h2⟩ := exists_decomposition (n + 1) X h
  exact dimLE_of_decomposition Z h1 fun k =>
    covDim_eq_zero_iff.1 (covDim_eq_zero_iff_clopen.2 (clopenSeparated_of_zeroDim (h2 k)))

/-- `ind I^n = n`. -/
theorem ind_cube (n : ℕ) : smallInductiveDimension (Cube n) = n := by
  obtain ⟨Z, h1, h2⟩ := cube_decomposition n
  refine smallInductiveDimension_eq n
    (hasSmallInductiveDimensionLT_of_decomposition (n + 1) _ Z h1 h2) fun h => ?_
  cases n with
  | zero => exact (hasSmallInductiveDimensionLT_zero_iff.1 h).elim fun _ => 0
  | succ n => exact not_dimLE_cube n (dimLE_of_ind h)

end MetricCompletionsInd
