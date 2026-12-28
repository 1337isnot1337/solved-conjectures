import Conjectures.AlonTorusSpine.Lift
import Conjectures.AlonTorusSpine.Isoperimetry
import Conjectures.AlonTorusSpine.Level
import Conjectures.AlonTorusSpine.Kernel
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Average

/-!
# The lower bound (Step 3)

The lifted complement `D` of a spine is smoothed with the kernel: `u x` is the probability that
`x + z ∈ D`. The level sets of `u` above `1/2` satisfy the hypothesis of the isoperimetric
inequality, and comparing both sides of that inequality, averaged over the levels, gives
`card_spine_ge` and `theorem_one`.
-/

namespace AlonTorusSpine

open SimpleGraph Finset MeasureTheory
open scoped ENNReal

/-- The properties of the lifted complement of `S` found in Step 2. -/
structure IsLiftedComplement {m d : ℕ} (S : Finset (Fin d → ZMod m)) (D : Set (Fin d → ℤ)) :
    Prop where
  avoids : ∀ x ∈ D, proj m x ∉ S
  covers : ∀ x, proj m x ∉ S → ∃ v : Fin d → ℤ, x + (m : ℤ) • v ∈ D
  unique : ∀ x ∈ D, ∀ y ∈ D, proj m x = proj m y → x = y
  closed : ∀ x ∈ D, ∀ y, (lattice d).Adj x y → proj m y ∉ S → y ∈ D

/-- The smoothed indicator function `u` of `D`. -/
noncomputable def smooth {d : ℕ} (D : Set (Fin d → ℤ)) (x : Fin d → ℤ) : ℝ :=
  (kernel d).real {z | x + z ∈ D}

/-- The smoothed indicator function `g` of `S`. -/
noncomputable def smoothSpine {m d : ℕ} (S : Finset (Fin d → ZMod m)) (y : Fin d → ZMod m) : ℝ :=
  (kernel d).real {z | y + proj m z ∈ S}

theorem smooth_nonneg {d : ℕ} (D : Set (Fin d → ℤ)) (x : Fin d → ℤ) : 0 ≤ smooth D x :=
  measureReal_nonneg

theorem smooth_le_one {d : ℕ} (D : Set (Fin d → ℤ)) (x : Fin d → ℤ) : smooth D x ≤ 1 :=
  measureReal_le_one

section
variable {m d : ℕ} {S : Finset (Fin d → ZMod m)} {D : Set (Fin d → ℤ)}

/-- (a) The values of `u` on points with the same image add up to at most `1`. -/
theorem sum_smooth_le (hD : IsLiftedComplement S D) (T : Finset (Fin d → ℤ))
    (hT : ∀ x ∈ T, ∀ y ∈ T, proj m x = proj m y) : ∑ x ∈ T, smooth D x ≤ 1 := by
  have hdis : Set.PairwiseDisjoint (T : Set (Fin d → ℤ)) fun x => {z | x + z ∈ D} := by
    intro x hx y hy hne
    refine Set.disjoint_left.2 fun z hz hz' => hne ?_
    refine add_right_cancel (hD.unique _ hz _ hz' ?_)
    rw [proj_add, proj_add, hT x hx y hy]
  have h1 := measureReal_biUnion_finset (μ := kernel d) hdis
    fun x _ => (Set.to_countable _).measurableSet
  unfold smooth
  rw [← h1]
  exact measureReal_le_one

/-- (b) Neighbouring values of `u` differ by a factor of at most `3/2`. -/
theorem smooth_step {x y : Fin d → ℤ} (h : (lattice d).Adj x y) :
    smooth D y ≤ 3 / 2 * smooth D x := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (kernel_shift_le h D)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1

/-- (c) Between neighbours `u` increases by at most `g`. -/
theorem smooth_le_add (hD : IsLiftedComplement S D) {x y : Fin d → ℤ}
    (h : (lattice d).Adj x y) : smooth D y ≤ smooth D x + smoothSpine S (proj m x) := by
  refine le_trans (measureReal_mono (s₂ := {z | x + z ∈ D} ∪ {z | proj m x + proj m z ∈ S}) ?_)
    (measureReal_union_le _ _)
  intro z hz
  by_cases hS : proj m (x + z) ∈ S
  · right
    rw [proj_add] at hS
    exact hS
  · left
    refine hD.closed _ hz _ ?_ hS
    have := lattice_adj_add z h.symm
    rwa [add_comm z, add_comm z] at this

/-- Double counting: for random finite sets `L ω`, the expected number of `y` such that `y + L ω`
meets `S` is at most the expected size of `L ω` times `|S|`. -/
theorem sum_measure_le [NeZero m] {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) (L : Ω → Finset (Fin d → ZMod m)) :
    ∑ y, μ {ω | ∃ c ∈ L ω, y + c ∈ S} ≤ (∫⁻ ω, (#(L ω) : ℝ≥0∞) ∂μ) * #S := by
  classical
  have hm : ∀ s : Set Ω, MeasurableSet s := fun s => (Set.to_countable s).measurableSet
  calc ∑ y, μ {ω | ∃ c ∈ L ω, y + c ∈ S}
      = ∑ y, ∫⁻ ω, {ω | ∃ c ∈ L ω, y + c ∈ S}.indicator 1 ω ∂μ :=
        sum_congr rfl fun y _ => (lintegral_indicator_one (hm _)).symm
    _ = ∫⁻ ω, ∑ y, {ω | ∃ c ∈ L ω, y + c ∈ S}.indicator 1 ω ∂μ :=
        (lintegral_finsetSum _ fun y _ => measurable_of_countable _).symm
    _ ≤ ∫⁻ ω, (#(L ω) : ℝ≥0∞) * #S ∂μ := by
        refine lintegral_mono fun ω => ?_
        have h1 : ∑ y, {ω | ∃ c ∈ L ω, y + c ∈ S}.indicator (1 : Ω → ℝ≥0∞) ω
            = #(univ.filter fun y => ∃ c ∈ L ω, y + c ∈ S) := by
          simp [Set.indicator_apply]
        rw [h1]
        have h2 : (univ.filter fun y => ∃ c ∈ L ω, y + c ∈ S)
            ⊆ ((L ω) ×ˢ S).image fun p => p.2 - p.1 := by
          intro y hy
          obtain ⟨c, hc, hcS⟩ := (mem_filter.1 hy).2
          exact mem_image.2 ⟨(c, y + c), mem_product.2 ⟨hc, hcS⟩, by simp⟩
        have h3 := (card_le_card h2).trans card_image_le
        rw [card_product] at h3
        rw [← Nat.cast_mul]
        exact Nat.cast_le.2 h3
    _ = _ := lintegral_mul_const _ (measurable_of_countable _)

/-- `∑ g ≤ |S|`. -/
theorem sum_smoothSpine_le [NeZero m] : ∑ y, smoothSpine S y ≤ #S := by
  have h1 := sum_measure_le (S := S) (kernel d) fun z => {proj m z}
  simp only [mem_singleton, exists_eq_left, card_singleton, Nat.cast_one, lintegral_const,
    measure_univ, mul_one, one_mul] at h1
  have h2 := ENNReal.toReal_mono (by simp) h1
  rwa [ENNReal.toReal_sum fun y _ => measure_ne_top _ _, ENNReal.toReal_natCast] at h2

end

/-- Any two lattice points are joined by a walk whose length is their `ℓ¹` distance. -/
theorem exists_walk {d : ℕ} (n : ℕ) : ∀ a b : Fin d → ℤ, ∑ i, (b i - a i).natAbs = n →
    ∃ w : (lattice d).Walk a b, w.length = n := by
  induction n with
  | zero =>
    intro a b h
    have : a = b := funext fun i => by
      have := (sum_eq_zero_iff.1 h) i (mem_univ i); omega
    subst this
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro a b h
    obtain ⟨i, hi⟩ : ∃ i, b i - a i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at h
    obtain ⟨e, he, hlt⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        (b i - (a i + e)).natAbs + 1 = (b i - a i).natAbs := by
      rcases lt_or_gt_of_ne hi with h1 | h1
      · exact ⟨-1, Or.inr rfl, by omega⟩
      · exact ⟨1, Or.inl rfl, by omega⟩
    have hadj : (lattice d).Adj a (Function.update a i (a i + e)) :=
      lattice_adj.2 ⟨i, by simp only [Function.update_self]; omega,
        fun j hj => by simp [Function.update_of_ne hj]⟩
    obtain ⟨w, hw⟩ := ih (Function.update a i (a i + e)) b (by
      rw [← add_sum_erase _ _ (mem_univ i)] at h ⊢
      have h2 : ∑ j ∈ univ.erase i, (b j - Function.update a i (a i + e) j).natAbs
          = ∑ j ∈ univ.erase i, (b j - a j).natAbs :=
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [h2, Function.update_self]
      omega)
    exact ⟨.cons hadj w, by simp [hw]⟩

/-- A lattice walk from `p.1` to `p.2` whose length is their `ℓ¹` distance. -/
noncomputable def pathBetween {d : ℕ} (p : (Fin d → ℤ) × (Fin d → ℤ)) :
    (lattice d).Walk p.1 p.2 := (exists_walk _ p.1 p.2 rfl).choose

theorem length_pathBetween {d : ℕ} (p : (Fin d → ℤ) × (Fin d → ℤ)) :
    (pathBetween p).length = ∑ i, (p.2 i - p.1 i).natAbs := (exists_walk _ p.1 p.2 rfl).choose_spec

section
variable {m d : ℕ} {S : Finset (Fin d → ZMod m)} {D : Set (Fin d → ℤ)}

/-- The images in the torus of the vertices of the path from `p.1` to `p.2`. -/
noncomputable def pathVertices (m : ℕ) {d : ℕ} (p : (Fin d → ℤ) × (Fin d → ℤ)) :
    Finset (Fin d → ZMod m) := by
  classical exact ((pathBetween p).support.map (proj m)).toFinset

theorem mem_pathVertices {p : (Fin d → ℤ) × (Fin d → ℤ)} {t : Fin d → ℤ}
    (h : t ∈ (pathBetween p).support) : proj m t ∈ pathVertices m p := by
  classical
  rw [pathVertices, List.mem_toFinset]
  exact List.mem_map_of_mem h

/-- The mean number of vertices of the path is at most `1 + 5d`. -/
theorem lintegral_card_pathVertices :
    ∫⁻ p, (#(pathVertices m p) : ℝ≥0∞) ∂((kernel d).prod (kernel d))
      ≤ ENNReal.ofReal (1 + 5 * d) := by
  have h1 : ∀ p : (Fin d → ℤ) × (Fin d → ℤ), (#(pathVertices m p) : ℝ≥0∞)
      ≤ 1 + ∑ i, (((p.1 i).natAbs : ℝ≥0∞) + ((p.2 i).natAbs : ℝ≥0∞)) := by
    intro p
    have h2 : #(pathVertices m p) ≤ 1 + ∑ i, ((p.1 i).natAbs + (p.2 i).natAbs) := by
      classical
      rw [pathVertices]
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_map, Walk.length_support, length_pathBetween, add_comm]
      gcongr with i
      omega
    exact_mod_cast h2
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun i _ => measurable_of_countable _]
  have h3 : ∀ i : Fin d, ∫⁻ p : (Fin d → ℤ) × (Fin d → ℤ),
      (((p.1 i).natAbs : ℝ≥0∞) + ((p.2 i).natAbs : ℝ≥0∞)) ∂((kernel d).prod (kernel d))
        = ENNReal.ofReal (24 / 5) := by
    intro i
    rw [lintegral_add_left (measurable_of_countable _),
      measurePreserving_fst.lintegral_comp (f := fun z : Fin d → ℤ => ((z i).natAbs : ℝ≥0∞))
        (measurable_of_countable _),
      measurePreserving_snd.lintegral_comp (f := fun z : Fin d → ℤ => ((z i).natAbs : ℝ≥0∞))
        (measurable_of_countable _), lintegral_natAbs_kernel,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [sum_congr rfl fun i _ => h3 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (0 : ℝ) ≤ d := by positivity
  linarith

/-- The probability that the path from `y + z` to `y + z'` meets `S`. -/
noncomputable def pathMeets (S : Finset (Fin d → ZMod m)) (y : Fin d → ZMod m) : ℝ :=
  ((kernel d).prod (kernel d)).real {p | ∃ c ∈ pathVertices m p, y + c ∈ S}

theorem sum_pathMeets_le [NeZero m] : ∑ y, pathMeets S y ≤ (1 + 5 * d) * #S := by
  have h1 := (sum_measure_le (S := S) ((kernel d).prod (kernel d)) (pathVertices m)).trans
    (mul_le_mul_left lintegral_card_pathVertices _)
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) h1
  rwa [ENNReal.toReal_sum fun y _ => measure_ne_top _ _, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast] at h2

/-- Above every `y` there is a point at which `u` is at least the probability that the path from
`y + z` to `y + z'` avoids `S`. -/
theorem exists_large_lift (hD : IsLiftedComplement S D) (y : Fin d → ZMod m) :
    ∃ x, proj m x = y ∧ 1 - pathMeets S y ≤ smooth D x := by
  obtain ⟨x₀, rfl⟩ := proj_surjective m d y
  set E : Set ((Fin d → ℤ) × (Fin d → ℤ)) :=
    {p | ∃ c ∈ pathVertices m p, proj m x₀ + c ∈ S} with hE
  have hmeas : MeasurableSet E := (Set.to_countable _).measurableSet
  obtain ⟨z, hz⟩ : ∃ z, kernel d (Prod.mk z ⁻¹' E) ≤ ((kernel d).prod (kernel d)) E := by
    rw [Measure.prod_apply hmeas]
    exact exists_le_lintegral (measurable_of_countable _).aemeasurable
  have hz' : (kernel d).real (Prod.mk z ⁻¹' E) ≤ pathMeets S (proj m x₀) :=
    ENNReal.toReal_mono (measure_ne_top _ _) hz
  have hcompl : (kernel d).real (Prod.mk z ⁻¹' E)ᶜ = 1 - (kernel d).real (Prod.mk z ⁻¹' E) :=
    probReal_compl_eq_one_sub (Set.to_countable _).measurableSet
  by_cases hzS : proj m (x₀ + z) ∈ S
  · refine ⟨x₀, rfl, le_trans ?_ (smooth_nonneg D x₀)⟩
    have h1 : Prod.mk z ⁻¹' E = Set.univ := by
      refine Set.eq_univ_of_forall fun z' => ?_
      refine ⟨proj m z, mem_pathVertices (p := (z, z')) (Walk.start_mem_support _), ?_⟩
      rwa [← proj_add]
    rw [h1, probReal_univ] at hz'
    linarith
  · obtain ⟨v, hv⟩ := hD.covers _ hzS
    have hx : proj m (x₀ + (m : ℤ) • v) = proj m x₀ := by rw [proj_add, proj_smul, add_zero]
    refine ⟨x₀ + (m : ℤ) • v, hx, ?_⟩
    have h1 : (Prod.mk z ⁻¹' E)ᶜ ⊆ {z' | x₀ + (m : ℤ) • v + z' ∈ D} := by
      intro z' hz1
      have hQ : ∀ t ∈ (pathBetween (z, z')).support,
          proj m (x₀ + (m : ℤ) • v + t) ∉ S := by
        intro t ht hS
        refine hz1 ⟨proj m t, mem_pathVertices ht, ?_⟩
        rwa [proj_add, hx] at hS
      refine support_subset_of_closed (G := lattice d) (fun t => x₀ + (m : ℤ) • v + t ∈ D)
        (fun t => proj m (x₀ + (m : ℤ) • v + t) ∉ S)
        (fun s t hst hs ht => hD.closed _ hs _ (lattice_adj_add _ hst) ht)
        (pathBetween (z, z')) hQ (Walk.start_mem_support _) ?_ z' (Walk.end_mem_support _)
      rwa [add_right_comm] at hv
    have h2 := measureReal_mono (μ := kernel d) h1
    unfold smooth
    linarith

/-- At most two points with the same image satisfy `u > 1/3`. -/
theorem card_fiber_le (hD : IsLiftedComplement S D) (y : Fin d → ZMod m)
    (T : Finset (Fin d → ℤ)) (hT : ∀ x ∈ T, proj m x = y ∧ 1 / 3 < smooth D x) : #T ≤ 2 := by
  by_contra hcon
  have h1 := sum_smooth_le hD T fun a ha b hb => (hT a ha).1.trans (hT b hb).1.symm
  have h2 : ∑ _x ∈ T, (1 / 3 : ℝ) < ∑ x ∈ T, smooth D x :=
    sum_lt_sum_of_nonempty (card_pos.1 (by omega)) fun x hx => (hT x hx).2
  rw [sum_const, nsmul_eq_mul] at h2
  have h3 : (3 : ℝ) ≤ #T := by exact_mod_cast (by omega : 3 ≤ #T)
  linarith

theorem finite_large [NeZero m] (hD : IsLiftedComplement S D) :
    {x | 1 / 3 < smooth D x}.Finite := by
  refine Set.Finite.of_finite_fibers (proj m) (Set.toFinite _) fun y _ => ?_
  by_contra hinf
  obtain ⟨T, hT, hT3⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  have := card_fiber_le hD y T fun x hx => ⟨(hT hx).2, (hT hx).1⟩
  omega

/-- Two different points with the same image do not both satisfy `u > 1/2`. -/
theorem eq_of_half_lt (hD : IsLiftedComplement S D) {x y : Fin d → ℤ}
    (hxy : proj m x = proj m y) (hx : 1 / 2 < smooth D x) (hy : 1 / 2 < smooth D y) : x = y := by
  classical
  by_contra hne
  have h1 := sum_smooth_le hD {x, y} (by simp [hxy])
  rw [sum_pair hne] at h1
  linarith

/-- The comparison of (1), (2) and the path estimate: `2|S| ≥ λ (m^d/2 - (1 + 5d)|S|)`. -/
theorem card_spine_ge (hm : 3 ≤ m) (hd : 1 ≤ d) (hS : IsSpine m d S) :
    growth m d * ((m : ℝ) ^ d / 2 - (1 + 5 * d) * #S) ≤ 2 * #S := by
  classical
  have : NeZero m := ⟨by omega⟩
  obtain ⟨D, h1, h2, h3, h4⟩ := exists_lifted_complement hm hS
  have hD : IsLiftedComplement S D := ⟨h1, h2, h3, h4⟩
  have hlam : 0 ≤ growth m d := le_trans (div_nonneg (Real.log_nonneg (by
    have : (0 : ℝ) ≤ d := by positivity
    linarith)) (by positivity)) (log_div_le_growth m d)
  set F := (finite_large hD).toFinset with hF
  have hmemF : ∀ x, x ∈ F ↔ 1 / 3 < smooth D x := fun x => by simp [hF]
  let M : (Fin d → ℤ) → ℝ := fun x => ⨆ y : {y // (lattice d).Adj x y}, smooth D y
  have hne : ∀ x : Fin d → ℤ, Nonempty {y // (lattice d).Adj x y} := fun x =>
    ⟨⟨Function.update x ⟨0, hd⟩ (x ⟨0, hd⟩ + 1), lattice_adj.2 ⟨⟨0, hd⟩, by simp,
      fun j hj => by simp [Function.update_of_ne hj]⟩⟩⟩
  have hbdd : ∀ x : Fin d → ℤ, BddAbove (Set.range fun y : {y // (lattice d).Adj x y} =>
      smooth D y) := fun x => ⟨1, by rintro _ ⟨y, rfl⟩; exact smooth_le_one D _⟩
  have hM : ∀ x, M x ≤ smooth D x + smoothSpine S (proj m x) := fun x =>
    have := hne x
    ciSup_le fun y => smooth_le_add hD y.2
  -- the isoperimetric inequality for the level set at a good level
  obtain ⟨t, ht, hle⟩ := exists_level F (smooth D) M (a := 1 / 2) (b := 1) (by norm_num)
    (growth m d)
  have hiso : growth m d * #(F.filter fun x => t < smooth D x)
      ≤ #(F.filter fun x => smooth D x ≤ t ∧ t < M x) := by
    refine (isoperimetry (by omega) _ ?_).trans (Nat.cast_le.2 (card_le_card ?_))
    · intro v hv
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
      have h5 := eq_of_half_lt hD (x := y) (y := y + (m : ℤ) • v)
        (by rw [proj_add, proj_smul, add_zero])
        (ht.1.trans_lt (mem_filter.1 hy).2) (ht.1.trans_lt (mem_filter.1 hx).2)
      have h6 : (m : ℤ) • v = 0 := by simpa using h5.symm
      rcases smul_eq_zero.1 h6 with h7 | h7
      · omega
      · exact hv h7
    · intro x hx
      obtain ⟨hxD, y, hy, hyx⟩ := mem_outer.1 hx
      have hy' := (mem_filter.1 hy).2
      have hxF : x ∈ F := by
        rw [hmemF]
        have := smooth_step (D := D) hyx.symm
        have := ht.1
        linarith
      refine mem_filter.2 ⟨hxF, ?_, ?_⟩
      · by_contra hcon
        exact hxD (mem_filter.2 ⟨hxF, not_le.1 hcon⟩)
      · exact hy'.trans_le (le_ciSup (hbdd x) ⟨y, hyx.symm⟩)
  -- (2): the upper bound for the averaged boundary
  have hup : ∑ x ∈ F, max (min 1 (M x) - max (1 / 2) (smooth D x)) 0 ≤ 2 * #S := by
    have h5 : ∀ x ∈ F, max (min 1 (M x) - max (1 / 2) (smooth D x)) 0
        ≤ smoothSpine S (proj m x) := fun x _ => by
      refine max_le ?_ measureReal_nonneg
      have := min_le_right 1 (M x)
      have := le_max_right (1 / 2) (smooth D x)
      have := hM x
      linarith
    refine (sum_le_sum h5).trans ?_
    rw [← sum_fiberwise F (proj m)]
    calc ∑ y, ∑ x ∈ F with proj m x = y, smoothSpine S (proj m x)
        ≤ ∑ y, 2 * smoothSpine S y := by
          refine sum_le_sum fun y _ => ?_
          rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
          exact_mod_cast card_fiber_le hD y _ fun x hx =>
            ⟨(mem_filter.1 hx).2, (hmemF x).1 (mem_filter.1 hx).1⟩
      _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left sum_smoothSpine_le (by norm_num)
  -- the lower bound for the averaged level sets
  have hlow : (m : ℝ) ^ d / 2 - (1 + 5 * d) * #S
      ≤ ∑ x ∈ F, max (min 1 (smooth D x) - 1 / 2) 0 := by
    rw [← sum_fiberwise F (proj m)]
    have h5 : ∑ y, (1 / 2 - pathMeets S y)
        ≤ ∑ y, ∑ x ∈ F with proj m x = y, max (min 1 (smooth D x) - 1 / 2) 0 := by
      refine sum_le_sum fun y _ => ?_
      obtain ⟨x, hx, hxu⟩ := exists_large_lift hD y
      by_cases hxF : x ∈ F
      · refine le_trans ?_ (single_le_sum
          (f := fun x => max (min 1 (smooth D x) - 1 / 2) 0) (fun _ _ => le_max_right _ _)
          (mem_filter.2 ⟨hxF, hx⟩))
        refine le_trans ?_ (le_max_left _ _)
        rw [min_eq_right (smooth_le_one D x)]
        linarith
      · refine le_trans ?_ (sum_nonneg fun _ _ => le_max_right _ _)
        rw [hmemF] at hxF
        linarith
    refine le_trans ?_ h5
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    have := sum_pathMeets_le (S := S)
    push_cast
    linarith
  have h5 := mul_le_mul_of_nonneg_left hlow hlam
  linarith

end

/-- The denominator in Theorem 1 is positive. -/
theorem denominator_pos (m d : ℕ) :
    (0 : ℝ) < 4 + (10 * d + 2) * (Real.log (2 * d + 1) / m) := by
  have h : 0 ≤ Real.log (2 * (d : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ d := by positivity
    linarith)
  positivity

/-- **Theorem 1.** For all `m ≥ 3` and `d ≥ 1`,
`S₁(m, d) ≥ log(2d+1) / (4 + (10d+2) log(2d+1)/m) * m^(d-1)`. -/
theorem theorem_one {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) :
    Real.log (2 * d + 1) / (4 + (10 * d + 2) * (Real.log (2 * d + 1) / m)) * (m : ℝ) ^ (d - 1)
      ≤ spineNumber m d := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨S, hS, hcard⟩ := exists_minimal_spine m d
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 := card_spine_ge hm hd hS
  have h2 := log_div_le_growth m d
  have hden := denominator_pos m d
  rw [← hcard]
  set l := Real.log (2 * (d : ℝ) + 1) / m with hl
  have hl0 : 0 ≤ l := div_nonneg (Real.log_nonneg (by
    have : (0 : ℝ) ≤ d := by positivity
    linarith)) hmpos.le
  have h3 : l * ((m : ℝ) ^ d / 2 - (1 + 5 * d) * #S) ≤ 2 * #S := by
    rcases le_or_gt 0 ((m : ℝ) ^ d / 2 - (1 + 5 * d) * #S) with h | h
    · exact (mul_le_mul_of_nonneg_right h2 h).trans h1
    · exact (mul_nonpos_of_nonneg_of_nonpos hl0 h.le).trans (by positivity)
  have hpow : (m : ℝ) ^ d = m * (m : ℝ) ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hlog : Real.log (2 * d + 1) * (m : ℝ) ^ (d - 1) = l * (m : ℝ) ^ d := by
    rw [hl, hpow]; field_simp
  rw [div_mul_eq_mul_div, div_le_iff₀ hden, hlog]
  linarith

/-- `S₁(m, d) ≥ (1/5) log(2d+1) m^(d-1)` when `m ≥ (10d+2) log(2d+1)`. -/
theorem theorem_one_large_side {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d)
    (hmd : (10 * d + 2) * Real.log (2 * d + 1) ≤ m) :
    1 / 5 * Real.log (2 * d + 1) * (m : ℝ) ^ (d - 1) ≤ spineNumber m d := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (theorem_one hm hd)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h0 : 0 ≤ Real.log (2 * (d : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ d := by positivity
    linarith)
  have h1 : (10 * (d : ℝ) + 2) * (Real.log (2 * d + 1) / m) ≤ 1 := by
    rw [← mul_div_assoc]; exact (div_le_one hmpos).2 hmd
  rw [le_div_iff₀ (denominator_pos m d)]
  nlinarith

end AlonTorusSpine
