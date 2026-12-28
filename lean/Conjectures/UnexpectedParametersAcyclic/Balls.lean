import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Conjectures.UnexpectedParametersAcyclic.CrossPolytope
import Conjectures.UnexpectedParametersAcyclic.CycleCone

/-!
# The two families of complexes are balls
-/

namespace UnexpectedParametersAcyclic

open Finset HollebenSkeletonQuestions

/-! ### The join of an edge with the boundary of a cross-polytope -/

section EdgeJoin

variable {s : ℕ}

/-- The cross-polytope in the Euclidean space. -/
def crossBody (s : ℕ) : Set (EuclideanSpace ℝ (Fin (s + 1))) := {y | ∑ i, |y i| ≤ 1}

theorem isBall_of_crossBody {V : Type*} [Fintype V] {Δ : PreAbstractSimplicialComplex V}
    (h : realization Δ ≃ₜ crossBody s) : IsBall Δ (s + 1) := by
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin (s + 1)) => ∑ i, |y i| := by fun_prop
  have hclosed : IsClosed (crossBody s) := isClosed_le hcont continuous_const
  have hconv : Convex ℝ (crossBody s) := by
    intro x hx y hy a b ha hb hab
    calc ∑ i, |(a • x + b • y) i| ≤ ∑ i, (a * |x i| + b * |y i|) := sum_le_sum fun i _ => by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * ∑ i, |x i| + b * ∑ i, |y i| := by rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by rw [mul_one, mul_one, hab]
  have hint : (interior (crossBody s)).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨{y | ∑ i, |y i| < 1}, fun y (hy : ∑ i, |y i| < 1) => hy.le,
      isOpen_lt hcont continuous_const, by simp⟩⟩
  have hbd : Bornology.IsBounded (crossBody s) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (s + 1))))
      (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    have h1 : ∀ i, ‖y i‖ ^ 2 ≤ |y i| := fun i => by
      have h2 : |y i| ≤ 1 := (single_le_sum (fun j _ => abs_nonneg (y j)) (mem_univ i)).trans hy
      rw [Real.norm_eq_abs, pow_two]
      exact mul_le_of_le_one_left (abs_nonneg _) h2
    exact (sum_le_sum fun i _ => h1 i).trans hy
  obtain ⟨e, -, he, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hbd
  rw [hclosed.closure_eq] at he
  exact ⟨h.trans ((e.image _).trans (.setCongr he))⟩

theorem mem_realization_edgeJoin {x : Bool ⊕ (Fin s × Bool) → ℝ} :
    x ∈ realization (edgeJoin s) ↔ (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧
      ∀ i, x (.inr (i, true)) = 0 ∨ x (.inr (i, false)) = 0 := by
  refine and_congr_right fun _ => and_congr_right fun h1 => ?_
  constructor
  · rintro ⟨t, ht, hx⟩ i
    by_contra h
    rw [not_or] at h
    exact isFace_edgeJoin.mp (.inr ht) i ⟨hx _ h.1, hx _ h.2⟩
  · intro h
    refine ⟨univ.filter fun v => x v ≠ 0, (isFace_edgeJoin.mpr fun i hi => ?_).resolve_left ?_,
      fun v hv => by simpa using hv⟩
    · simp only [mem_filter, mem_univ, true_and] at hi
      exact (h i).elim hi.1 hi.2
    · obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ v, x v ≠ 0)
      exact Nonempty.ne_empty ⟨v, by simpa using hv⟩

theorem sum_edgeJoin (x : Bool ⊕ (Fin s × Bool) → ℝ) : ∑ v, x v =
    x (.inl true) + x (.inl false) + ∑ i, (x (.inr (i, true)) + x (.inr (i, false))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]; simp

/-- The realization of the join is homeomorphic to a cross-polytope. -/
noncomputable def edgeJoinHomeomorph (s : ℕ) : realization (edgeJoin s) ≃ₜ crossBody s where
  toFun x := ⟨WithLp.toLp 2 (Fin.cons (x.1 (.inl true) - x.1 (.inl false))
      fun i => x.1 (.inr (i, true)) - x.1 (.inr (i, false))), by
    obtain ⟨h0, h1, -⟩ := mem_realization_edgeJoin.mp x.2
    have h2 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |a - b| ≤ a + b := fun a b ha hb =>
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [sum_edgeJoin] at h1
    simp only [crossBody, Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← h1]
    exact add_le_add (h2 _ _ (h0 _) (h0 _)) (sum_le_sum fun i _ => h2 _ _ (h0 _) (h0 _))⟩
  invFun y := ⟨fun v => match v with
      | .inl true => (1 - ∑ i : Fin s, |y.1 i.succ| + y.1 0) / 2
      | .inl false => (1 - ∑ i : Fin s, |y.1 i.succ| - y.1 0) / 2
      | .inr (i, true) => max (y.1 i.succ) 0
      | .inr (i, false) => max (-y.1 i.succ) 0, by
    have hy : ∑ i, |y.1 i| ≤ 1 := y.2
    rw [Fin.sum_univ_succ] at hy
    refine mem_realization_edgeJoin.mpr ⟨?_, ?_, fun i => ?_⟩
    · rintro ((_ | _) | ⟨i, _ | _⟩)
      · have := le_abs_self (y.1 0); simp only; linarith
      · have := neg_abs_le (y.1 0); simp only; linarith
      · exact le_max_right _ _
      · exact le_max_right _ _
    · rw [sum_edgeJoin]
      have h3 : ∀ z : ℝ, max z 0 + max (-z) 0 = |z| := fun z => by
        rcases le_total 0 z with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
        · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
      simp only [h3]
      ring
    · rcases le_total 0 (y.1 i.succ) with h | h
      · exact .inr (max_eq_right (by linarith))
      · exact .inl (max_eq_right h)⟩
  left_inv x := by
    obtain ⟨h0, h1, h2⟩ := mem_realization_edgeJoin.mp x.2
    rw [sum_edgeJoin] at h1
    have h3 : ∀ i, |x.1 (.inr (i, true)) - x.1 (.inr (i, false))| =
        x.1 (.inr (i, true)) + x.1 (.inr (i, false)) := fun i => by
      rcases h2 i with h | h <;> rw [h]
      · rw [zero_sub, abs_neg, abs_of_nonneg (h0 _), zero_add]
      · rw [sub_zero, abs_of_nonneg (h0 _), add_zero]
    ext v
    rcases v with (_ | _) | ⟨i, _ | _⟩
    · simp only [Fin.cons_succ, Fin.cons_zero, h3]; linarith
    · simp only [Fin.cons_succ, Fin.cons_zero, h3]; linarith
    · simp only [Fin.cons_succ]
      rcases h2 i with h | h <;> rw [h]
      · simpa using h0 _
      · simpa using h0 _
    · simp only [Fin.cons_succ]
      rcases h2 i with h | h <;> rw [h]
      · simpa using h0 _
      · simpa using h0 _
  right_inv y := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]; ring
    · simp only [Fin.cons_succ]
      rcases le_total 0 (y.1 i.succ) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ((continuous_apply _).comp continuous_subtype_val).sub
        ((continuous_apply _).comp continuous_subtype_val)
    · exact ((continuous_apply _).comp continuous_subtype_val).sub
        ((continuous_apply _).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    rcases v with (_ | _) | ⟨i, _ | _⟩ <;> simp only <;> fun_prop

theorem isBall_edgeJoin (s : ℕ) : IsBall (edgeJoin s) (s + 1) :=
  isBall_of_crossBody (edgeJoinHomeomorph s)

end EdgeJoin

/-! ### The cone over a cycle -/

/-- Two continuous images of a compact space under maps with the same fibres are homeomorphic. -/
theorem nonempty_homeomorph {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] {A : X → Y} {B : X → Z}
    (hA : Continuous A) (hB : Continuous B) (hA' : A.Surjective) (hB' : B.Surjective)
    (h : ∀ x y, A x = A y ↔ B x = B y) : Nonempty (Y ≃ₜ Z) := by
  let f : C(X, Y) := ⟨A, hA⟩
  let g : C(X, Z) := ⟨B, hB⟩
  have hf : Topology.IsQuotientMap f := hA.isClosedMap.isQuotientMap hA hA'
  have hg : Topology.IsQuotientMap g := hB.isClosedMap.isQuotientMap hB hB'
  have hker : Setoid.ker f = Setoid.ker g := Setoid.ext fun x y => h x y
  have e := hg.homeomorph
  rw [← hker] at e
  exact ⟨hf.homeomorph.symm.trans e⟩

section Cycle

variable {n : ℕ}

/-- The barycentric coordinate of the vertex `i` for a point of the circle of length `n`. -/
noncomputable def hat (i : ZMod n) (θ : AddCircle (n : ℝ)) : ℝ :=
  max 0 (1 - ‖θ - ((i.val : ℝ) : AddCircle (n : ℝ))‖)

theorem continuous_hat (i : ZMod n) : Continuous (hat i) := by unfold hat; fun_prop

theorem coe_eq_coe {k l : ℤ} (h : (k : ZMod n) = l) (f : ℝ) :
    ((k + f : ℝ) : AddCircle (n : ℝ)) = ((l + f : ℝ) : AddCircle (n : ℝ)) := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨c, ?_⟩
  have : (l : ℝ) - k = n * c := by exact_mod_cast hc
  rw [zsmul_eq_mul]
  linarith

theorem hat_apply [NeZero n] (hn : 3 ≤ n) (i : ZMod n) (k : ℤ) {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    hat i ((k + f : ℝ) : AddCircle (n : ℝ)) =
      (if i = k then 1 - f else 0) + if i = k + 1 then f else 0 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : ((i.val : ℤ) : ZMod n) = i := by simp
  have hnorm : ∀ x : ℝ, |x| ≤ 1 → ‖(x : AddCircle (n : ℝ))‖ = |x| := fun x hx => by
    rw [AddCircle.norm_coe_eq_abs_iff _ (by linarith), abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)]
    linarith
  have hsub : ∀ l : ℤ, i = l → ∀ g : ℝ, ((l + g : ℝ) : AddCircle (n : ℝ)) -
      ((i.val : ℝ) : AddCircle (n : ℝ)) = (g : AddCircle (n : ℝ)) := fun l hl g => by
    have h2 := coe_eq_coe (k := l) (l := i.val) (by rw [hi, hl]) g
    rw [h2, ← AddCircle.coe_sub]
    congr 1
    push_cast; ring
  rw [hat]
  by_cases hk : i = k
  · have h3 : i ≠ k + 1 := fun e => add_one_ne hn (k : ZMod n) (e.symm.trans hk)
    rw [ite_eq_left hk, ite_eq_right h3, add_zero, hsub k hk, hnorm f (by rwa [abs_of_nonneg h0]),
      abs_of_nonneg h0, max_eq_right (by linarith)]
  · rw [ite_eq_right hk, zero_add]
    by_cases hk1 : i = k + 1
    · have h3 : |f - 1| = 1 - f := by rw [abs_of_nonpos (by linarith)]; ring
      have h4 := hsub (k + 1) (by push_cast; exact hk1) (f - 1)
      rw [show ((k + 1 : ℤ) : ℝ) + (f - 1) = k + f by push_cast; ring] at h4
      rw [ite_eq_left hk1, h4, hnorm _ (by rw [h3]; linarith), h3, max_eq_right (by linarith)]
      ring
    · rw [ite_eq_right hk1, ← AddCircle.coe_sub, AddCircle.norm_eq]
      apply max_eq_left
      generalize round (((n : ℝ)⁻¹ * (k + f - i.val))) = c
      let j : ℤ := k - i.val - c * n
      have hj : ((j : ℤ) : ZMod n) = k - i := by simp [j]
      have h3 : (k : ℝ) + f - i.val - c * n = j + f := by simp only [j]; push_cast; ring
      have hj0 : j ≠ 0 := fun e => hk (by
        rw [e, Int.cast_zero] at hj; exact (sub_eq_zero.mp hj.symm).symm)
      have hj1 : j ≠ -1 := fun e => hk1 (by
        rw [e] at hj; push_cast at hj; linear_combination hj)
      rw [h3]
      rcases (by omega : 1 ≤ j ∨ j ≤ -2) with h | h
      · have : (1 : ℝ) ≤ j := by exact_mod_cast h
        have := le_abs_self (j + f)
        linarith
      · have : (j : ℝ) ≤ -2 := by exact_mod_cast h
        have := neg_le_abs (j + f)
        linarith

theorem exists_coe (θ : AddCircle (n : ℝ)) : ∃ (k : ℤ) (f : ℝ), 0 ≤ f ∧ f < 1 ∧
    θ = ((k + f : ℝ) : AddCircle (n : ℝ)) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact ⟨⌊t⌋, Int.fract t, Int.fract_nonneg t, Int.fract_lt_one t, by rw [Int.floor_add_fract]⟩

theorem hat_injective [NeZero n] (hn : 3 ≤ n) {θ η : AddCircle (n : ℝ)}
    (h : ∀ i, hat i θ = hat i η) : θ = η := by
  obtain ⟨k, f, h0, h1, rfl⟩ := exists_coe θ
  obtain ⟨l, g, g0, g1, rfl⟩ := exists_coe η
  simp only [hat_apply hn _ _ h0 h1.le, hat_apply hn _ _ g0 g1.le] at h
  have hk := h k
  have hk1 := h (k + 1)
  rw [ite_eq_left rfl, ite_eq_right (add_one_ne hn _).symm] at hk
  rw [ite_eq_right (add_one_ne hn _), ite_eq_left rfl] at hk1
  by_cases h2 : (k : ZMod n) = l
  · rw [ite_eq_left h2, ite_eq_right fun e => add_one_ne hn _ (e.symm.trans h2)] at hk
    have : f = g := by linarith
    rw [this]
    exact coe_eq_coe h2 g
  · rw [ite_eq_right h2] at hk
    by_cases h3 : (k : ZMod n) = l + 1
    · rw [h3, ite_eq_right (add_two_ne hn _), ite_eq_right (add_one_ne hn _)] at hk1
      rw [ite_eq_left h3] at hk
      linarith
    · rw [ite_eq_right h3] at hk
      linarith

theorem mem_realization_cycleCone {x : Unit ⊕ ZMod n → ℝ} [NeZero n] :
    x ∈ realization (cycleCone n) ↔ (∀ v, 0 ≤ x v) ∧ x (.inl ()) + ∑ i, x (.inr i) = 1 ∧
      ∃ i, ∀ j, x (.inr j) ≠ 0 → j = i ∨ j = i + 1 := by
  have h2 : ∑ v, x v = x (.inl ()) + ∑ i, x (.inr i) := by rw [Fintype.sum_sum_type]; simp
  rw [← h2]
  refine and_congr_right fun _ => and_congr_right fun h1 => ?_
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨i, hi⟩ := isFace_cycleCone.mp (.inr ht)
    exact ⟨i, fun j hj => by simpa using hi (mem_toRight.mpr (hx _ hj))⟩
  · rintro ⟨i, hi⟩
    refine ⟨univ.filter fun v => x v ≠ 0,
      (isFace_cycleCone.mpr ⟨i, fun j hj => ?_⟩).resolve_left ?_, fun v hv => by simpa using hv⟩
    · have := (mem_filter.mp (mem_toRight.mp hj)).2
      simpa using hi j this
    · obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ v, x v ≠ 0)
      exact Nonempty.ne_empty ⟨v, by simpa using hv⟩

theorem sum_ite_add [NeZero n] (k : ZMod n) (a b : ℝ) :
    ∑ i, ((if i = k then a else 0) + if i = k + 1 then b else 0) = a + b := by
  rw [sum_add_distrib]; simp

/-- The point of the cone with distance `r` from the apex in the direction `θ`. -/
noncomputable def conePoint [NeZero n] (hn : 3 ≤ n)
    (p : Set.Icc (0 : ℝ) 1 × AddCircle (n : ℝ)) : realization (cycleCone n) :=
  ⟨Sum.elim (fun _ => 1 - p.1.1) fun i => p.1.1 * hat i p.2, by
    obtain ⟨⟨r, r0, r1⟩, θ⟩ := p
    obtain ⟨k, f, h0, h1, rfl⟩ := exists_coe θ
    refine mem_realization_cycleCone.mpr ⟨?_, ?_, k, fun j hj => ?_⟩
    · rintro (_ | i)
      · exact sub_nonneg.mpr r1
      · exact mul_nonneg r0 (le_max_left _ _)
    · simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, hat_apply hn _ _ h0 h1.le, sum_ite_add]
      ring
    · simp only [Sum.elim_inr, hat_apply hn _ _ h0 h1.le] at hj
      by_contra h
      rw [not_or] at h
      rw [ite_eq_right h.1, ite_eq_right h.2] at hj
      simp at hj⟩

theorem continuous_conePoint [NeZero n] (hn : 3 ≤ n) : Continuous (conePoint hn) := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  rcases v with _ | i
  · simp only [Sum.elim_inl]; fun_prop
  · simp only [Sum.elim_inr]
    exact (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_hat i).comp continuous_snd)

theorem conePoint_surjective [NeZero n] (hn : 3 ≤ n) : (conePoint hn).Surjective := by
  rintro ⟨x, hx⟩
  obtain ⟨h0, h1, i, hi⟩ := mem_realization_cycleCone.mp hx
  have hne := (add_one_ne hn i).symm
  have hsum : ∑ j, x (.inr j) = x (.inr i) + x (.inr (i + 1)) := by
    rw [← sum_pair (f := fun j => x (.inr j)) hne]
    refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
    by_contra h
    exact hj (by simpa using hi j h)
  rw [hsum] at h1
  have hi0 := h0 (.inr i)
  have hi1 := h0 (.inr (i + 1))
  have hv := h0 (.inl ())
  have hik : i = ((i.val : ℤ) : ZMod n) := by simp
  let r : ℝ := x (.inr i) + x (.inr (i + 1))
  have hr : 0 ≤ r := add_nonneg hi0 hi1
  refine ⟨⟨⟨r, hr, by simp only [r]; linarith⟩,
    (((i.val : ℤ) + x (.inr (i + 1)) / r : ℝ) : AddCircle (n : ℝ))⟩, ?_⟩
  ext v
  rcases v with ⟨⟩ | j
  · simp only [conePoint, Sum.elim_inl, r]; linarith
  · simp only [conePoint, Sum.elim_inr]
    rw [hat_apply hn _ _ (div_nonneg hi1 hr) (div_le_one_of_le₀ (by simp only [r]; linarith) hr),
      ← hik]
    have key : ∀ a b : ℝ, r * (x (.inr (i + 1)) / r) = x (.inr (i + 1)) := fun _ _ => by
      rcases hr.eq_or_lt with h | h
      · rw [← h, zero_mul]; simp only [r] at h; linarith
      · exact mul_div_cancel₀ _ h.ne'
    by_cases h2 : j = i
    · subst h2
      rw [ite_eq_left rfl, ite_eq_right hne, add_zero, mul_sub, key 0 0]
      simp only [r]; ring
    · by_cases h3 : j = i + 1
      · subst h3
        rw [ite_eq_right h2, ite_eq_left rfl, zero_add, key 0 0]
      · rw [ite_eq_right h2, ite_eq_right h3, add_zero, mul_zero]
        by_contra h
        exact (hi j (Ne.symm h)).elim h2 h3

/-- The point of the disc with distance `r` from the centre in the direction `θ`. -/
noncomputable def discPoint (n : ℕ) (p : Set.Icc (0 : ℝ) 1 × AddCircle (n : ℝ)) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨Complex.orthonormalBasisOneI.repr ((p.1.1 : ℂ) * AddCircle.toCircle p.2), by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
    exact p.1.2.2⟩

theorem continuous_discPoint (n : ℕ) : Continuous (discPoint n) := by
  refine Continuous.subtype_mk ((LinearIsometryEquiv.continuous _).comp ?_) _
  exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd))

theorem discPoint_surjective [NeZero n] : (discPoint n).Surjective := by
  rintro ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective y
  rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map] at hy
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle hn).surjective (Circle.exp z.arg)
  rw [AddCircle.homeomorphCircle_apply] at hθ
  refine ⟨⟨⟨‖z‖, norm_nonneg _, hy⟩, θ⟩, Subtype.ext ?_⟩
  simp only [discPoint, hθ, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

theorem isBall_cycleCone [NeZero n] (hn : 3 ≤ n) : IsBall (cycleCone n) 2 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : Fact ((0 : ℝ) < n) := ⟨hpos⟩
  refine nonempty_homeomorph (continuous_conePoint hn) (continuous_discPoint n)
    (conePoint_surjective hn) discPoint_surjective ?_
  rintro ⟨⟨r, r0, r1⟩, θ⟩ ⟨⟨q, q0, q1⟩, η⟩
  constructor
  · intro h
    have h1 : 1 - r = 1 - q := congrFun (congrArg Subtype.val h) (.inl ())
    obtain rfl : r = q := by linarith
    rcases r0.eq_or_lt with rfl | hr
    · simp [discPoint]
    · have h2 : θ = η := hat_injective hn fun i =>
        mul_left_cancel₀ hr.ne' (congrFun (congrArg Subtype.val h) (.inr i))
      rw [h2]
  · intro h
    have h1 : (r : ℂ) * AddCircle.toCircle θ = q * AddCircle.toCircle η :=
      Complex.orthonormalBasisOneI.repr.injective (congrArg Subtype.val h)
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg r0,
      abs_of_nonneg q0] at h2
    subst h2
    rcases r0.eq_or_lt with rfl | hr
    · ext v
      rcases v with _ | i <;> simp [conePoint]
    · have h3 : θ = η := AddCircle.injective_toCircle hpos.ne'
        (Circle.ext (mul_left_cancel₀ (by exact_mod_cast hr.ne') h1))
      rw [h3]

end Cycle

end UnexpectedParametersAcyclic
