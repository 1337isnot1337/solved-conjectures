import Conjectures.ErdosRogersStarNumber.Crossing
import Conjectures.ErdosRogersStarNumber.Polytope
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weighted multiplicity and equations on faces

For a set `Q` and a locally finite weight `η`, `mult Q η z` is the total weight of the translates
`Q + x` that contain `z`. For a polytope `Q` in a translate of the subspace `V`, this function is
almost everywhere constant along the translates of `V` exactly when opposite faces of `Q` have the
same multiplicity.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

section Basic

variable {E : Type*} [NormedAddCommGroup E]

/-- Only finitely many points of each ball have nonzero weight. -/
def LocallyFiniteWeight (η : E → ℝ) : Prop := ∀ R : ℝ, ({x | η x ≠ 0} ∩ closedBall 0 R).Finite

open Classical in
/-- The indicator function of a set. -/
noncomputable def ind (Q : Set E) (z : E) : ℝ := if z ∈ Q then 1 else 0

omit [NormedAddCommGroup E] in
theorem ind_of_mem {Q : Set E} {z : E} (h : z ∈ Q) : ind Q z = 1 := ite_eq_left h

omit [NormedAddCommGroup E] in
theorem ind_of_notMem {Q : Set E} {z : E} (h : z ∉ Q) : ind Q z = 0 := ite_eq_right h

omit [NormedAddCommGroup E] in
theorem ind_congr {Q Q' : Set E} {z z' : E} (h : z ∈ Q ↔ z' ∈ Q') : ind Q z = ind Q' z' := by
  by_cases hz : z ∈ Q
  · rw [ind_of_mem hz, ind_of_mem (h.1 hz)]
  · rw [ind_of_notMem hz, ind_of_notMem (mt h.2 hz)]

/-- The total weight of the translates `Q + x` that contain `z`. -/
noncomputable def mult (Q : Set E) (η : E → ℝ) (z : E) : ℝ := ∑ᶠ x, η x * ind Q (z - x)

/-- The difference of a weight and its translate. -/
def diff (t : E) (η : E → ℝ) (x : E) : ℝ := η x - η (x + t)

variable {η : E → ℝ} {Q : Set E}

theorem LocallyFiniteWeight.countable (h : LocallyFiniteWeight η) : {x | η x ≠ 0}.Countable := by
  have : {x | η x ≠ 0} = ⋃ n : ℕ, ({x | η x ≠ 0} ∩ closedBall 0 n) := by
    rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  rw [this]
  exact countable_iUnion fun n => (h n).countable

theorem LocallyFiniteWeight.translate (h : LocallyFiniteWeight η) (t : E) :
    LocallyFiniteWeight fun x => η (x + t) := by
  intro R
  refine ((h (R + ‖t‖)).preimage (f := fun x => x + t) (add_left_injective t).injOn).subset ?_
  rintro x ⟨hx, hxR⟩
  refine ⟨hx, ?_⟩
  rw [mem_closedBall, dist_zero_right] at hxR ⊢
  exact (norm_add_le x t).trans (by gcongr)

theorem LocallyFiniteWeight.diff (h : LocallyFiniteWeight η) (t : E) :
    LocallyFiniteWeight (diff t η) := by
  intro R
  refine ((h R).union (h.translate t R)).subset ?_
  rintro x ⟨hx, hxR⟩
  by_cases h0 : η x = 0
  · refine Or.inr ⟨fun h1 => hx ?_, hxR⟩
    have h1 : η (x + t) = 0 := h1
    simp [ErdosRogersStarNumber.diff, h0, h1]
  · exact Or.inl ⟨h0, hxR⟩

/-- In a bounded region the multiplicity is a finite sum. -/
theorem exists_finset (h : LocallyFiniteWeight η) (hQ : Bornology.IsBounded Q) (R : ℝ) :
    ∃ T : Finset E, (∀ x ∈ T, η x ≠ 0) ∧ ∀ T' : Finset E, T ⊆ T' → ∀ u, ‖u‖ ≤ R →
      mult Q η u = ∑ x ∈ T', η x * ind Q (u - x) := by
  obtain ⟨r, hr⟩ := hQ.subset_closedBall 0
  refine ⟨(h (R + r)).toFinset, fun x hx => ((h (R + r)).mem_toFinset.1 hx).1,
    fun T' hT u hu => ?_⟩
  refine finsum_eq_sum_of_support_subset _ fun x hx => Finset.mem_coe.2 (hT ?_)
  rw [Function.mem_support] at hx
  rw [Finite.mem_toFinset]
  refine ⟨left_ne_zero_of_mul hx, ?_⟩
  by_cases hz : u - x ∈ Q
  · have := hr hz
    rw [mem_closedBall, dist_zero_right] at this ⊢
    have h1 := norm_sub_le u (u - x)
    rw [sub_sub_cancel] at h1
    linarith
  · exact absurd (ind_of_notMem hz) (right_ne_zero_of_mul hx)

theorem exists_of_mult_ne_zero {z : E} (h : mult Q η z ≠ 0) : ∃ x, η x ≠ 0 ∧ z - x ∈ Q := by
  by_contra hcon
  push Not at hcon
  refine h (finsum_eq_zero_of_forall_eq_zero fun x => ?_)
  by_cases hx : η x = 0
  · rw [hx, zero_mul]
  · rw [ind_of_notMem (hcon x hx), mul_zero]

theorem mult_shift (Q : Set E) (η : E → ℝ) (t z : E) :
    mult Q (fun x => η (x + t)) z = mult Q η (z + t) := by
  unfold mult
  rw [← finsum_comp_equiv (Equiv.subRight t)]
  refine finsum_congr fun x => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [sub_sub_eq_add_sub]

theorem mult_diff (h : LocallyFiniteWeight η) (hQ : Bornology.IsBounded Q) (t z : E) :
    mult Q (diff t η) z = mult Q η z - mult Q η (z + t) := by
  classical
  rw [← mult_shift]
  obtain ⟨T₁, -, h₁⟩ := exists_finset h hQ ‖z‖
  obtain ⟨T₂, -, h₂⟩ := exists_finset (h.translate t) hQ ‖z‖
  obtain ⟨T₃, -, h₃⟩ := exists_finset (h.diff t) hQ ‖z‖
  rw [h₁ (T₁ ∪ T₂ ∪ T₃) (by grind) z le_rfl, h₂ (T₁ ∪ T₂ ∪ T₃) (by grind) z le_rfl,
    h₃ (T₁ ∪ T₂ ∪ T₃) (by grind) z le_rfl, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [diff, sub_mul]

theorem mult_translate {G H : Set E} {t : E} (h : ∀ u, u ∈ H ↔ u + t ∈ G) (η : E → ℝ) (z : E) :
    mult H η z = mult G η (z + t) := by
  refine finsum_congr fun x => ?_
  rw [ind_congr (h (z - x))]
  congr 2; abel

theorem diff_comm (s t : E) (η : E → ℝ) : diff s (diff t η) = diff t (diff s η) := by
  funext x
  simp only [diff, add_right_comm x s t]; ring

end Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem face_isClosed {Q : Set E} (hQ : IsClosed Q) (n : E) : IsClosed (face Q n) := by
  have : face Q n = Q ∩ ⋂ q' ∈ Q, {q | inner ℝ n q' ≤ inner ℝ n q} := by
    ext; simp [face]
  rw [this]
  exact hQ.inter (isClosed_biInter fun q' _ => isClosed_le continuous_const (by fun_prop))

/-- `Q` lies in a translate of the subspace `V`. -/
def InFlat (Q : Set E) (V : Submodule ℝ E) : Prop := ∀ q ∈ Q, ∀ q' ∈ Q, q - q' ∈ V

theorem InFlat.smul {Q : Set E} {V : Submodule ℝ E} (h : InFlat Q V) (m : ℝ) :
    InFlat (m • Q) V := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  change m • q - m • q' ∈ V
  rw [← smul_sub]
  exact V.smul_mem _ (h q hq q' hq')

theorem InFlat.face {Q : Set E} {V : Submodule ℝ E} (h : InFlat Q V) (n : E) :
    InFlat (face Q n) (V ⊓ (ℝ ∙ n)ᗮ) := by
  intro q hq q' hq'
  refine ⟨h q hq.1 q' hq'.1, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
    sub_eq_zero]
  exact le_antisymm (hq'.2 q hq.1) (hq.2 q' hq'.1)

/-- Near a point off all but one of the supporting hyperplanes, on one side of the remaining one,
membership in `Q` changes exactly for the points of the face. -/
theorem ind_near {Q : Set E} (hQ : IsClosed Q) {V : Submodule ℝ E} {N : Finset E}
    (hN0 : ∀ n ∈ N, n ≠ 0)
    (hN : ∀ q₀ ∈ Q, ∀ z, z - q₀ ∈ V → (∀ n ∈ N, ∃ q ∈ Q, inner ℝ n z ≤ inner ℝ n q) → z ∈ Q)
    {n r : E} (hr : ∀ n' ∈ N, n' ∉ (ℝ ∙ n) → r ∉ face Q n') :
    ∀ᶠ u in 𝓝 (0 : E), u ∈ V → 0 < inner ℝ n u → ind Q (r + u) = ind Q r - ind (face Q n) r := by
  have hcont : Tendsto (fun u : E => r + u) (𝓝 0) (𝓝 r) :=
    (by fun_prop : Continuous fun u : E => r + u).tendsto' _ _ (add_zero r)
  by_cases hrQ : r ∈ Q
  · have h1 : ∀ᶠ u in 𝓝 (0 : E), ∀ n' ∈ N, r ∉ face Q n' →
        ∃ q ∈ Q, inner ℝ n' (r + u) ≤ inner ℝ n' q := by
      refine (Finset.eventually_all _).2 fun n' _ => ?_
      by_cases h : r ∈ face Q n'
      · exact Eventually.of_forall fun u h' => absurd h h'
      · obtain ⟨q, hq, hlt⟩ : ∃ q ∈ Q, inner ℝ n' r < inner ℝ n' q := by
          by_contra hcon
          push Not at hcon
          exact h ⟨hrQ, hcon⟩
        have h2 : Tendsto (fun u : E => inner ℝ n' (r + u)) (𝓝 0) (𝓝 (inner ℝ n' r)) :=
          (by fun_prop : Continuous fun u : E => inner ℝ n' (r + u)).tendsto' _ _ (by simp)
        filter_upwards [h2.eventually (gt_mem_nhds hlt)] with u hu _ using ⟨q, hq, hu.le⟩
    filter_upwards [h1] with u hu huV hpos
    rw [ind_of_mem hrQ]
    by_cases hf : r ∈ face Q n
    · rw [ind_of_mem hf, sub_self, ind_of_notMem fun h => ?_]
      have := hf.2 _ h
      rw [inner_add_right] at this
      linarith
    · rw [ind_of_notMem hf, sub_zero, ind_of_mem]
      refine hN r hrQ _ (by rwa [add_sub_cancel_left]) fun n' hn' => ?_
      by_cases h : r ∈ face Q n'
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (not_not.1 fun h' => hr n' hn' h' h)
        refine ⟨r, hrQ, ?_⟩
        rw [inner_add_right, real_inner_smul_left, real_inner_smul_left]
        have hc : c < 0 := by
          by_contra hc
          have hc0 : c ≠ 0 := fun h0 => hN0 _ hn' (by rw [h0, zero_smul])
          have hc : 0 < c := lt_of_le_of_ne (not_lt.1 hc) (Ne.symm hc0)
          refine hf ⟨hrQ, fun q hq => ?_⟩
          have := h.2 q hq
          rw [real_inner_smul_left, real_inner_smul_left] at this
          exact le_of_mul_le_mul_left this hc
        nlinarith
      · exact hu n' hn' h
  · filter_upwards [hcont.eventually (hQ.isOpen_compl.mem_nhds hrQ)] with u hu _ _
    rw [ind_of_notMem hu, ind_of_notMem hrQ, ind_of_notMem fun h => hrQ h.1, sub_zero]

/-- Near a point off all supporting hyperplanes, membership does not change. -/
theorem ind_near_good {Q : Set E} (hQ : IsClosed Q) {V : Submodule ℝ E} {N : Finset E}
    (hN : ∀ q₀ ∈ Q, ∀ z, z - q₀ ∈ V → (∀ n ∈ N, ∃ q ∈ Q, inner ℝ n z ≤ inner ℝ n q) → z ∈ Q)
    {r : E} (hr : ∀ n' ∈ N, r ∉ face Q n') :
    ∀ᶠ u in 𝓝 (0 : E), u ∈ V → ind Q (r + u) = ind Q r := by
  have hcont : Tendsto (fun u : E => r + u) (𝓝 0) (𝓝 r) :=
    (by fun_prop : Continuous fun u : E => r + u).tendsto' _ _ (add_zero r)
  by_cases hrQ : r ∈ Q
  · have h1 : ∀ᶠ u in 𝓝 (0 : E), ∀ n' ∈ N, ∃ q ∈ Q, inner ℝ n' (r + u) ≤ inner ℝ n' q := by
      refine (Finset.eventually_all _).2 fun n' hn' => ?_
      obtain ⟨q, hq, hlt⟩ : ∃ q ∈ Q, inner ℝ n' r < inner ℝ n' q := by
        by_contra hcon
        push Not at hcon
        exact hr n' hn' ⟨hrQ, hcon⟩
      have h2 : Tendsto (fun u : E => inner ℝ n' (r + u)) (𝓝 0) (𝓝 (inner ℝ n' r)) :=
        (by fun_prop : Continuous fun u : E => inner ℝ n' (r + u)).tendsto' _ _ (by simp)
      filter_upwards [h2.eventually (gt_mem_nhds hlt)] with u hu using ⟨q, hq, hu.le⟩
    filter_upwards [h1] with u hu huV
    rw [ind_of_mem hrQ, ind_of_mem (hN r hrQ _ (by rwa [add_sub_cancel_left]) hu)]
  · filter_upwards [hcont.eventually (hQ.isOpen_compl.mem_nhds hrQ)] with u hu _
    rw [ind_of_notMem hu, ind_of_notMem hrQ]

variable [FiniteDimensional ℝ E]

theorem IsPolytope.normals {Q : Set E} (h : IsPolytope Q) {V : Submodule ℝ E}
    (hV : InFlat Q V) : ∃ N : Finset E, (∀ n ∈ N, n ∈ V ∧ n ≠ 0) ∧
      ∀ q₀ ∈ Q, ∀ z, z - q₀ ∈ V → (∀ n ∈ N, ∃ q ∈ Q, inner ℝ n z ≤ inner ℝ n q) → z ∈ Q := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q₁, hq₁⟩
  · exact ⟨∅, by simp, fun q₀ hq₀ => absurd hq₀ (notMem_empty _)⟩
  · obtain ⟨N, hN, h1⟩ := h.exists_normals (V := V) hq₁
    refine ⟨N, hN, fun q₀ hq₀ z hz hle => h1 z ?_ fun n hn => ?_⟩
    · simpa using V.add_mem hz (hV q₀ hq₀ q₁ hq₁)
    · obtain ⟨q, hq, h2⟩ := hle n hn
      exact ⟨q, hq, hV q hq q₁ hq₁, h2⟩

omit [FiniteDimensional ℝ E] in
/-- A normal in `V` outside the line of `n` is not constant on `V ∩ n^⊥`. -/
theorem exists_inner_ne {V : Submodule ℝ E} {n n' : E} (hn : n ∈ V) (hn0 : n ≠ 0) (hn' : n' ∈ V)
    (h : n' ∉ (ℝ ∙ n)) : ∃ w ∈ V ⊓ (ℝ ∙ n)ᗮ, inner ℝ n' w ≠ 0 := by
  set c := inner ℝ n n' / ‖n‖ ^ 2 with hc
  have hsq : ‖n‖ ^ 2 ≠ 0 := by positivity
  have h1 : inner ℝ n (n' - c • n) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hc]
    field_simp; ring
  refine ⟨n' - c • n, ⟨V.sub_mem hn' (V.smul_mem _ hn),
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 h1⟩, fun h2 => h ?_⟩
  have h3 : inner ℝ (n' - c • n) (n' - c • n) = 0 := by
    rw [inner_sub_left, h2, real_inner_smul_left, h1, mul_zero, sub_zero]
  rw [inner_self_eq_zero, sub_eq_zero] at h3
  exact h3 ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self n)

variable [MeasurableSpace E] [BorelSpace E] {Q : Set E} {V : Submodule ℝ E} {η : E → ℝ}

/-- The function vanishes almost everywhere on each translate of `V`. -/
def ZeroAlong (V : Submodule ℝ E) (f : E → ℝ) : Prop := ∀ z, ∀ᵐ v : V, f (z + v) = 0

/-- The function is almost everywhere constant on each translate of `V`. -/
def ConstAlong (V : Submodule ℝ E) (f : E → ℝ) : Prop := ∀ z, ∃ c, ∀ᵐ v : V, f (z + v) = c

theorem ZeroAlong.constAlong {f : E → ℝ} (h : ZeroAlong V f) : ConstAlong V f := fun z => ⟨0, h z⟩

/-- Opposite faces of `Q` have the same multiplicity along `V`. -/
def FaceEq (V : Submodule ℝ E) (Q : Set E) (η : E → ℝ) : Prop :=
  ∀ n ∈ V, n ≠ 0 → ∀ z, ∀ᵐ w : (V ⊓ (ℝ ∙ n)ᗮ : Submodule ℝ E),
    mult (face Q n) η (z + w) = mult (face Q (-n)) η (z + w)

/-- The local values of the multiplicity on both sides of a hyperplane. -/
theorem local_values (hQ : IsPolytope Q) (hV : InFlat Q V) (hη : LocallyFiniteWeight η) {n : E}
    (hn : n ∈ V) (hn0 : n ≠ 0) (z : E) :
    ∀ᵐ w : (V ⊓ (ℝ ∙ n)ᗮ : Submodule ℝ E), ∀ᶠ u in 𝓝 (0 : E), u ∈ V →
      (0 < inner ℝ n u → mult Q η (z + w + u) = mult Q η (z + w) - mult (face Q n) η (z + w)) ∧
      (inner ℝ n u < 0 → mult Q η (z + w + u) =
        mult Q η (z + w) - mult (face Q (-n)) η (z + w)) := by
  classical
  obtain ⟨N, hN, hcrit⟩ := hQ.normals hV
  have hgen : ∀ᵐ w : (V ⊓ (ℝ ∙ n)ᗮ : Submodule ℝ E), ∀ x ∈ {x | η x ≠ 0}, ∀ n' ∈ N,
      n' ∉ (ℝ ∙ n) → z + w - x ∉ face Q n' := by
    rw [ae_ball_iff hη.countable]
    intro x _
    rw [Finset.eventually_all]
    intro n' hn'
    by_cases hs : n' ∈ (ℝ ∙ n)
    · exact Eventually.of_forall fun _ h => absurd hs h
    rcases (face Q n').eq_empty_or_nonempty with he | ⟨q, hq⟩
    · exact Eventually.of_forall fun _ _ => by rw [he]; exact notMem_empty _
    filter_upwards [ae_inner_ne (exists_inner_ne hn hn0 (hN n' hn').1 hs)
      (inner ℝ n' q - inner ℝ n' (z - x))] with w hw _ hmem
    refine hw ?_
    rw [eq_sub_iff_add_eq, ← inner_add_right, show (w : E) + (z - x) = z + w - x by abel]
    exact le_antisymm (hq.2 _ hmem.1) (hmem.2 _ hq.1)
  filter_upwards [hgen] with w hw
  set p := z + w
  have hQb := hQ.isCompact.isBounded
  obtain ⟨T₁, hT₁, h₁⟩ := exists_finset hη hQb (‖p‖ + 1)
  obtain ⟨T₂, hT₂, h₂⟩ := exists_finset hη (hQb.subset (face_subset Q n)) (‖p‖ + 1)
  obtain ⟨T₃, hT₃, h₃⟩ := exists_finset hη (hQb.subset (face_subset Q (-n))) (‖p‖ + 1)
  set T := T₁ ∪ T₂ ∪ T₃
  have hT : ∀ x ∈ T, η x ≠ 0 := by
    intro x hx
    simp only [T, Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    exacts [hT₁ x hx, hT₂ x hx, hT₃ x hx]
  have hp : ‖p‖ ≤ ‖p‖ + 1 := by linarith
  have h4 : ∀ᶠ u in 𝓝 (0 : E), ∀ x ∈ T, u ∈ V →
      (0 < inner ℝ n u → ind Q (p + u - x) = ind Q (p - x) - ind (face Q n) (p - x)) ∧
      (inner ℝ n u < 0 → ind Q (p + u - x) = ind Q (p - x) - ind (face Q (-n)) (p - x)) := by
    refine (Finset.eventually_all _).2 fun x hx => ?_
    have hN0 : ∀ n ∈ N, n ≠ 0 := fun n hn => (hN n hn).2
    have hcl := hQ.isCompact.isClosed
    filter_upwards [ind_near hcl hN0 hcrit (n := n) (hw x (hT x hx)),
      ind_near hcl hN0 hcrit (n := -n) (r := p - x) fun n' hn' h' =>
        hw x (hT x hx) n' hn' (by rwa [← Set.neg_singleton, Submodule.span_neg] at h')]
      with u hu hu' huV
    rw [show p + u - x = p - x + u by abel]
    exact ⟨hu huV, fun h => hu' huV (by rw [inner_neg_left]; linarith)⟩
  filter_upwards [h4, ball_mem_nhds (0 : E) one_pos] with u hu hu1 huV
  have hpu : ‖p + u‖ ≤ ‖p‖ + 1 := by
    rw [mem_ball_zero_iff] at hu1
    exact (norm_add_le _ _).trans (by gcongr)
  rw [h₁ T (by grind) _ hpu, h₁ T (by grind) _ hp, h₂ T (by grind) _ hp, h₃ T (by grind) _ hp,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  constructor <;> intro hpos <;> refine Finset.sum_congr rfl fun x hx => ?_
  · rw [(hu x hx huV).1 hpos, mul_sub]
  · rw [(hu x hx huV).2 hpos, mul_sub]

/-- **Facet equations**, one direction: constant multiplicity gives equal multiplicities of
opposite faces. -/
theorem ConstAlong.faceEq (hQ : IsPolytope Q) (hV : InFlat Q V) (hη : LocallyFiniteWeight η)
    (h : ConstAlong V (mult Q η)) : FaceEq V Q η := by
  intro n hn hn0 z
  filter_upwards [local_values hQ hV hη hn hn0 z] with w hw
  set p := z + w
  obtain ⟨c, hc⟩ := h p
  have h1 : ∀ᶠ v : V in 𝓝 0, (0 < inner ℝ n (v : E) →
      mult Q η (p + v) = mult Q η p - mult (face Q n) η p) ∧ (inner ℝ n (v : E) < 0 →
      mult Q η (p + v) = mult Q η p - mult (face Q (-n)) η p) := by
    have h2 : Tendsto (fun v : V => (v : E)) (𝓝 0) (𝓝 0) :=
      continuous_subtype_val.tendsto' _ _ rfl
    filter_upwards [h2.eventually hw] with v hv using hv v.2
  obtain ⟨U, hU, hUo, h0U⟩ := _root_.eventually_nhds_iff.1 h1
  have h3 : ∀ s : ℝ, s ≠ 0 → ∃ v ∈ U, 0 < s * inner ℝ n (v : E) ∧ mult Q η (p + v) = c := by
    intro s hs
    have hopen : IsOpen (U ∩ {v : V | 0 < s * inner ℝ n (v : E)}) :=
      hUo.inter (isOpen_lt continuous_const (by fun_prop))
    have hne : (U ∩ {v : V | 0 < s * inner ℝ n (v : E)}).Nonempty := by
      have h4 : Tendsto (fun t : ℝ => t • (s • (⟨n, hn⟩ : V))) (𝓝[>] 0) (𝓝 0) :=
        ((by fun_prop : Continuous fun t : ℝ => t • (s • (⟨n, hn⟩ : V))).tendsto' 0 0
          (zero_smul _ _)).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht, ht0⟩ := ((h4.eventually (hUo.mem_nhds h0U)).and self_mem_nhdsWithin).exists
      have ht0 : 0 < t := ht0
      refine ⟨_, ht, ?_⟩
      change 0 < s * inner ℝ n (t • (s • n))
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have : 0 < ‖n‖ := norm_pos_iff.2 hn0
      have : 0 < s ^ 2 := by positivity
      calc 0 < t * s ^ 2 * ‖n‖ ^ 2 := by positivity
        _ = _ := by ring
    obtain ⟨v, hv, hv'⟩ := (Measure.dense_of_ae hc).inter_open_nonempty _ hopen hne
    exact ⟨v, hv.1, hv.2, hv'⟩
  obtain ⟨v, hv, hv1, hv2⟩ := h3 1 one_ne_zero
  obtain ⟨v', hv', hv1', hv2'⟩ := h3 (-1) (by norm_num)
  have h5 := (hU v hv).1 (by linarith)
  have h6 := (hU v' hv').2 (by linarith)
  linarith

/-- **Facet equations**, the other direction: equal multiplicities of opposite faces give constant
multiplicity. -/
theorem FaceEq.constAlong (hQ : IsPolytope Q) (hV : InFlat Q V) (hη : LocallyFiniteWeight η)
    (h : FaceEq V Q η) : ConstAlong V (mult Q η) := by
  classical
  intro z
  obtain ⟨N, hN, hcrit⟩ := hQ.normals hV
  have hcount : Countable {x | η x ≠ 0} := hη.countable.to_subtype
  have hmax : ∀ n : E, ∃ M : ℝ, ∀ q ∈ face Q n, inner ℝ n q = M := by
    intro n
    rcases (face Q n).eq_empty_or_nonempty with he | ⟨q, hq⟩
    · exact ⟨0, by simp [he]⟩
    · exact ⟨inner ℝ n q, fun q' hq' => le_antisymm (hq.2 _ hq'.1) (hq'.2 _ hq.1)⟩
  choose M hM using hmax
  refine const_of_crossing (J := {x | η x ≠ 0} × N) (fun j => (j.2 : E)) (fun j => hN _ j.2.2)
    (fun j => M j.2 + inner ℝ (j.2 : E) (j.1 : E) - inner ℝ (j.2 : E) z) (fun v hv => ?_)
    fun j z' => ?_
  · set p := z + v
    obtain ⟨T, hT, h₁⟩ := exists_finset hη hQ.isCompact.isBounded (‖p‖ + 1)
    have h2 : ∀ᶠ u in 𝓝 (0 : E), ∀ x ∈ T, u ∈ V → ind Q (p - x + u) = ind Q (p - x) := by
      refine (Finset.eventually_all _).2 fun x hx =>
        ind_near_good hQ.isCompact.isClosed hcrit fun n' hn' hmem => ?_
      refine hv (⟨x, hT x hx⟩, ⟨n', hn'⟩) ?_
      have := hM n' _ hmem
      simp only [p, inner_sub_right, inner_add_right] at this
      simp only
      linarith
    have h3 : Tendsto (fun u : V => ((u - v : V) : E)) (𝓝 v) (𝓝 0) :=
      (by fun_prop : Continuous fun u : V => ((u - v : V) : E)).tendsto' _ _ (by simp)
    have h5 : ∀ᶠ u in 𝓝 (0 : E), ‖u‖ < 1 := by
      filter_upwards [ball_mem_nhds (0 : E) one_pos] with u hu using mem_ball_zero_iff.1 hu
    filter_upwards [h3.eventually (h2.and h5)] with u hu
    have h4 : z + u = p + ((u - v : V) : E) := by simp [p]
    have hpu : ‖p + ((u - v : V) : E)‖ ≤ ‖p‖ + 1 := by
      have := hu.2.le
      exact (norm_add_le _ _).trans (by gcongr)
    rw [h4, h₁ T subset_rfl _ hpu, h₁ T subset_rfl p (by linarith)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [add_sub_right_comm, hu.1 x hx (u - v).2]
  · obtain ⟨hnV, hn0⟩ := hN _ j.2.2
    obtain ⟨n, hn⟩ : ∃ n, n = (j.2 : E) := ⟨_, rfl⟩
    rw [← hn] at hnV hn0 ⊢
    filter_upwards [local_values hQ hV hη hnV hn0 (z + z'), h _ hnV hn0 (z + z')] with w hw heq
    set v : V := z' + Submodule.inclusion inf_le_left w with hv
    have hp : z + z' + w = z + (v : E) := by simp [hv, add_assoc]
    rw [hp] at hw heq
    have h3 : Tendsto (fun u : V => ((u - v : V) : E)) (𝓝 v) (𝓝 0) :=
      (by fun_prop : Continuous fun u : V => ((u - v : V) : E)).tendsto' _ _ (by simp)
    obtain ⟨U, hU, hUo, hvU⟩ := _root_.eventually_nhds_iff.1 (h3.eventually hw)
    refine ⟨mult Q η (z + v) - mult (face Q n) η (z + v), U, hUo, hvU, ?_⟩
    filter_upwards [ae_inner_ne ⟨n, hnV, inner_self_ne_zero.2 hn0⟩ (inner ℝ n (v : E))] with u hu huU
    have h5 := hU u huU (u - v).2
    have h6 : z + (v : E) + ((u - v : V) : E) = z + u := by simp
    rw [h6] at h5
    rcases lt_trichotomy (inner ℝ n (((u - v : V) : E))) 0 with h7 | h7 | h7
    · rw [h5.2 h7, heq]
    · exact absurd (by simpa [inner_sub_right, sub_eq_zero] using h7) hu
    · exact h5.1 h7

end ErdosRogersStarNumber
