import Conjectures.FreeGroupsSuitableSets.Pieces
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Compactification.StoneCech

/-!
# Problem 2.1: compact spaces without convergent sequences

The Alexandroff duplicate `Duplicate X` of a separable compact Hausdorff space `X` has suitable sets
in both free groups (`duplicate_suitable`). For `X = βℕ` the duplicate is not separable and all its
convergent sequences are eventually constant. This answers Problem 2.1 of the survey negatively
(`problem_2_1_false`). In Lean `βℕ` is the space `Ultrafilter ℕ`.
-/

universe u

open Set Filter Topology

namespace FreeGroupsSuitableSets

/-- `F(X)` and `A(X)` have suitable sets if `X` is a separable compact Hausdorff space. -/
theorem separable_suitable (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Nonempty X] [TopologicalSpace.SeparableSpace X] :
    (∃ S : Set (FreeTopGroup X), IsSuitable S) ∧ ∃ S : Set (FreeTopAbGroup X), IsSuitable S := by
  refine exists_isSuitable_of_pieces (fun n => {.of (TopologicalSpace.denseSeq X n)})
    (fun n => .of_finite (finite_singleton _)) fun g => ?_
  set H := (Subgroup.closure (⋃ n, {FreeTopGroup.of (TopologicalSpace.denseSeq X n)} :
    Set (FreeTopGroup X))).topologicalClosure with hH
  have hHc : IsClosed (H : Set (FreeTopGroup X)) := Subgroup.isClosed_topologicalClosure _
  have h1 (x : X) : .of x ∈ H :=
    (hHc.preimage FreeTopGroup.continuous_of).closure_subset_iff.2 (by
      rintro _ ⟨n, rfl⟩
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (mem_iUnion.2 ⟨n, rfl⟩)))
      (TopologicalSpace.denseRange_denseSeq X x)
  have h2 : (⊤ : Subgroup (FreeTopGroup X)) ≤ H := by
    rw [← FreeTopGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact h1 x
  exact h2 (Subgroup.mem_top g)

/-! ## The Alexandroff duplicate -/

/-- The Alexandroff duplicate `X × {0, 1}`. The points `(x, 1)` are `(x, true)`. -/
def Duplicate (X : Type u) : Type u := X × Bool

namespace Duplicate

variable {X : Type u}

/-- The point `(x, 0)`. -/
def pt (x : X) : Duplicate X := (x, false)

/-- The point `(x, 1)`. -/
def iso (x : X) : Duplicate X := (x, true)

/-- The projection to `X`. -/
def proj (y : Duplicate X) : X := y.1

theorem eq_pt_or_iso (y : Duplicate X) : y = pt (proj y) ∨ y = iso (proj y) := by
  rcases y with ⟨x, _ | _⟩
  · exact .inl rfl
  · exact .inr rfl

theorem pt_ne_iso (x x' : X) : pt x ≠ iso x' := fun h => Bool.false_ne_true (congrArg Prod.snd h)

variable [TopologicalSpace X]

open Classical in
/-- The coarsest topology for which the projection to `X` is continuous and the points `(x, 1)` are
isolated and closed. The basic neighborhoods of `(x, 0)` are the sets `(U × {0, 1}) ∖ {(x, 1)}` for
neighborhoods `U` of `x`. -/
noncomputable instance : TopologicalSpace (Duplicate X) :=
  .induced proj inferInstance ⊓ ⨅ x : X, .induced (fun y => decide (y = iso x)) ⊥

theorem le_nhds_iff {f : Filter (Duplicate X)} {y : Duplicate X} :
    f ≤ 𝓝 y ↔ Tendsto proj f (𝓝 (proj y)) ∧ ∀ x, ∀ᶠ z in f, (z = iso x ↔ y = iso x) := by
  classical
  have h (x : X) : @nhds _ (.induced (fun y : Duplicate X => decide (y = iso x)) ⊥) y =
      𝓟 {z | z = iso x ↔ y = iso x} := by
    rw [nhds_induced, @nhds_discrete _ ⊥ ⟨rfl⟩, comap_pure]
    congr 1
    ext z
    simp
  let τ (x : X) : TopologicalSpace (Duplicate X) := .induced (fun y => decide (y = iso x)) ⊥
  have h0 : 𝓝 y = @nhds _ (.induced proj inferInstance) y ⊓ ⨅ x, @nhds _ (τ x) y :=
    (nhds_inf (t₁ := .induced proj inferInstance) (t₂ := ⨅ x, τ x)).trans
      (congrArg _ nhds_iInf)
  rw [h0, nhds_induced, le_inf_iff, le_iInf_iff, tendsto_iff_comap]
  simp only [h, le_principal_iff]
  rfl

theorem continuous_proj : Continuous (proj (X := X)) :=
  continuous_iff_continuousAt.2 fun _ => (le_nhds_iff.1 le_rfl).1

theorem isOpen_iso (x : X) : IsOpen {iso x} := isOpen_iff_mem_nhds.2 fun y hy => by
  filter_upwards [(le_nhds_iff.1 (le_refl (𝓝 y))).2 x] with z hz using hz.2 hy

theorem continuous_pt : Continuous (pt (X := X)) := continuous_iff_continuousAt.2 fun _ =>
  le_nhds_iff.2 ⟨tendsto_id, fun _ => eventually_map.2 <| .of_forall fun z =>
    iff_of_false (pt_ne_iso z _) (pt_ne_iso _ _)⟩

instance [T2Space X] : T2Space (Duplicate X) := by
  refine ⟨fun y z h => ?_⟩
  by_cases h1 : proj y = proj z
  · have h2 (x : X) : IsClosed {iso x} := by
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
      filter_upwards [(le_nhds_iff.1 (le_refl (𝓝 y))).2 x] with z hz using fun h => hy (hz.1 h)
    rcases eq_pt_or_iso y with hy | hy
    · rcases eq_pt_or_iso z with hz | hz
      · exact (h (by rw [hy, hz, h1])).elim
      · refine ⟨{iso (proj z)}ᶜ, {iso (proj z)}, (h2 _).isOpen_compl, isOpen_iso _, ?_, hz,
          disjoint_compl_left⟩
        rw [← hz]; exact h
    · refine ⟨{iso (proj y)}, {iso (proj y)}ᶜ, isOpen_iso _, (h2 _).isOpen_compl, hy, ?_,
        disjoint_compl_right⟩
      rw [← hy]; exact Ne.symm h
  · obtain ⟨U, V, hU, hV, hy, hz, hUV⟩ := t2_separation h1
    exact ⟨_, _, hU.preimage continuous_proj, hV.preimage continuous_proj, hy, hz,
      hUV.preimage proj⟩

instance [CompactSpace X] : CompactSpace (Duplicate X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun f _ => ?_⟩
  by_cases h : ∃ x, {iso x} ∈ f
  · obtain ⟨x, hx⟩ := h
    exact ⟨iso x, mem_univ _, (le_pure_iff.2 hx).trans (pure_le_nhds _)⟩
  · push Not at h
    obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_univ (X := X))
      (f.map proj) (by simp)
    refine ⟨pt x, mem_univ _, le_nhds_iff.2 ⟨hx, fun x' => ?_⟩⟩
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 (h x')] with z hz
    exact iff_of_false hz (pt_ne_iso _ _)

/-- The duplicate of an uncountable space is not separable. -/
theorem not_separableSpace (hX : ¬ (univ : Set X).Countable) :
    ¬ TopologicalSpace.SeparableSpace (Duplicate X) := by
  rintro ⟨D, hD, hd⟩
  refine hX ((hD.preimage (f := iso) fun x x' h => congrArg Prod.fst h).mono fun x _ => ?_)
  obtain ⟨y, hy, hyD⟩ := hd.inter_open_nonempty _ (isOpen_iso x) ⟨_, rfl⟩
  obtain rfl : y = iso x := hy
  exact hyD

/-- If all convergent sequences in `X` are eventually constant, the same holds for the
duplicate. -/
theorem eventually_eq_of_tendsto
    (hX : ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, u n = x)
    (u : ℕ → Duplicate X) (y : Duplicate X) (h : Tendsto u atTop (𝓝 y)) :
    ∀ᶠ n in atTop, u n = y := by
  obtain ⟨h1, h2⟩ := le_nhds_iff.1 h
  have h3 : ∀ᶠ n in atTop, (u n = iso (proj y) ↔ y = iso (proj y)) := h2 (proj y)
  filter_upwards [hX (fun n => proj (u n)) _ h1, h3] with n h4 h5
  by_cases h6 : y = iso (proj y)
  · rw [h5.2 h6, ← h6]
  · have h7 := (eq_pt_or_iso (u n)).resolve_right (h4 ▸ fun h => h6 (h5.1 h))
    rw [h7, h4]
    exact ((eq_pt_or_iso y).resolve_right h6).symm

end Duplicate

open Duplicate

/-- The set of all `(x, 1) (x, 0)⁻¹` converges to the neutral element. -/
theorem converges_duplicate (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    Converges (range fun x : X =>
      FreeTopGroup.of (Duplicate.iso x) * (FreeTopGroup.of (Duplicate.pt x))⁻¹) := by
  intro V hV
  obtain ⟨W, hWV, hW, h1⟩ := mem_nhds_iff.1 hV
  let φ : Duplicate X → FreeTopGroup (Duplicate X) := fun y => .of y * (.of (pt (proj y)))⁻¹
  have hφ : Continuous φ := FreeTopGroup.continuous_of.mul
    (FreeTopGroup.continuous_of.comp (continuous_pt.comp continuous_proj)).inv
  have hC : IsCompact (φ ⁻¹' Wᶜ) := (hW.isClosed_compl.preimage hφ).isCompact
  have hfin : (φ ⁻¹' Wᶜ).Finite := by
    refine hC.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun y hy => ?_)
    have h2 : y = iso (proj y) := (eq_pt_or_iso y).resolve_left fun h => hy (by
      have : φ y = 1 := by
        change FreeTopGroup.of y * (FreeTopGroup.of (pt (proj y)))⁻¹ = 1
        rw [← h, mul_inv_cancel]
      rw [this]; exact h1)
    refine ⟨{y}, h2 ▸ isOpen_iso _, ?_⟩
    exact singleton_inter_of_mem hy
  refine (hfin.image φ).subset ?_
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  exact ⟨iso x, fun h => hx (hWV h), rfl⟩

/-- `F(Y)` and `A(Y)` have suitable sets if `Y` is the Alexandroff duplicate of a separable compact
Hausdorff space. -/
theorem duplicate_suitable (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Nonempty X] [TopologicalSpace.SeparableSpace X] :
    (∃ S : Set (FreeTopGroup (Duplicate X)), IsSuitable S) ∧
      ∃ S : Set (FreeTopAbGroup (Duplicate X)), IsSuitable S := by
  let S : ℕ → Set (FreeTopGroup (Duplicate X)) := fun n => match n with
    | 0 => range fun x : X => FreeTopGroup.of (iso x) * (FreeTopGroup.of (pt x))⁻¹
    | n + 1 => {.of (pt (TopologicalSpace.denseSeq X n))}
  refine exists_isSuitable_of_pieces S (fun n => ?_) fun g => ?_
  · rcases n with _ | n
    · exact converges_duplicate X
    · exact .of_finite (finite_singleton _)
  set H := (Subgroup.closure (⋃ n, S n)).topologicalClosure with hH
  have hHc : IsClosed (H : Set (FreeTopGroup (Duplicate X))) :=
    Subgroup.isClosed_topologicalClosure _
  have hS n : S n ⊆ H := (subset_iUnion S n).trans
    (Subgroup.subset_closure.trans (Subgroup.le_topologicalClosure _))
  have h1 (x : X) : .of (pt x) ∈ H :=
    (hHc.preimage (FreeTopGroup.continuous_of.comp continuous_pt)).closure_subset_iff.2 (by
      rintro _ ⟨n, rfl⟩
      exact hS (n + 1) rfl) (TopologicalSpace.denseRange_denseSeq X x)
  have h2 : (⊤ : Subgroup (FreeTopGroup (Duplicate X))) ≤ H := by
    rw [← FreeTopGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨y, rfl⟩
    rcases eq_pt_or_iso y with hy | hy <;> rw [hy]
    · exact h1 _
    · have h3 : .of (iso (proj y)) * (.of (pt (proj y)))⁻¹ ∈ H := hS 0 ⟨proj y, rfl⟩
      have h4 := H.mul_mem h3 (h1 (proj y))
      rwa [inv_mul_cancel_right] at h4
  exact h2 (Subgroup.mem_top g)

/-! ## The space `βℕ` -/

/-- Every convergent sequence in `βℕ` is eventually constant. -/
theorem ultrafilter_eventually_eq (u : ℕ → Ultrafilter ℕ) (v : Ultrafilter ℕ)
    (h : Tendsto u atTop (𝓝 v)) : ∀ᶠ n in atTop, u n = v := by
  by_contra hne
  have hmem (A : Set ℕ) (hA : A ∈ v) : ∀ᶠ n in atTop, A ∈ u n :=
    h.eventually_mem ((ultrafilter_isOpen_basic A).mem_nhds hA)
  have hstep (p : ℕ × {B : Set ℕ // B ∈ v}) : ∃ (q : ℕ × {B : Set ℕ // B ∈ v}) (A : Set ℕ),
      p.1 < q.1 ∧ A ∈ u q.1 ∧ A ⊆ p.2.1 ∧ q.2.1 ⊆ p.2.1 ∧ Disjoint A q.2.1 := by
    obtain ⟨n, hn, h1, h2⟩ := ((not_eventually.1 hne).and_eventually
      ((hmem _ p.2.2).and (eventually_gt_atTop p.1))).exists
    obtain ⟨C, hC, hCv⟩ : ∃ C ∈ u n, C ∉ v := by
      by_contra! hc
      exact hn (Ultrafilter.coe_le_coe.1 hc).symm
    refine ⟨(n, ⟨p.2.1 ∩ Cᶜ, inter_mem p.2.2 (Ultrafilter.compl_mem_iff_notMem.2 hCv)⟩), p.2.1 ∩ C,
      h2, inter_mem h1 hC, inter_subset_left, inter_subset_left, ?_⟩
    exact disjoint_left.2 fun x hx hx' => hx'.2 hx.2
  choose q A hq hA hAp hqp hdisj using hstep
  let s : ℕ → ℕ × {B : Set ℕ // B ∈ v} := fun k => q^[k] (0, ⟨univ, univ_mem⟩)
  have hs k : s (k + 1) = q (s k) := Function.iterate_succ_apply' q k _
  have hmono : StrictMono fun k => (s k).1 := strictMono_nat_of_lt_succ fun k => by
    rw [hs]; exact hq _
  have hanti : Antitone fun k => (s k).2.1 := antitone_nat_of_succ_le fun k => by
    rw [hs]; exact hqp _
  have hd {i j : ℕ} (hij : i < j) : Disjoint (A (s i)) (A (s j)) := by
    refine (hdisj (s i)).mono_right ((hAp (s j)).trans ?_)
    rw [← hs]
    exact hanti hij
  let E : Set ℕ := ⋃ k, A (s (2 * k))
  have hev k : E ∈ u (s (2 * k + 1)).1 := by
    rw [hs]
    exact mem_of_superset (hA _) (subset_iUnion (fun k => A (s (2 * k))) k)
  have hodd k : Eᶜ ∈ u (s (2 * k + 2)).1 := by
    rw [hs (2 * k + 1)]
    refine mem_of_superset (hA _) (subset_compl_iff_disjoint_right.2 ?_)
    refine disjoint_iUnion_right.2 fun j => ?_
    rcases lt_or_gt_of_ne (show 2 * k + 1 ≠ 2 * j by omega) with h1 | h1
    · exact hd h1
    · exact (hd h1).symm
  have ht (g : ℕ → ℕ) (hg : StrictMono g) : Tendsto (fun k => (s (g k)).1) atTop atTop :=
    (hmono.comp hg).tendsto_atTop
  by_cases hE : E ∈ v
  · obtain ⟨k, hk⟩ := ((ht (fun k => 2 * k + 2) fun a b h => by dsimp; omega).eventually
      (hmem E hE)).exists
    exact Ultrafilter.compl_notMem_iff.2 hk (hodd k)
  · obtain ⟨k, hk⟩ := ((ht (fun k => 2 * k + 1) fun a b h => by dsimp; omega).eventually
      (hmem Eᶜ (Ultrafilter.compl_mem_iff_notMem.2 hE))).exists
    exact Ultrafilter.compl_mem_iff_notMem.1 hk (hev k)

/-- `βℕ` is uncountable, since it has a continuous map onto `[0,1]`. -/
theorem not_countable_ultrafilter : ¬ (univ : Set (Ultrafilter ℕ)).Countable := by
  intro h
  let f : ℕ → Icc (0 : ℝ) 1 := TopologicalSpace.denseSeq _
  have hc : Continuous (Ultrafilter.extend f) := continuous_ultrafilter_extend f
  have hsurj : range (Ultrafilter.extend f) = univ := by
    refine (isCompact_range hc).isClosed.closure_eq.symm.trans
      ((TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ) 1)).mono ?_).closure_eq
    rintro _ ⟨n, rfl⟩
    exact ⟨pure n, congrFun (ultrafilter_extend_extends f) n⟩
  have h1 : (univ : Set (Icc (0 : ℝ) 1)).Countable := by
    rw [← hsurj, ← image_univ]; exact h.image _
  have h2 : (Icc (0 : ℝ) 1).Countable := by
    have := h1.image Subtype.val
    rwa [image_univ, Subtype.range_coe] at this
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real zero_lt_one] at h2
  exact Cardinal.aleph0_lt_continuum.not_ge h2

/-- **Problem 2.1 of the survey has a negative answer.** There is a compact Hausdorff space `Y`
which is not separable and in which every convergent sequence is eventually constant, such that
`F(Y)` and `A(Y)` have suitable sets. -/
theorem problem_2_1_false : ∃ (Y : Type) (_ : TopologicalSpace Y), CompactSpace Y ∧ T2Space Y ∧
    ¬ TopologicalSpace.SeparableSpace Y ∧
      (∀ (u : ℕ → Y) (y : Y), Tendsto u atTop (𝓝 y) → ∀ᶠ n in atTop, u n = y) ∧
        (∃ S : Set (FreeTopGroup Y), IsSuitable S) ∧
          ∃ S : Set (FreeTopAbGroup Y), IsSuitable S := by
  have : TopologicalSpace.SeparableSpace (Ultrafilter ℕ) :=
    ⟨⟨range pure, countable_range _, denseRange_pure⟩⟩
  exact ⟨Duplicate (Ultrafilter ℕ), inferInstance, inferInstance, inferInstance,
    not_separableSpace not_countable_ultrafilter,
    eventually_eq_of_tendsto ultrafilter_eventually_eq, duplicate_suitable _⟩

end FreeGroupsSuitableSets
