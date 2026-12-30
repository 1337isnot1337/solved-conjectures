import Conjectures.PeriodicDecompositionAbelianGroups.Characters
import Conjectures.PeriodicDecompositionAbelianGroups.Discrete
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.PartitionOfUnity

/-!
# Gluing decompositions, and Lemma 10

`UDec a` says that decompositions for the steps `a` exist with a uniform bound for the norms. Such
decompositions on an open subgroup can be glued. The bound follows from the open mapping theorem, and
for steps that generate a discrete subgroup from Lemma 9.
-/

open Filter Topology Set
open scoped BoundedContinuousFunction

namespace PeriodicDecompositionAbelianGroups

universe u

variable {A : Type u} [AddCommGroup A] [TopologicalSpace A]

/-- Decompositions for the steps `a` with uniformly bounded summands. -/
def UDec {n : ℕ} (a : Fin n → A) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : A →ᵇ ℝ, diffs (List.ofFn a) (f : A → ℝ) = 0 →
    ∃ g : Fin n → A → ℝ, (∀ j, Continuous (g j) ∧ Per (a j) (g j) ∧ ∀ x, |g j x| ≤ C * ‖f‖) ∧
      (f : A → ℝ) = ∑ j, g j

/-- Uniformly bounded decompositions on the cosets of an open subgroup give a decomposition on the
whole group. -/
theorem UDec.glue [IsTopologicalAddGroup A] {U : AddSubgroup A} (hU : IsOpen (U : Set A)) {n : ℕ}
    {a : Fin n → U} (h : UDec a) {f : A → ℝ} (hf : BC f)
    (hd : diffs (List.ofFn fun j => (a j : A)) f = 0) : Dec (List.ofFn fun j => (a j : A)) f := by
  obtain ⟨C, hC, h⟩ := h
  let r : A ⧸ U → A := Quotient.out
  have hr : ∀ x : A, -r (x : A ⧸ U) + x ∈ U := fun x =>
    QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (x : A ⧸ U))
  let F : A ⧸ U → U →ᵇ ℝ := fun q => ((hf.shift (r q)).comp continuous_subtype_val).toBCF
  have hF : ∀ q (u : U), F q u = f (u + r q) := fun _ _ => rfl
  have hFn : ∀ q, ‖F q‖ ≤ ‖hf.toBCF‖ := fun q =>
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun u => hf.toBCF.norm_coe_le_norm _
  have hFd : ∀ q, diffs (List.ofFn a) (F q : U → ℝ) = 0 := by
    intro q
    have h1 := diffs_comp U.subtype (List.ofFn a) (fun x => f (x + r q))
    rw [List.map_ofFn, diffs_shift] at h1
    refine Eq.trans h1 ?_
    funext u
    exact congrFun hd _
  choose g hg hs using fun q => h (F q) (hFd q)
  refine (dec_ofFn_iff _ _).2 ⟨fun j x => g x j ⟨_, hr x⟩, fun j => ⟨⟨?_, ?_⟩, fun x => ?_⟩, ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    let V : Set A := {y | -r (x : A ⧸ U) + y ∈ U}
    have hV : IsOpen V := hU.preimage (by fun_prop)
    refine (hV.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hr x⟩)).1 ?_
    have h1 : ∀ y : V, ((y : A) : A ⧸ U) = x := fun y =>
      (QuotientAddGroup.eq.2 y.2).symm.trans (QuotientAddGroup.out_eq' _)
    have h2 : (fun x : A => g x j ⟨_, hr x⟩) ∘ Subtype.val =
        fun y : V => g x j ⟨-r (x : A ⧸ U) + y, y.2⟩ := by
      funext y; simp only [Function.comp_apply, h1 y]
    rw [h2]
    exact ((hg x j).1.comp (Continuous.subtype_mk (by fun_prop) _)).continuousAt
  · refine ⟨C * ‖hf.toBCF‖, fun x => ((hg x j).2.2 _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hFn _) hC
  · have h1 : ((x + a j : A) : A ⧸ U) = x := QuotientAddGroup.eq.2 (by simp)
    have h2 := (hg x j).2.1 ⟨_, hr x⟩
    simp only [h1]
    rw [← h2]; congr 1; exact Subtype.ext (add_assoc _ _ _).symm
  · funext x
    have h1 := congrFun (hs x) ⟨_, hr x⟩
    rw [hF, Finset.sum_apply] at h1
    rw [Finset.sum_apply, ← h1]
    congr 1
    show x = -r (x : A ⧸ U) + x + r (x : A ⧸ U)
    abel

/-- The closed subspace of bounded continuous functions with period `a`. -/
def perSub (a : A) : Submodule ℝ (A →ᵇ ℝ) where
  carrier := {f | Per a f}
  zero_mem' := Per.zero a
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c f hf x => by
    show c * f (x + a) = c * f x
    rw [hf]

/-- The closed subspace of the solutions of `Δ_{a₁} ⋯ Δ_{aₙ} f = 0`. -/
def solSub {n : ℕ} (a : Fin n → A) : Submodule ℝ (A →ᵇ ℝ) where
  carrier := {f | diffs (List.ofFn a) (f : A → ℝ) = 0}
  zero_mem' := diffs_zero _
  add_mem' := fun {f g} hf hg => by
    have : diffs (List.ofFn a) ((f : A → ℝ) + g) = 0 := by rw [diffs_add, hf, hg, add_zero]
    exact this
  smul_mem' := fun c f hf => by
    have : diffs (List.ofFn a) (c • (f : A → ℝ)) = 0 := by rw [diffs_smul, hf, smul_zero]
    exact this

lemma continuous_diffs_apply (l : List A) (x : A) :
    Continuous fun f : A →ᵇ ℝ => diffs l (f : A → ℝ) x := by
  induction l generalizing x with
  | nil => exact continuous_eval_const (F := A →ᵇ ℝ) x
  | cons b l ih => exact (ih (x + b)).sub (ih x)

/-- If all functions have decompositions for the steps `a`, then there are decompositions with a
uniform bound, by the open mapping theorem. -/
theorem uDec_of_dec {n : ℕ} {a : Fin n → A}
    (h : ∀ f : A → ℝ, BC f → diffs (List.ofFn a) f = 0 → Dec (List.ofFn a) f) : UDec a := by
  have hP : ∀ j, IsClosed (perSub (a j) : Set (A →ᵇ ℝ)) := fun j => by
    have h1 : (perSub (a j) : Set (A →ᵇ ℝ)) = ⋂ x, {f : A →ᵇ ℝ | f (x + a j) = f x} := by
      ext f; rw [mem_iInter]; exact Iff.rfl
    rw [h1]
    exact isClosed_iInter fun x => isClosed_eq (continuous_eval_const (F := A →ᵇ ℝ) _)
      (continuous_eval_const (F := A →ᵇ ℝ) _)
  have hS : IsClosed (solSub a : Set (A →ᵇ ℝ)) := by
    have h1 : (solSub a : Set (A →ᵇ ℝ)) = ⋂ x, {f : A →ᵇ ℝ | diffs (List.ofFn a) (f : A → ℝ) x = 0} := by
      ext f; rw [mem_iInter]; exact funext_iff
    rw [h1]
    exact isClosed_iInter fun x => isClosed_eq (continuous_diffs_apply _ x) continuous_const
  have : ∀ j, CompleteSpace (perSub (a j)) := fun j => (hP j).completeSpace_coe
  have : CompleteSpace (solSub a) := hS.completeSpace_coe
  let T₀ : (∀ j, perSub (a j)) →L[ℝ] (A →ᵇ ℝ) :=
    ∑ j, (perSub (a j)).subtypeL.comp (ContinuousLinearMap.proj j)
  have hT₀ : ∀ g, T₀ g = ∑ j, (g j : A →ᵇ ℝ) := fun g => by
    simp only [T₀, _root_.sum_apply]; rfl
  have hcoe : ∀ g : Fin n → A →ᵇ ℝ, ((∑ j, g j : A →ᵇ ℝ) : A → ℝ) = ∑ j, (g j : A → ℝ) :=
    fun g => by funext x; simp
  let T : (∀ j, perSub (a j)) →L[ℝ] solSub a := T₀.codRestrict _ fun g => by
    show diffs _ (T₀ g : A → ℝ) = 0
    rw [hT₀, hcoe, diffs_sum]
    exact Finset.sum_eq_zero fun j _ => diffs_eq_zero_of_per (by simp) (g j).2
  have hsurj : Function.Surjective T := by
    intro f
    obtain ⟨g, hg, hs⟩ := (dec_ofFn_iff _ _).1 (h _ (BC.of_bcf (f : A →ᵇ ℝ)) f.2)
    refine ⟨fun j => ⟨(hg j).1.toBCF, (hg j).2⟩, Subtype.ext ?_⟩
    show T₀ _ = _
    rw [hT₀]
    refine DFunLike.coe_injective ?_
    rw [hcoe, hs]; rfl
  obtain ⟨C, hC, hT⟩ := ContinuousLinearMap.exists_preimage_norm_le (𝕜 := ℝ) (𝕜' := ℝ)
    (E := ∀ j, perSub (a j)) (F := solSub a) T hsurj
  refine ⟨C, hC.le, fun f hf => ?_⟩
  obtain ⟨g, hg, hgn⟩ := hT ⟨f, hf⟩
  refine ⟨fun j => (g j : A →ᵇ ℝ), fun j => ⟨(g j : A →ᵇ ℝ).continuous, (g j).2, fun x => ?_⟩, ?_⟩
  · exact ((g j : A →ᵇ ℝ).norm_coe_le_norm x).trans ((norm_le_pi_norm g j).trans hgn)
  · rw [← hcoe, ← hT₀]
    exact congrArg (fun F : solSub a => ((F : A →ᵇ ℝ) : A → ℝ)) hg.symm

variable [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A]

/-- **Lemma 10** with a uniform bound, on a `σ`-compact group. -/
theorem uDec_of_discrete [SigmaCompactSpace A] (H : AddSubgroup A) [DiscreteTopology H] {n : ℕ}
    (a : Fin n → H) : UDec fun j => (a j : A) := by
  classical
  obtain ⟨Λ, C, hΛ⟩ := lemma9 n H a
  refine ⟨C, hΛ.nonneg, fun f hf => ?_⟩
  have : IsClosed (H : Set A) := AddSubgroup.isClosed_of_discreteTopology
  let π : A → A ⧸ H := QuotientAddGroup.mk
  have hπ : Continuous π := QuotientAddGroup.continuous_mk
  have hπH : ∀ x, ∀ h : H, π (x + h) = π x := fun x h => QuotientAddGroup.eq.2 (by simp)
  have : SigmaCompactSpace (A ⧸ H) := by
    rw [← isSigmaCompact_univ_iff, ← QuotientAddGroup.mk_surjective.range_eq]
    exact isSigmaCompact_range hπ
  have : ParacompactSpace (A ⧸ H) := inferInstance
  -- the restrictions to the cosets
  let F₀ : A → H →ᵇ ℝ := fun x => mkD (fun h => f (x + h)) ‖f‖ fun h => f.norm_coe_le_norm _
  have hF₀n : ∀ x, ‖F₀ x‖ ≤ ‖f‖ := fun x =>
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun h => f.norm_coe_le_norm _
  let F : A → kerDiffs a := fun x => ⟨F₀ x, by
    have h1 := diffs_comp H.subtype (List.ofFn a) (fun y => f (y + x))
    rw [List.map_ofFn, diffs_shift] at h1
    have h2 : (F₀ x : H → ℝ) = (fun y => f (y + x)) ∘ H.subtype :=
      funext fun h => congrArg f (add_comm _ _)
    rw [mem_kerDiffs, h2, h1]
    funext h
    exact congrFun hf _⟩
  have hFc : ∀ j h, Continuous fun x => Λ j (F x) h := by
    intro j h
    refine continuous_iff_continuousAt.2 fun x => tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝓤 h𝓤 => ?_
    have h1 := hΛ.cont j h A 𝓤 (fun y => F y - F x) (‖f‖ + ‖f‖)
      (fun y => (norm_sub_le _ _).trans (add_le_add (hF₀n y) (hF₀n x))) fun k => by
        have h2 : Continuous fun y : A => f (y + k) - f (x + k) := by fun_prop
        have h3 := h2.tendsto x
        rw [sub_self] at h3
        exact h3.mono_left h𝓤
    have h4 : ∀ y, (evalL h ∘ₗ Λ j) (F y - F x) = Λ j (F y) h - Λ j (F x) h := fun y => by
      exact congrArg (fun g : H →ᵇ ℝ => g h) (LinearMap.map_sub (Λ j) (F y) (F x))
    simp only [h4] at h1
    exact tendsto_sub_nhds_zero_iff.1 h1
  -- the neighbourhood `V`
  obtain ⟨V, hVo, hV0, hVH⟩ : ∃ V : Set A, IsOpen V ∧ (0 : A) ∈ V ∧
      ∀ x ∈ V, ∀ y ∈ V, x - y ∈ H → x = y := by
    obtain ⟨O, hO, hOH⟩ := isOpen_induced_iff.1 (isOpen_discrete ({0} : Set H))
    have h0 : (0 : A) ∈ O := by
      have : (0 : H) ∈ Subtype.val ⁻¹' O := by rw [hOH]; rfl
      exact this
    have h1 : Tendsto (fun p : A × A => p.1 - p.2) (𝓝 (0, 0)) (𝓝 0) := by
      have : Continuous fun p : A × A => p.1 - p.2 := by fun_prop
      simpa using this.tendsto (0, 0)
    obtain ⟨V₁, V₂, hV₁, h01, hV₂, h02, hs⟩ := mem_nhds_prod_iff'.1 (h1 (hO.mem_nhds h0))
    refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨h01, h02⟩, fun x hx y hy hxy => ?_⟩
    have h2 : (⟨x - y, hxy⟩ : H) ∈ Subtype.val ⁻¹' O := hs (mk_mem_prod hx.1 hy.2)
    rw [hOH] at h2
    exact sub_eq_zero.1 (congrArg Subtype.val h2)
  let W : A → Set A := fun p => {x | x - p ∈ V}
  have hWo : ∀ p, IsOpen (W p) := fun p => hVo.preimage (by fun_prop)
  let G : A → Fin n → A → ℝ := fun p j x =>
    if hx : ∃ h : H, x - (h : A) ∈ W p then Λ j (F (x - hx.choose)) hx.choose else 0
  have huniq : ∀ p x (h k : H), x - (h : A) ∈ W p → x - (k : A) ∈ W p → h = k := by
    intro p x h k hh hk
    have h1 := hVH _ hh _ hk (by
      have : x - h - p - (x - k - p) = ((k - h : H) : A) := by push_cast; abel
      rw [this]; exact (k - h).2)
    refine Subtype.ext ?_
    have h2 : (h : A) = x - p - (x - h - p) := by abel
    rw [h2, h1]; abel
  have hG : ∀ p j x (h : H), x - (h : A) ∈ W p → G p j x = Λ j (F (x - (h : A))) h := by
    intro p j x h hh
    have hx : ∃ h : H, x - (h : A) ∈ W p := ⟨h, hh⟩
    have h1 : hx.choose = h := huniq p x _ _ hx.choose_spec hh
    simp only [G, dite_eq_left hx, h1]
  have hGb : ∀ p j x, |G p j x| ≤ C * ‖f‖ := by
    intro p j x
    by_cases hx : ∃ h : H, x - (h : A) ∈ W p
    · obtain ⟨h, hh⟩ := hx
      rw [hG p j x h hh]
      refine ((Λ j (F (x - (h : A)))).norm_coe_le_norm h).trans ((hΛ.bound j _).trans ?_)
      exact mul_le_mul_of_nonneg_left (hF₀n _) hΛ.nonneg
    · simp only [G, dite_eq_right hx, abs_zero]
      exact mul_nonneg hΛ.nonneg (norm_nonneg _)
  have hGp : ∀ p j, Per (a j : A) (G p j) := by
    intro p j x
    by_cases hx : ∃ h : H, x - (h : A) ∈ W p
    · obtain ⟨h, hh⟩ := hx
      have h1 : x + a j - ((h + a j : H) : A) = x - h := by push_cast; abel
      rw [hG p j x h hh, hG p j _ (h + a j) (by rwa [h1]), h1, hΛ.per j _ h]
    · have hx' : ¬ ∃ h : H, x + a j - (h : A) ∈ W p := by
        rintro ⟨h, hh⟩
        refine hx ⟨h - a j, ?_⟩
        rwa [show x - ((h - a j : H) : A) = x + a j - h by push_cast; abel]
      simp only [G, dite_eq_right hx, dite_eq_right hx']
  have hGc : ∀ p j x, (∃ h : H, x - (h : A) ∈ W p) → ContinuousAt (G p j) x := by
    rintro p j x ⟨h, hh⟩
    have h1 : ContinuousAt (fun y => Λ j (F (y - (h : A))) h) x :=
      ((hFc j h).comp (continuous_id.sub continuous_const)).continuousAt
    refine h1.congr ?_
    have h2 : IsOpen {y : A | y - (h : A) ∈ W p} := (hWo p).preimage (by fun_prop)
    filter_upwards [h2.mem_nhds hh] with y hy
    exact (hG p j y h hy).symm
  have hGs : ∀ p x, (∃ h : H, x - (h : A) ∈ W p) → f x = ∑ j, G p j x := by
    rintro p x ⟨h, hh⟩
    rw [Finset.sum_congr rfl fun j _ => hG p j x h hh]
    have h1 := congrArg (fun g : H →ᵇ ℝ => g h) (hΛ.sum (F (x - (h : A))))
    have h2 : (F (x - h) : H →ᵇ ℝ) h = f x := congrArg f (sub_add_cancel x (h : A))
    simp only [h2] at h1
    rw [h1]; simp
  -- the partition of unity
  have himg : ∀ p, IsOpen (π '' W p) := fun p => QuotientAddGroup.isOpenMap_coe _ (hWo p)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun p => π '' W p) himg
    (fun q _ => by
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact mem_iUnion.2 ⟨p, p, by simpa [W] using hV0, rfl⟩)
  have hmem : ∀ p x, π x ∈ tsupport (ρ p) → ∃ h : H, x - (h : A) ∈ W p := by
    intro p x hx
    obtain ⟨y, hy, hyx⟩ := hρ p hx
    refine ⟨⟨-y + x, QuotientAddGroup.eq.1 hyx⟩, ?_⟩
    rwa [show x - (-y + x) = y by abel]
  have hsum : ∀ x, ∑ᶠ p, ρ p (π x) = 1 := fun x => ρ.sum_eq_one (mem_univ _)
  have hfin : ∀ x, (Function.support fun p => ρ p (π x)).Finite := fun x =>
    ρ.locallyFinite.point_finite (π x)
  have hfin' : ∀ x (u : A → ℝ), (Function.support fun p => ρ p (π x) * u p).Finite := fun x u =>
    (hfin x).subset fun p hp => left_ne_zero_of_mul hp
  refine ⟨fun j x => ∑ᶠ p, ρ p (π x) * G p j x, fun j => ⟨?_, fun x => ?_, fun x => ?_⟩, ?_⟩
  · refine continuous_finsum (fun p => ?_) ?_
    · refine continuous_iff_continuousAt.2 fun x => ?_
      have hc : Continuous fun y => ρ p (π y) := (ρ p).continuous.comp hπ
      by_cases hx : π x ∈ tsupport (ρ p)
      · exact hc.continuousAt.mul (hGc p j x (hmem p x hx))
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have h1 := ((isClosed_tsupport (ρ p)).isOpen_compl.preimage hπ).mem_nhds hx
        filter_upwards [h1] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    · refine (ρ.locallyFinite.preimage_continuous hπ).subset fun p x hx => ?_
      exact left_ne_zero_of_mul hx
  · simp only [hπH, hGp _ j x]
  · have h1 : |∑ᶠ p, ρ p (π x) * G p j x| ≤ ∑ᶠ p, ρ p (π x) * (C * ‖f‖) := by
      rw [abs_le]
      constructor
      · rw [← finsum_neg_distrib]
        refine finsum_le_finsum ?_ (hfin' x _) fun p => ?_
        · exact (hfin' x fun _ => C * ‖f‖).subset fun p hp => by simpa using hp
        · have := mul_le_mul_of_nonneg_left (abs_le.1 (hGb p j x)).1 (ρ.nonneg p (π x))
          simpa using this
      · exact finsum_le_finsum (hfin' x _) (hfin' x _) fun p =>
          mul_le_mul_of_nonneg_left (abs_le.1 (hGb p j x)).2 (ρ.nonneg p (π x))
    refine h1.trans_eq ?_
    rw [← finsum_mul, hsum, one_mul]
  · funext x
    rw [Finset.sum_apply, ← finsum_sum_comm _ _ fun j _ => hfin' x _]
    calc f x = ∑ᶠ p, ρ p (π x) * f x := by rw [← finsum_mul, hsum, one_mul]
      _ = _ := finsum_congr fun p => by
        by_cases hx : π x ∈ tsupport (ρ p)
        · rw [hGs p x (hmem p x hx), Finset.mul_sum]
        · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Every compact set lies in an open `σ`-compact subgroup. -/
lemma exists_open_sigmaCompact {K : Set A} (hK : IsCompact K) :
    ∃ U : AddSubgroup A, IsOpen (U : Set A) ∧ K ⊆ U ∧ SigmaCompactSpace U := by
  obtain ⟨U, hU, hKU, K', hK', hgen⟩ := exists_open_cg hK
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨S, χ, -, hR⟩ := exists_proper_real hK' hgen
  refine ⟨U, hU, hKU, ⟨⟨fun n => {x | ‖χ x‖ ≤ n}, fun n => hR n, ?_⟩⟩⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge ‖χ x‖
  exact mem_iUnion.2 ⟨n, hn⟩

/-- **Lemma 10.** If the steps generate a discrete subgroup, then there is a decomposition. -/
theorem dec_of_discrete {l : List A} (h : DiscreteTopology (AddSubgroup.closure {a | a ∈ l}))
    {f : A → ℝ} (hf : BC f) (hd : diffs l f = 0) : Dec l f := by
  obtain ⟨U, hU, hlU, _⟩ := exists_open_sigmaCompact (l.finite_toSet).isCompact
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let H : AddSubgroup U := (AddSubgroup.closure {a | a ∈ l}).comap U.subtype
  have : DiscreteTopology H := by
    let i : H → AddSubgroup.closure {a | a ∈ l} := fun x => ⟨x, x.2⟩
    have hi : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact DiscreteTopology.of_continuous_injective hi fun x y hxy =>
      Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
  let a : Fin l.length → H := fun j =>
    ⟨⟨l.get j, hlU (l.get_mem j)⟩, AddSubgroup.subset_closure (l.get_mem j)⟩
  have h1 := (uDec_of_discrete H a).glue hU hf
  have h2 : (List.ofFn fun j => (((a j : H) : U) : A)) = l := List.ofFn_get l
  rw [h2] at h1
  exact h1 hd

end PeriodicDecompositionAbelianGroups
