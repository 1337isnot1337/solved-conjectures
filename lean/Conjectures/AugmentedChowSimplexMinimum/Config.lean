import Conjectures.AugmentedChowSimplexMinimum.Euler
import Conjectures.AugmentedChowSimplexMinimum.Poset
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Fintype.Order

/-!
# Faces of finite vector configurations

The faces of a polyhedral cone, or of a polytope placed at height one, are described by the sets of
generators that they contain.  This file proves that they form an Eulerian poset.
-/

namespace AugmentedChowSimplexMinimum

open Finset Module

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- A set of indices is a face of the configuration if it is the zero set of a linear functional
that is nonpositive on the configuration. -/
def IsF (u : ι → U) (I : Finset ι) : Prop :=
  ∃ φ : U →ₗ[ℝ] ℝ, (∀ i, φ (u i) ≤ 0) ∧ ∀ i, i ∈ I ↔ φ (u i) = 0

/-- The poset of faces of a configuration. -/
abbrev CF (u : ι → U) := {I : Finset ι // IsF u I}

noncomputable instance (u : ι → U) : Fintype (CF u) := by classical exact inferInstance

noncomputable instance (u : ι → U) : LocallyFiniteOrder (CF u) := by
  classical exact Fintype.toLocallyFiniteOrder

/-- The dimension of the span of a set of generators. -/
noncomputable def rk (u : ι → U) (I : Finset ι) : ℕ := finrank ℝ (Submodule.span ℝ (u '' I))

/-- All generators lie in an open half-space. -/
def Pos (u : ι → U) : Prop := ∃ h : U →ₗ[ℝ] ℝ, ∀ i, 0 < h (u i)

lemma isF_univ (u : ι → U) : IsF u univ := ⟨0, by simp, by simp⟩

lemma Pos.isF_empty {u : ι → U} (h : Pos u) : IsF u ∅ := by
  obtain ⟨h, hh⟩ := h
  exact ⟨-h, fun i => by simpa using (hh i).le, fun i => by simpa using (hh i).ne'⟩

lemma IsF.inter [DecidableEq ι] {u : ι → U} {I J : Finset ι} (hI : IsF u I) (hJ : IsF u J) : IsF u (I ∩ J) := by
  obtain ⟨φ, h1, h2⟩ := hI
  obtain ⟨ψ, h3, h4⟩ := hJ
  refine ⟨φ + ψ, fun i => by simpa using add_nonpos (h1 i) (h3 i), fun i => ?_⟩
  rw [mem_inter, h2, h4, LinearMap.add_apply]
  have := h1 i; have := h3 i
  constructor
  · rintro ⟨h5, h6⟩; rw [h5, h6, add_zero]
  · intro h5; constructor <;> linarith

/-- Configurations whose functionals have the same signs have the same faces. -/
lemma isF_congr {U' : Type*} [AddCommGroup U'] [Module ℝ U'] {u : ι → U} {u' : ι → U'}
    (h1 : ∀ φ : U →ₗ[ℝ] ℝ, (∀ i, φ (u i) ≤ 0) → ∃ ψ : U' →ₗ[ℝ] ℝ, ∀ i, ψ (u' i) ≤ 0 ∧ (ψ (u' i) = 0 ↔ φ (u i) = 0))
    (h2 : ∀ φ : U' →ₗ[ℝ] ℝ, (∀ i, φ (u' i) ≤ 0) → ∃ ψ : U →ₗ[ℝ] ℝ, ∀ i, ψ (u i) ≤ 0 ∧ (ψ (u i) = 0 ↔ φ (u' i) = 0))
    (I : Finset ι) : IsF u I ↔ IsF u' I := by
  constructor
  · rintro ⟨φ, h3, h4⟩
    obtain ⟨ψ, h5⟩ := h1 φ h3
    exact ⟨ψ, fun i => (h5 i).1, fun i => (h4 i).trans (h5 i).2.symm⟩
  · rintro ⟨φ, h3, h4⟩
    obtain ⟨ψ, h5⟩ := h2 φ h3
    exact ⟨ψ, fun i => (h5 i).1, fun i => (h4 i).trans (h5 i).2.symm⟩

section fd

variable [FiniteDimensional ℝ U]

lemma rk_le_of_lt {u : ι → U} {I J : Finset ι} (hI : IsF u I) (h : I ⊂ J) : rk u I < rk u J := by
  obtain ⟨φ, -, h2⟩ := hI
  obtain ⟨j, hj, hjI⟩ := exists_of_ssubset h
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
    (Submodule.span_mono (Set.image_mono (coe_subset.2 h.1))) fun e => hjI ?_)
  rw [h2]
  have h3 : Submodule.span ℝ (u '' I) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; exact (h2 i).1 hi
  exact h3 (e ▸ Submodule.subset_span ⟨j, hj, rfl⟩)

/-- The normalised maximisers of a functional form a nonempty face. -/
lemma exists_max_face [Nonempty ι] {u : ι → U} {h : U →ₗ[ℝ] ℝ} (hh : ∀ i, 0 < h (u i)) (l : U →ₗ[ℝ] ℝ) :
    ∃ I : Finset ι, IsF u I ∧ I.Nonempty ∧
      ∀ i, i ∈ I ↔ ∀ j, h (u i) * l (u j) ≤ h (u j) * l (u i) := by
  classical
  obtain ⟨i₀, -, h0⟩ := exists_max_image univ (fun i => l (u i) / h (u i)) univ_nonempty
  have h1 : ∀ j, h (u i₀) * l (u j) ≤ h (u j) * l (u i₀) := fun j => by
    have := h0 j (mem_univ j)
    rw [div_le_div_iff₀ (hh j) (hh i₀)] at this; linarith
  refine ⟨univ.filter fun i => h (u i₀) * l (u i) = h (u i) * l (u i₀), ⟨h (u i₀) • l - l (u i₀) • h, fun i => ?_, fun i => ?_⟩,
    ⟨i₀, by simp⟩, fun i => ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; linarith [h1 i]
  · simp only [mem_filter, mem_univ, true_and, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    constructor <;> intro <;> linarith
  · simp only [mem_filter, mem_univ, true_and]
    have hi := hh i; have h3 := hh i₀
    constructor
    · intro h2 j
      have h4 := h1 j; have h5 := hh j
      have : h (u i₀) * (h (u i) * l (u j)) ≤ h (u i₀) * (h (u j) * l (u i)) := by
        calc _ = h (u i) * (h (u i₀) * l (u j)) := by ring
          _ ≤ h (u i) * (h (u j) * l (u i₀)) := mul_le_mul_of_nonneg_left h4 hi.le
          _ = h (u j) * (h (u i) * l (u i₀)) := by ring
          _ = _ := by rw [← h2]; ring
      exact le_of_mul_le_mul_left this h3
    · intro h2; exact le_antisymm (h1 i) (h2 i₀)

/-- The **Euler relation** for a pointed configuration. -/
theorem euler [Nonempty ι] {u : ι → U} (hu : Pos u) : ∑ I : CF u, (-1 : ℝ) ^ rk u I.1 = 0 := by
  classical
  obtain ⟨h, hh⟩ := hu
  let w : ι → ι → U := fun i j => h (u j) • u i - h (u i) • u j
  let a : ι → ι → Dual ℝ U →ₗ[ℝ] ℝ := fun i j => Dual.eval ℝ U (w i j)
  have ha : ∀ i j (l : Dual ℝ U), a i j l = h (u j) * l (u i) - h (u i) * l (u j) := fun i j l => by
    simp [a, w, Dual.eval_apply]
  let Sb : Finset ι → Submodule ℝ (Dual ℝ U) := fun I =>
    (Submodule.span ℝ (u '' I)).dualAnnihilator ⊔ Submodule.span ℝ {h}
  have hS : ∀ I : Finset ι, I.Nonempty → ∀ l : Dual ℝ U,
      l ∈ Sb I ↔ ∀ i ∈ I, ∀ j ∈ I, a i j l = 0 := by
    intro I ⟨i₀, hi₀⟩ l
    constructor
    · intro hl i hi j hj
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hl
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have hx' := (Submodule.mem_dualAnnihilator x).1 hx
      rw [ha]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hx' _ (Submodule.subset_span ⟨i, hi, rfl⟩), hx' _ (Submodule.subset_span ⟨j, hj, rfl⟩)]
      ring
    · intro hl
      refine Submodule.mem_sup.2 ⟨l - (l (u i₀) / h (u i₀)) • h, ?_, (l (u i₀) / h (u i₀)) • h,
        Submodule.mem_span_singleton.2 ⟨_, rfl⟩, by abel⟩
      rw [Submodule.mem_dualAnnihilator]
      intro y hy
      have h1 : Submodule.span ℝ (u '' I) ≤ LinearMap.ker (l - (l (u i₀) / h (u i₀)) • h) := by
        rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
        have h2 := hl i hi i₀ hi₀
        have h3 := (hh i₀).ne'
        rw [ha] at h2
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        field_simp; linarith
      exact h1 hy
  let s : Finset (CF u) := {I | I.1.Nonempty}
  let C : CF u → Set (Dual ℝ U) := fun I =>
    {l | l ∈ Sb I.1 ∧ ∀ k ∈ I.1 ×ˢ (I.1)ᶜ, 0 < a k.1 k.2 l}
  have hC : ∀ I ∈ s, ∀ l, l ∈ C I ↔ ∀ i, i ∈ I.1 ↔ ∀ j, h (u i) * l (u j) ≤ h (u j) * l (u i) := by
    intro I hI l
    have hne : I.1.Nonempty := (mem_filter.1 hI).2
    simp only [C, Set.mem_ofPred_eq, hS I.1 hne, mem_product, mem_compl, and_imp, Prod.forall, ha]
    constructor
    · rintro ⟨h1, h2⟩ i
      constructor
      · intro hi j
        by_cases hj : j ∈ I.1
        · linarith [h1 i hi j hj]
        · linarith [h2 i j hi hj]
      · intro h3
        by_contra hi
        obtain ⟨k, hk⟩ := hne
        linarith [h2 k i hk hi, h3 k]
    · intro h1
      refine ⟨fun i hi j hj => ?_, fun i j hi hj => ?_⟩
      · linarith [(h1 i).1 hi j, (h1 j).1 hj i]
      · have h2 := (h1 i).1 hi j
        refine lt_of_le_of_ne (by linarith) fun e => hj ((h1 j).2 fun k => ?_)
        have h3 := (h1 i).1 hi k
        have hi' := hh i; have hj' := hh j; have hk' := hh k
        have : h (u i) * (h (u j) * l (u k)) ≤ h (u i) * (h (u k) * l (u j)) := by
          calc _ = h (u j) * (h (u i) * l (u k)) := by ring
            _ ≤ h (u j) * (h (u k) * l (u i)) := mul_le_mul_of_nonneg_left h3 hj'.le
            _ = h (u k) * (h (u j) * l (u i)) := by ring
            _ = _ := by rw [show h (u j) * l (u i) = h (u i) * l (u j) by linarith]; ring
        exact le_of_mul_le_mul_left this hi'
  have hsgn : ∀ I ∈ s, sgn (C I) = -(-1) ^ finrank ℝ U * (-1) ^ rk u I.1 := by
    intro I hI
    have hne : I.1.Nonempty := (mem_filter.1 hI).2
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨φ, h1, h2⟩ := I.2
    have hφ : φ ∈ C I := by
      refine ⟨Submodule.mem_sup_left ((Submodule.mem_dualAnnihilator φ).2 fun y hy => ?_), fun k hk => ?_⟩
      · have h3 : Submodule.span ℝ (u '' I.1) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; exact (h2 i).1 hi
        exact h3 hy
      · obtain ⟨h3, h4⟩ := mem_product.1 hk
        rw [ha, (h2 k.1).1 h3, mul_zero, zero_sub, neg_pos]
        exact mul_neg_of_pos_of_neg (hh _) (lt_of_le_of_ne (h1 _) fun e => mem_compl.1 h4 ((h2 _).2 e))
    have hspan : Submodule.span ℝ (C I) = Sb I.1 := by
      refine le_antisymm (Submodule.span_le.2 fun l hl => hl.1) fun y hy => ?_
      obtain ⟨t, ht, h3⟩ := exists_small (I.1 ×ˢ (I.1)ᶜ) (fun k => a k.1 k.2) y hφ.2
      have h4 : φ + t • y ∈ C I := ⟨Submodule.add_mem _ hφ.1 (Submodule.smul_mem _ _ hy), h3⟩
      have h5 := Submodule.sub_mem (Submodule.span ℝ (C I)) (Submodule.subset_span h4) (Submodule.subset_span hφ)
      rw [add_sub_cancel_left] at h5
      have h6 := Submodule.smul_mem _ t⁻¹ h5
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h6
    have hdim : finrank ℝ (Sb I.1) + rk u I.1 = finrank ℝ U + 1 := by
      have h3 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (u '' I.1)).dualAnnihilator
        (Submodule.span ℝ {h})
      have h4 : (Submodule.span ℝ (u '' I.1)).dualAnnihilator ⊓ Submodule.span ℝ {h} = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hx, hy⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
        have := (Submodule.mem_dualAnnihilator _).1 hx _ (Submodule.subset_span ⟨i₀, hi₀, rfl⟩)
        rw [LinearMap.smul_apply, smul_eq_mul] at this
        rw [(mul_eq_zero.1 this).resolve_right (hh i₀).ne', zero_smul]; exact Submodule.zero_mem _
      have h5 : finrank ℝ (Submodule.span ℝ {h}) = 1 := finrank_span_singleton (by
        rintro rfl; exact lt_irrefl _ (hh i₀))
      have h6 := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span ℝ (u '' I.1))
      rw [h4, finrank_bot, h5] at h3
      have : finrank ℝ (Sb I.1) = finrank ℝ ((Submodule.span ℝ (u '' I.1)).dualAnnihilator) + 1 := by simpa using h3
      rw [rk]; omega
    rw [sgn, ite_eq_left ⟨φ, hφ⟩, hspan]
    have h7 : (-1 : ℝ) ^ finrank ℝ (Sb I.1) * (-1) ^ rk u I.1 = -(-1) ^ finrank ℝ U := by
      rw [← pow_add, hdim, pow_succ]; ring
    have h8 : ((-1 : ℝ) ^ rk u I.1) * (-1) ^ rk u I.1 = 1 := by rw [← mul_pow]; simp
    rw [← h7, mul_assoc, h8, mul_one]
  have hpart := chi_partition s ((univ : Finset (ι × ι)).toList.map fun k => a k.1 k.2) Set.univ C
    (fun l _ => by
      obtain ⟨I, h1, h2, h3⟩ := exists_max_face hh l
      have hI : (⟨I, h1⟩ : CF u) ∈ s := mem_filter.2 ⟨mem_univ _, h2⟩
      refine ⟨⟨I, h1⟩, ⟨hI, (hC _ hI l).2 h3⟩, fun J hJ => ?_⟩
      ext i; rw [(hC J hJ.1 l).1 hJ.2 i, h3 i])
    (fun _ _ => Set.subset_univ _)
    (fun l _ l' _ hll I hI hl => by
      have hs : ∀ i j, (a i j l < 0 ↔ a i j l' < 0) ∧ (a i j l = 0 ↔ a i j l' = 0) := fun i j =>
        hll _ (List.mem_map.2 ⟨(i, j), by simp, rfl⟩)
      have hne : I.1.Nonempty := (mem_filter.1 hI).2
      refine ⟨(hS _ hne l').2 fun i hi j hj => (hs i j).2.1 ((hS _ hne l).1 hl.1 i hi j hj), fun k hk => ?_⟩
      have h1 := hl.2 k hk
      have h2 := hs k.1 k.2
      rcases lt_trichotomy (a k.1 k.2 l') 0 with h3 | h3 | h3
      · exact absurd (h2.1.2 h3) h1.not_gt
      · exact absurd (h2.2.2 h3) h1.ne'
      · exact h3)
  have huniv : OpenCone (Set.univ : Set (Dual ℝ U)) := ⟨by simp, by simp, fun _ _ _ _ => ⟨1, one_pos, trivial⟩⟩
  rw [huniv.chi_eq, sgn, ite_eq_left Set.univ_nonempty, Submodule.span_univ, finrank_top,
    Subspace.dual_finrank_eq, sum_congr rfl fun I hI => by
      rw [(OpenCone.of_ineq (I.1 ×ˢ (I.1)ᶜ) (Sb I.1) fun k => a k.1 k.2).chi_eq], sum_congr rfl hsgn,
    ← mul_sum] at hpart
  have h1 : ∑ I ∈ s, (-1 : ℝ) ^ rk u I.1 = -1 := by
    have h2 : (-1 : ℝ) ^ finrank ℝ U ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ h2; linarith
  rw [← sum_filter_add_sum_filter_not univ (fun I : CF u => I.1.Nonempty), h1,
    show ({I : CF u | ¬ I.1.Nonempty} : Finset (CF u)) = {⟨∅, Pos.isF_empty ⟨h, hh⟩⟩} from by
      ext I; simp [Subtype.ext_iff, not_nonempty_iff_eq_empty], sum_singleton, rk, coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot]
  norm_num

/-! ### Intervals -/

/-- The configuration of the interval between two faces `I ⊆ J`: the generators in `J` outside `I`,
modulo the span of `I`. -/
noncomputable def quo [DecidableEq ι] (u : ι → U) (I J : Finset ι) :
    {i // i ∈ J \ I} → U ⧸ Submodule.span ℝ (u '' I) :=
  fun i => Submodule.Quotient.mk (u i.1)

section interval

variable [DecidableEq ι] {u : ι → U} {I J : Finset ι}

lemma quo_pos (hI : IsF u I) : Pos (quo u I J) := by
  obtain ⟨φ, h1, h2⟩ := hI
  refine ⟨(Submodule.span ℝ (u '' I)).liftQ (-φ) ?_, fun i => ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
    simp [(h2 i).1 hi]
  · change 0 < -φ (u i.1)
    have := (mem_sdiff.1 i.2).2
    exact neg_pos.2 (lt_of_le_of_ne (h1 _) fun e => this ((h2 _).2 e))

/-- The part of a face outside `I`, as a face of the interval configuration. -/
def toQuo (I J K : Finset ι) : Finset {i // i ∈ J \ I} := univ.filter fun i => i.1 ∈ K

/-- The face with a given part outside `I`. -/
def ofQuo (I J : Finset ι) (K : Finset {i // i ∈ J \ I}) : Finset ι := I ∪ K.map (Function.Embedding.subtype _)

lemma toQuo_isF {K : Finset ι} (hK : IsF u K) (hIK : I ⊆ K) : IsF (quo u I J) (toQuo I J K) := by
  obtain ⟨φ, h1, h2⟩ := hK
  refine ⟨(Submodule.span ℝ (u '' I)).liftQ φ ?_, fun i => h1 i.1, fun i => ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
    exact (h2 i).1 (hIK hi)
  · simp only [toQuo, mem_filter, mem_univ, true_and]; exact h2 i.1

lemma ofQuo_isF (hJ : IsF u J) (hIJ : I ⊆ J) {K : Finset {i // i ∈ J \ I}} (hK : IsF (quo u I J) K) :
    IsF u (ofQuo I J K) := by
  obtain ⟨φ, h1, h2⟩ := hJ
  obtain ⟨ψ, h3, h4⟩ := hK
  let ψ' := ψ.comp (Submodule.span ℝ (u '' I)).mkQ
  have h5 : ∀ i ∈ I, ψ' (u i) = 0 := fun i hi => by
    have : (Submodule.span ℝ (u '' I)).mkQ (u i) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span ⟨i, hi, rfl⟩
    simp only [ψ', LinearMap.comp_apply, this, map_zero]
  obtain ⟨t, ht, h6⟩ := exists_small (E := Dual ℝ U) (Jᶜ) (fun i => -Dual.eval ℝ U (u i)) (x := φ) ψ' fun i hi => by
    simp only [LinearMap.neg_apply, Dual.eval_apply]
    exact neg_pos.2 (lt_of_le_of_ne (h1 _) fun e => mem_compl.1 hi ((h2 _).2 e))
  simp only [LinearMap.neg_apply, Dual.eval_apply, mem_compl] at h6
  have h7 : ∀ i ∈ J, (φ + t • ψ') (u i) = t * ψ' (u i) := fun i hi => by
    rw [LinearMap.add_apply, (h2 i).1 hi, zero_add]; rfl
  have h8 : ∀ i (hi : i ∈ J \ I), ψ' (u i) = ψ (quo u I J ⟨i, hi⟩) := fun i hi => rfl
  refine ⟨φ + t • ψ', fun i => ?_, fun i => ?_⟩
  · by_cases hi : i ∈ J
    · rw [h7 i hi]
      by_cases hi' : i ∈ I
      · rw [h5 i hi', mul_zero]
      · rw [h8 i (mem_sdiff.2 ⟨hi, hi'⟩)]; exact mul_nonpos_of_nonneg_of_nonpos ht.le (h3 _)
    · exact (neg_pos.1 (h6 i hi)).le
  · simp only [ofQuo, mem_union, mem_map, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    by_cases hi : i ∈ J
    · rw [h7 i hi, mul_eq_zero, or_iff_right ht.ne']
      by_cases hi' : i ∈ I
      · simp [hi', h5 i hi']
      · rw [h8 i (mem_sdiff.2 ⟨hi, hi'⟩), ← h4]
        simp [hi', hi]
    · constructor
      · rintro (h | ⟨h, -⟩)
        · exact absurd (hIJ h) hi
        · exact absurd (mem_sdiff.1 h).1 hi
      · intro h; exact absurd h (neg_pos.1 (h6 i hi)).ne

lemma ofQuo_toQuo {K : Finset ι} (h1 : I ⊆ K) (h2 : K ⊆ J) : ofQuo I J (toQuo I J K) = K := by
  ext i
  simp only [ofQuo, toQuo, mem_union, mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.coe_subtype, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right, mem_sdiff]
  constructor
  · rintro (h | h)
    · exact h1 h
    · exact h.1
  · intro h
    by_cases hi : i ∈ I
    · exact Or.inl hi
    · exact Or.inr ⟨h, h2 h, hi⟩

lemma toQuo_ofQuo (K : Finset {i // i ∈ J \ I}) : toQuo I J (ofQuo I J K) = K := by
  ext ⟨i, hi⟩
  have := (mem_sdiff.1 hi).2
  simp [ofQuo, toQuo, this]

lemma rk_ofQuo (K : Finset {i // i ∈ J \ I}) : rk u (ofQuo I J K) = rk (quo u I J) K + rk u I := by
  set S := Submodule.span ℝ (u '' I) with hS
  set T := Submodule.span ℝ (u '' ofQuo I J K) with hT
  have hST : S ≤ T := Submodule.span_mono (Set.image_mono (coe_subset.2 subset_union_left))
  have h1 : Submodule.span ℝ (quo u I J '' K) = T.map S.mkQ := by
    rw [hT, Submodule.map_span, ← Set.image_comp]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨i.1, by simp only [ofQuo, coe_union, coe_map, Set.mem_union]; exact Or.inr ⟨i, hi, rfl⟩, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      simp only [ofQuo, coe_union, coe_map, Set.mem_union] at hi
      rcases hi with hi | ⟨i, hi, rfl⟩
      · have : S.mkQ (u i) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span ⟨i, hi, rfl⟩
        simp only [Function.comp_apply, this]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨i, hi, rfl⟩
  have h2 := LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict T)
  have h3 : LinearMap.range (S.mkQ.domRestrict T) = T.map S.mkQ := LinearMap.range_domRestrict _ _
  have h4 : finrank ℝ (LinearMap.ker (S.mkQ.domRestrict T)) = finrank ℝ S := by
    have h5 : Submodule.map T.subtype (LinearMap.ker (S.mkQ.domRestrict T)) = S := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.subtype_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨fun ⟨w, h, e⟩ => e ▸ h, fun h => ⟨⟨y, hST h⟩, h, rfl⟩⟩
    rw [← Submodule.finrank_map_subtype_eq, h5]
  rw [h4] at h2
  rw [rk, rk, rk, h1, ← h3]; exact h2.symm

/-- The interval between two faces is the face poset of the interval configuration. -/
def quoEmb (I J : CF u) (hIJ : I ≤ J) : CF (quo u I.1 J.1) ↪o CF u where
  toFun K := ⟨ofQuo I.1 J.1 K.1, ofQuo_isF J.2 hIJ K.2⟩
  inj' K L h := Subtype.ext (by
    rw [← toQuo_ofQuo K.1, ← toQuo_ofQuo L.1]; exact congrArg (fun M : CF u => toQuo I.1 J.1 M.1) h)
  map_rel_iff' {K L} := by
    constructor
    · intro h i hi
      have h1 : i ∈ toQuo I.1 J.1 (ofQuo I.1 J.1 K.1) := by rw [toQuo_ofQuo]; exact hi
      have h2 : i ∈ toQuo I.1 J.1 (ofQuo I.1 J.1 L.1) := by
        simp only [toQuo, mem_filter, mem_univ, true_and] at h1 ⊢
        exact h h1
      rwa [toQuo_ofQuo] at h2
    · intro h
      exact union_subset_union_right (map_subset_map.2 h)

lemma quoEmb_range (I J : CF u) (hIJ : I ≤ J) (K : CF u) : K ∈ Set.range (quoEmb I J hIJ) ↔ I ≤ K ∧ K ≤ J := by
  constructor
  · rintro ⟨K, rfl⟩
    refine ⟨show I.1 ⊆ _ from subset_union_left, show _ ⊆ J.1 from union_subset hIJ fun i hi => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_map.1 hi
    exact (mem_sdiff.1 i.2).1
  · rintro ⟨h1, h2⟩
    exact ⟨⟨toQuo I.1 J.1 K.1, toQuo_isF K.2 h1⟩, Subtype.ext (ofQuo_toQuo h1 h2)⟩

/-- Sums over an interval. -/
lemma sum_Icc_quo {I J : CF u} (hIJ : I ≤ J) (F : ℕ → ℝ) :
    ∑ K ∈ Icc I J, F (rk u K.1) = ∑ K : CF (quo u I.1 J.1), F (rk (quo u I.1 J.1) K.1 + rk u I.1) := by
  refine sum_bij' (fun K _ => if h : I ≤ K then ⟨toQuo I.1 J.1 K.1, toQuo_isF K.2 h⟩ else ⟨univ, isF_univ _⟩)
    (fun K _ => ⟨ofQuo I.1 J.1 K.1, ofQuo_isF J.2 hIJ K.2⟩) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro K _
    refine mem_Icc.2 ⟨show I.1 ⊆ _ from subset_union_left, show _ ⊆ J.1 from union_subset hIJ ?_⟩
    intro i hi
    obtain ⟨i, -, rfl⟩ := mem_map.1 hi
    exact (mem_sdiff.1 i.2).1
  · intro K hK
    obtain ⟨h1, h2⟩ := mem_Icc.1 hK
    rw [dite_eq_left h1]; exact Subtype.ext (ofQuo_toQuo h1 h2)
  · intro K _
    rw [dite_eq_left (show I ≤ _ from show I.1 ⊆ _ from subset_union_left)]
    exact Subtype.ext (toQuo_ofQuo K.1)
  · intro K hK
    obtain ⟨h1, h2⟩ := mem_Icc.1 hK
    rw [dite_eq_left h1, ← rk_ofQuo, ofQuo_toQuo h1 h2]

end interval

/-- A pointed configuration whose only nonempty face is everything has rank one. -/
lemma rk_one [Nonempty ι] {u : ι → U} (hu : Pos u) (h : ∀ I, IsF u I → I = ∅ ∨ I = univ) : rk u univ = 1 := by
  classical
  obtain ⟨e, he⟩ := hu
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 : ∀ i, e (u i₀) • u i = e (u i) • u i₀ := by
    intro i
    rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff ℝ]
    intro l
    obtain ⟨I, h2, h3, h4⟩ := exists_max_face he l
    have h5 := (h I h2).resolve_left h3.ne_empty
    subst h5
    have h6 := (h4 i).1 (mem_univ _) i₀
    have h7 := (h4 i₀).1 (mem_univ _) i
    simp only [map_sub, map_smul, smul_eq_mul]; linarith
  have h2 : Submodule.span ℝ (u '' (univ : Finset ι)) = Submodule.span ℝ {u i₀} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨i, -, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨(e (u i₀))⁻¹ * e (u i), ?_⟩
      rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (he i₀).ne', one_smul]
    · simp
  rw [rk, h2, finrank_span_singleton]
  intro h3; have := he i₀; rw [h3, map_zero] at this; exact lt_irrefl _ this

/-- The faces of a pointed configuration form an **Eulerian poset**. -/
theorem isEulerian_CF (u : ι → U) : IsEulerian fun I : CF u => rk u I.1 where
  mono I J h := rk_le_of_lt I.2 h
  cov I J h := by
    classical
    have h1 : I.1 ⊂ J.1 := h.1
    obtain ⟨j, hj, hjI⟩ := exists_of_ssubset h1
    have : Nonempty {i // i ∈ J.1 \ I.1} := ⟨⟨j, mem_sdiff.2 ⟨hj, hjI⟩⟩⟩
    have h2 := rk_one (quo_pos (J := J.1) I.2) fun K hK => by
      by_contra h3
      push Not at h3
      obtain ⟨k, hk⟩ := h3.1
      obtain ⟨l, hl⟩ := not_forall.1 (mt eq_univ_iff_forall.2 h3.2)
      have hsub : ofQuo I.1 J.1 K ⊆ J.1 := union_subset h1.1 fun i hi => by
        obtain ⟨i, -, rfl⟩ := mem_map.1 hi
        exact (mem_sdiff.1 i.2).1
      have e1 : ∀ i : {i // i ∈ J.1 \ I.1}, i.1 ∈ ofQuo I.1 J.1 K ↔ i ∈ K := fun i => by
        conv_rhs => rw [← toQuo_ofQuo K]
        simp [toQuo]
      refine h.2 (c := ⟨ofQuo I.1 J.1 K, ofQuo_isF J.2 h1.1 hK⟩) ?_ ?_
      · refine lt_of_le_not_ge (show I.1 ⊆ _ from subset_union_left) fun h4 => ?_
        exact (mem_sdiff.1 k.2).2 (h4 ((e1 k).2 hk))
      · refine lt_of_le_not_ge hsub fun h4 => hl ((e1 l).1 (h4 (mem_sdiff.1 l.2).1))
    have h3 := rk_ofQuo (u := u) (I := I.1) (J := J.1) univ
    have h4 : ofQuo I.1 J.1 univ = J.1 := by
      have := ofQuo_toQuo h1.1 (Subset.refl J.1)
      rwa [show toQuo I.1 J.1 J.1 = univ from by ext i; simp [toQuo, (mem_sdiff.1 i.2).1]] at this
    rw [h4, h2] at h3
    exact h3.trans (add_comm _ _)
  alt I J h := by
    classical
    obtain ⟨j, hj, hjI⟩ := exists_of_ssubset (show I.1 ⊂ J.1 from h)
    have : Nonempty {i // i ∈ J.1 \ I.1} := ⟨⟨j, mem_sdiff.2 ⟨hj, hjI⟩⟩⟩
    rw [sum_Icc_quo h.le fun n => (-1 : ℝ) ^ n]
    simp only [pow_add, ← sum_mul, euler (quo_pos I.2), zero_mul]

end fd

/-- Every element of the cone is a strictly positive combination of the generators in a face. -/
lemma exists_relint [DecidableEq ι] {u : ι → U} (hu : Pos u) {x : U} (hx : ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • u i) :
    ∃ I, IsF u I ∧ ∃ c : ι → ℝ, (∀ i ∈ I, 0 < c i) ∧ x = ∑ i ∈ I, c i • u i := by
  classical
  obtain ⟨h, hh⟩ := hu
  let I : Finset ι := univ.filter fun i => ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • u i ∧ 0 < c i
  have hI : ∀ i, i ∈ I ↔ ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • u i ∧ 0 < c i := fun i => by simp [I]
  have hoff : ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → x = ∑ i, c i • u i → ∀ i ∉ I, c i = 0 := fun c h1 h2 i hi => by
    by_contra h3
    exact hi ((hI i).2 ⟨c, h1, h2, lt_of_le_of_ne (h1 i) (Ne.symm h3)⟩)
  obtain ⟨c, hc, hxc⟩ : ∃ c : ι → ℝ, (∀ i ∈ I, 0 < c i) ∧ x = ∑ i ∈ I, c i • u i := by
    obtain ⟨c₀, h1, h2⟩ := hx
    rcases I.eq_empty_or_nonempty with h3 | h3
    · refine ⟨c₀, by simp [h3], ?_⟩
      rw [h3, sum_empty, h2]
      exact sum_eq_zero fun i _ => by rw [hoff c₀ h1 h2 i (by simp [h3]), zero_smul]
    · choose! f hf1 hf2 hf3 using fun i hi => (hI i).1 hi
      have hcard : (0 : ℝ) < #I := by exact_mod_cast h3.card_pos
      refine ⟨fun j => (#I : ℝ)⁻¹ * ∑ i ∈ I, f i j, fun i hi => ?_, ?_⟩
      · exact mul_pos (inv_pos.2 hcard) (sum_pos' (fun j hj => hf1 j hj i) ⟨i, hi, hf3 i hi⟩)
      · have h4 : ∀ i ∈ I, ∑ j ∈ I, f i j • u j = x := fun i hi => by
          conv_rhs => rw [hf2 i hi]
          exact sum_subset (subset_univ _) fun j _ hj => by rw [hoff _ (hf1 i hi) (hf2 i hi) j hj, zero_smul]
        simp only [mul_smul, sum_smul, ← smul_sum]
        rw [sum_comm, sum_congr rfl h4, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ hcard.ne', one_smul]
  have key : ∀ j ∉ I, ∃ φ : U →ₗ[ℝ] ℝ, (∀ i, φ (u i) ≤ 0) ∧ 0 ≤ φ x ∧ φ (u j) < 0 := by
    intro j hj
    obtain ⟨φ, h1, h2⟩ := farkas (univ : Finset (Option ι)) (fun o => o.elim x fun i => -u i) (u j) (by
      rintro ⟨d, hd, he⟩
      rw [Fintype.sum_option] at he
      simp only [Option.elim_none, Option.elim_some, smul_neg, sum_neg_distrib] at he
      obtain ⟨c₀, h1, h2⟩ := hx
      have h3 : d none • x = u j + ∑ i, d (some i) • u i := by rw [he]; abel
      have h4 : 0 < d none := by
        have h5 := congrArg h h3
        rw [map_smul, map_add, map_sum, smul_eq_mul] at h5
        have h6 : 0 ≤ ∑ i, h (d (some i) • u i) := sum_nonneg fun i _ => by
          rw [map_smul]; exact mul_nonneg (hd _ (mem_univ _)) (hh i).le
        rcases (hd none (mem_univ _)).eq_or_lt with h7 | h7
        · rw [← h7, zero_mul] at h5; linarith [hh j]
        · exact h7
      refine hj ((hI j).2 ⟨fun i => (d none)⁻¹ * ((if i = j then 1 else 0) + d (some i)), fun i => ?_, ?_, ?_⟩)
      · refine mul_nonneg (inv_pos.2 h4).le (add_nonneg ?_ (hd _ (mem_univ _)))
        split_ifs <;> norm_num
      · simp only [mul_smul, ← smul_sum, add_smul, sum_add_distrib, ite_smul, one_smul, zero_smul,
          sum_ite_eq', mem_univ, ite_true]
        rw [← h3, smul_smul, inv_mul_cancel₀ h4.ne', one_smul]
      · have := hd (some j) (mem_univ _)
        simp only [ite_true]
        positivity)
    refine ⟨φ, fun i => ?_, h1 none (mem_univ _), h2⟩
    have := h1 (some i) (mem_univ _)
    simpa using this
  choose! φ h1 h2 h3 using key
  refine ⟨I, ⟨∑ j ∈ Iᶜ, φ j, fun i => ?_, fun i => ?_⟩, c, hc, hxc⟩
  · rw [LinearMap.sum_apply]; exact sum_nonpos fun j hj => h1 j (mem_compl.1 hj) i
  · rw [LinearMap.sum_apply]
    constructor
    · intro hi
      refine sum_eq_zero fun j hj => ?_
      have hj' := mem_compl.1 hj
      have h4 := h2 j hj'
      rw [hxc, map_sum] at h4
      have h5 : ∀ k ∈ I, φ j (c k • u k) ≤ 0 := fun k hk => by
        rw [map_smul]; exact mul_nonpos_of_nonneg_of_nonpos (hc k hk).le (h1 j hj' k)
      have h6 := (sum_eq_zero_iff_of_nonpos h5).1 (le_antisymm (sum_nonpos h5) h4) i hi
      rw [map_smul, smul_eq_mul, mul_eq_zero] at h6
      exact h6.resolve_left (hc i hi).ne'
    · intro h4
      by_contra hi
      have h5 := (sum_eq_zero_iff_of_nonpos fun j hj => h1 j (mem_compl.1 hj) i).1 h4 i (mem_compl.2 hi)
      exact (h3 i hi).ne h5

end AugmentedChowSimplexMinimum
