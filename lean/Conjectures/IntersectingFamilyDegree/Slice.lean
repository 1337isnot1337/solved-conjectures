import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The disjointness operator on `k`-sets

The operator that averages a function on `k`-sets over the disjoint `k`-sets, and its action on the
filtration by degree. This is the spectral input of Section 2 of the written proof, proved here.
-/

open Finset
open scoped InnerProductSpace

namespace IntersectingFamilyDegree

/-! ### An abstract filtration lemma -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The component of `φ` between two consecutive steps of a filtration. -/
noncomputable def comp (U : ℕ → Submodule ℝ E) (φ : E) : ℕ → E
  | 0 => (U 0).starProjection φ
  | i + 1 => (U (i + 1)).starProjection φ - (U i).starProjection φ

lemma comp_succ_mem {U : ℕ → Submodule ℝ E} {i : ℕ} (h : U i ≤ U (i + 1)) (φ : E) :
    comp U φ (i + 1) ∈ U (i + 1) :=
  Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
    (h (Submodule.starProjection_apply_mem _ _))

lemma inner_comp_succ {U : ℕ → Submodule ℝ E} {i : ℕ} (h : U i ≤ U (i + 1)) (φ : E) {u : E}
    (hu : u ∈ U i) : ⟪u, comp U φ (i + 1)⟫_ℝ = 0 := by
  have h1 := Submodule.sub_starProjection_mem_orthogonal (K := U i) φ
  have h2 := Submodule.sub_starProjection_mem_orthogonal (K := U (i + 1)) φ
  rw [Submodule.mem_orthogonal] at h1 h2
  have e : comp U φ (i + 1)
      = (φ - (U i).starProjection φ) - (φ - (U (i + 1)).starProjection φ) := by
    rw [comp]; abel
  rw [e, inner_sub_right, h1 u hu, h2 u (h hu), sub_zero]

/-- If a symmetric operator acts by `e i` on `U i` modulo `U (i-1)`, its quadratic form is the sum
of the squared norms of the components weighted by the `e i`. -/
theorem filtration {U : ℕ → Submodule ℝ E} {D : E →ₗ[ℝ] E} (hD : D.IsSymmetric) {e : ℕ → ℝ}
    {k : ℕ} (hU : ∀ i < k, U i ≤ U (i + 1)) (h0 : ∀ u ∈ U 0, D u = e 0 • u)
    (hs : ∀ i < k, ∀ u ∈ U (i + 1), D u - e (i + 1) • u ∈ U i) (φ : E) (j : ℕ) (hj : j ≤ k) :
    ⟪(U j).starProjection φ, (U j).starProjection φ⟫_ℝ
        = ∑ i ∈ range (j + 1), ⟪comp U φ i, comp U φ i⟫_ℝ ∧
      ⟪(U j).starProjection φ, D ((U j).starProjection φ)⟫_ℝ
        = ∑ i ∈ range (j + 1), e i * ⟪comp U φ i, comp U φ i⟫_ℝ := by
  have hstab : ∀ j ≤ k, ∀ u ∈ U j, D u ∈ U j := by
    intro j hj u hu
    cases j with
    | zero => rw [h0 u hu]; exact Submodule.smul_mem _ _ hu
    | succ i =>
      have := Submodule.add_mem _ (hU i hj (hs i hj u hu)) (Submodule.smul_mem _ (e (i + 1)) hu)
      rwa [sub_add_cancel] at this
  induction j with
  | zero =>
    have hm := Submodule.starProjection_apply_mem (U 0) φ
    simp only [zero_add, range_one, sum_singleton, comp, true_and]
    rw [h0 _ hm, inner_smul_right]
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hm := Submodule.starProjection_apply_mem (U j) φ
    have hc := comp_succ_mem (hU j hj) φ
    have ho : ∀ u ∈ U j, ⟪u, comp U φ (j + 1)⟫_ℝ = 0 := fun u hu => inner_comp_succ (hU j hj) φ hu
    have hdec : (U (j + 1)).starProjection φ = (U j).starProjection φ + comp U φ (j + 1) := by
      rw [comp]; abel
    -- the component is an eigenvector
    have heig : D (comp U φ (j + 1)) = e (j + 1) • comp U φ (j + 1) := by
      have h1 := hs j hj _ hc
      have h2 : ⟪D (comp U φ (j + 1)) - e (j + 1) • comp U φ (j + 1),
          D (comp U φ (j + 1)) - e (j + 1) • comp U φ (j + 1)⟫_ℝ = 0 := by
        conv_lhs => rw [inner_sub_right, inner_smul_right, ho _ h1, mul_zero, sub_zero]
        rw [real_inner_comm, hD, real_inner_comm, ho _ (hstab j (by omega) _ h1)]
      exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)
    have o1 := ho _ hm
    have o2 := ho _ (hstab j (by omega) _ hm)
    constructor
    · rw [sum_range_succ, ← i1, hdec, inner_add_left, inner_add_right, inner_add_right, o1,
        real_inner_comm _ (comp U φ (j + 1)), o1]
      ring
    · rw [sum_range_succ, ← i2, hdec, map_add, heig, inner_add_left, inner_add_right,
        inner_add_right, inner_smul_right, inner_smul_right, o1,
        real_inner_comm _ (comp U φ (j + 1)), o2]
      ring

end Abstract

/-! ### The slice -/

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
/-- Counting the `k`-subsets of `W` that contain `S`. -/
lemma card_supersets {W S : Finset α} (hS : S ⊆ W) (k : ℕ) (hk : #S ≤ k) :
    #((powersetCard k W).filter (fun L => S ⊆ L)) = (#W - #S).choose (k - #S) := by
  rw [← card_sdiff_of_subset hS, ← card_powersetCard]
  refine card_bij' (fun L _ => L \ S) (fun L _ => L ∪ S) ?_ ?_ ?_ ?_
  · intro L hL
    simp only [mem_filter, mem_powersetCard] at hL ⊢
    exact ⟨sdiff_subset_sdiff hL.1.1 subset_rfl, by rw [card_sdiff_of_subset hL.2, hL.1.2]⟩
  · intro L hL
    simp only [mem_filter, mem_powersetCard] at hL ⊢
    refine ⟨⟨union_subset (hL.1.trans sdiff_subset) hS, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint (disjoint_of_subset_left hL.1 sdiff_disjoint), hL.2]
    omega
  · intro L hL
    simp only [mem_filter] at hL
    exact sdiff_union_of_subset hL.2
  · intro L hL
    simp only [mem_powersetCard] at hL
    exact union_sdiff_cancel_right (disjoint_of_subset_left hL.1 sdiff_disjoint)

/-- Functions on the `k`-sets of `α`, with the counting inner product. -/
abbrev SliceFun (α : Type*) [DecidableEq α] [Fintype α] (k : ℕ) :=
  EuclideanSpace ℝ {K : Finset α // #K = k}

lemma inner_eq {k : ℕ} (φ ψ : SliceFun α k) : ⟪φ, ψ⟫_ℝ = ∑ K, φ K * ψ K := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun K _ => by simp [mul_comm]

omit [DecidableEq α] in
/-- Sums over the slice as sums over `powersetCard`. -/
lemma sum_slice {k : ℕ} (g : Finset α → ℝ) :
    ∑ K : {K : Finset α // #K = k}, g K = ∑ K ∈ powersetCard k univ, g K := by
  rw [← sum_subtype (p := fun K : Finset α => #K = k)]
  intro K; simp [mem_powersetCard]

/-- The monomial `x_S`: the indicator of the `k`-sets that contain `S`. -/
noncomputable def mono (k : ℕ) (S : Finset α) : SliceFun α k :=
  WithLp.toLp 2 fun K => if S ⊆ K.1 then 1 else 0

@[simp] lemma mono_apply {k : ℕ} (S : Finset α) (K : {K : Finset α // #K = k}) :
    mono k S K = if S ⊆ K.1 then 1 else 0 := rfl

lemma inner_mono {k : ℕ} (S R : Finset α) (h : #(S ∪ R) ≤ k) :
    ⟪mono k S, mono k R⟫_ℝ = (Fintype.card α - #(S ∪ R)).choose (k - #(S ∪ R)) := by
  rw [inner_eq]
  simp only [mono_apply]
  have := sum_slice (k := k) (fun K => (if S ⊆ K then (1 : ℝ) else 0) * (if R ⊆ K then 1 else 0))
  rw [this, ← card_univ, ← card_supersets (subset_univ (S ∪ R)) k h, card_filter]
  push_cast
  refine sum_congr rfl fun K _ => ?_
  by_cases h1 : S ⊆ K <;> by_cases h2 : R ⊆ K <;> simp [h1, h2, union_subset_iff]

/-- Functions of degree at most `j`: the span of the monomials of degree `j`. -/
noncomputable def level (α : Type*) [DecidableEq α] [Fintype α] (k j : ℕ) :
    Submodule ℝ (SliceFun α k) :=
  Submodule.span ℝ (mono k '' {S : Finset α | #S = j})

lemma mono_mem_level {k j : ℕ} {S : Finset α} (h : #S = j) : mono k S ∈ level α k j :=
  Submodule.subset_span ⟨S, h, rfl⟩

lemma level_le_succ {k j : ℕ} (hj : j < k) : level α k j ≤ level α k (j + 1) := by
  rw [level, Submodule.span_le]
  rintro _ ⟨S, hS, rfl⟩
  have key : ((k - j : ℕ) : ℝ) • mono k S = ∑ i ∈ univ \ S, mono k (insert i S) := by
    ext K
    rw [PiLp.smul_apply, mono_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [mono_apply, insert_subset_iff]
    by_cases hSK : S ⊆ K.1
    · simp only [hSK, and_true, ite_true, smul_eq_mul, mul_one]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have : (univ \ S).filter (fun i => i ∈ K.1) = K.1 \ S := by ext i; simp [and_comm]
      rw [this, card_sdiff_of_subset hSK, K.2, hS]
    · simp [hSK]
  have h0 : ((k - j : ℕ) : ℝ) ≠ 0 := by
    have : k - j ≠ 0 := by omega
    exact_mod_cast this
  have : mono k S = ((k - j : ℕ) : ℝ)⁻¹ • ∑ i ∈ univ \ S, mono k (insert i S) := by
    rw [← key, smul_smul, inv_mul_cancel₀ h0, one_smul]
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => mono_mem_level ?_)
  rw [card_insert_of_notMem (mem_sdiff.1 hi).2, hS]

lemma level_mono {k i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : level α k i ≤ level α k j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (level_le_succ (by omega))

lemma level_top (k : ℕ) : level α k k = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  have : φ = ∑ K : {K : Finset α // #K = k}, φ K • mono k K.1 := by
    ext L
    rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single L]
    · simp
    · intro K _ hKL
      have : ¬ K.1 ⊆ L.1 := fun h => hKL (Subtype.ext (eq_of_subset_of_card_le h (by rw [K.2, L.2])))
      simp [this]
    · simp
  rw [this]
  exact Submodule.sum_mem _ fun K _ => Submodule.smul_mem _ _ (mono_mem_level K.2)

/-- The disjointness operator: the average over the disjoint `k`-sets. -/
noncomputable def disj (α : Type*) [DecidableEq α] [Fintype α] (k : ℕ) :
    SliceFun α k →ₗ[ℝ] SliceFun α k where
  toFun φ := WithLp.toLp 2 fun K =>
    (∑ L, if Disjoint K.1 L.1 then φ L else 0) / ((Fintype.card α - k).choose k : ℝ)
  map_add' φ ψ := by
    ext K
    simp only [PiLp.add_apply]
    rw [← add_div, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun L _ => by split_ifs <;> simp
  map_smul' c φ := by
    ext K
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_div_assoc', mul_sum]
    congr 1
    exact sum_congr rfl fun L _ => by split_ifs <;> simp

lemma disj_apply {k : ℕ} (φ : SliceFun α k) (K : {K : Finset α // #K = k}) :
    disj α k φ K
      = (∑ L, if Disjoint K.1 L.1 then φ L else 0) / ((Fintype.card α - k).choose k : ℝ) := rfl

lemma disj_symmetric (k : ℕ) : (disj α k).IsSymmetric := by
  intro φ ψ
  rw [inner_eq, inner_eq]
  simp_rw [disj_apply, div_mul_eq_mul_div, mul_div_assoc', sum_mul, mul_sum]
  rw [← sum_div, ← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => ?_
  simp only [disjoint_comm (a := L.1)]
  split_ifs <;> ring

/-- The number `λ_j`. -/
noncomputable def lam (n k j : ℕ) : ℝ := (n - k - j).choose (k - j) / (n - k).choose k

/-- The disjointness operator on a monomial. -/
lemma disj_mono {k : ℕ} (S : Finset α) (hS : #S ≤ k) :
    disj α k (mono k S)
      = lam (Fintype.card α) k #S • ∑ R ∈ S.powerset, (-1 : ℝ) ^ #R • mono k R := by
  ext K
  rw [disj_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, lam,
    div_mul_eq_mul_div]
  congr 1
  have h1 : (∑ L : {L : Finset α // #L = k}, if Disjoint K.1 L.1 then mono k S L else 0)
      = #((powersetCard k (univ \ K.1)).filter (fun L => S ⊆ L)) := by
    simp only [mono_apply]
    rw [sum_slice (k := k) (fun L => if Disjoint K.1 L then (if S ⊆ L then (1 : ℝ) else 0) else 0)]
    rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext L
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_sdiff]
    rw [disjoint_comm]
    tauto
  have h2 : (∑ R ∈ S.powerset, ((-1 : ℝ) ^ #R • mono k R) K) = if Disjoint S K.1 then 1 else 0 := by
    have e1 : (∑ R ∈ S.powerset, ((-1 : ℝ) ^ #R • mono k R) K)
        = ∑ R ∈ (S ∩ K.1).powerset, (-1 : ℝ) ^ #R := by
      simp only [PiLp.smul_apply, mono_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext R; simp [subset_inter_iff]
    have e2 := sum_powerset_neg_one_pow_card (x := S ∩ K.1)
    rw [e1]
    have e3 : (∑ R ∈ (S ∩ K.1).powerset, (-1 : ℝ) ^ #R)
        = ((∑ R ∈ (S ∩ K.1).powerset, (-1 : ℤ) ^ #R : ℤ) : ℝ) := by push_cast; rfl
    rw [e3, e2]
    by_cases h : S ∩ K.1 = ∅
    · simp [h, disjoint_iff_inter_eq_empty]
    · simp [h, disjoint_iff_inter_eq_empty]
  rw [h1, h2]
  by_cases hd : Disjoint S K.1
  · rw [card_supersets (subset_sdiff.2 ⟨subset_univ _, hd⟩) k hS,
      card_sdiff_of_subset (subset_univ _), card_univ, K.2, ite_eq_left hd, mul_one]
  · rw [ite_eq_right hd, mul_zero, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro L hL hSL
    exact hd (disjoint_of_subset_left (hSL.trans (mem_powersetCard.1 hL).1) sdiff_disjoint)

/-- The signed value `(-1)^j λ_j`. -/
noncomputable def eig (n k j : ℕ) : ℝ := (-1) ^ j * lam n k j

lemma disj_level_succ {k j : ℕ} (hj : j < k) {u : SliceFun α k} (hu : u ∈ level α k (j + 1)) :
    disj α k u - eig (Fintype.card α) k (j + 1) • u ∈ level α k j := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨S, hS, rfl⟩ := hu
    have hS' : #S = j + 1 := hS
    rw [disj_mono S (by omega), hS', eig, mul_comm, mul_smul, ← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    rw [← sum_erase_add _ _ (mem_powerset_self S), hS', add_sub_cancel_right]
    refine Submodule.sum_mem _ fun R hR => Submodule.smul_mem _ _ ?_
    rw [mem_erase, mem_powerset] at hR
    have := card_lt_card (hR.2.ssubset_of_ne hR.1)
    exact level_mono (by omega) (by omega) (mono_mem_level rfl)
  | zero => simp
  | add u v _ _ h1 h2 =>
    rw [map_add, smul_add, add_sub_add_comm]
    exact Submodule.add_mem _ h1 h2
  | smul c u _ h =>
    rw [map_smul, smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ _ h

lemma disj_level_zero {k : ℕ} {u : SliceFun α k} (hu : u ∈ level α k 0) :
    disj α k u = eig (Fintype.card α) k 0 • u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨S, hS, rfl⟩ := hu
    have hS' : S = ∅ := card_eq_zero.1 hS
    subst hS'
    rw [disj_mono ∅ (by simp), eig]
    simp
  | zero => simp
  | add u v _ _ h1 h2 => rw [map_add, smul_add, h1, h2]
  | smul c u _ h => rw [map_smul, smul_comm, h]

/-- The quadratic form of the disjointness operator in terms of the components. -/
theorem disj_quadratic {k : ℕ} (φ : SliceFun α k) :
    ⟪φ, φ⟫_ℝ = ∑ i ∈ range (k + 1), ⟪comp (level α k) φ i, comp (level α k) φ i⟫_ℝ ∧
      ⟪φ, disj α k φ⟫_ℝ = ∑ i ∈ range (k + 1),
        eig (Fintype.card α) k i * ⟪comp (level α k) φ i, comp (level α k) φ i⟫_ℝ := by
  have := filtration (U := level α k) (disj_symmetric k) (e := eig (Fintype.card α) k)
    (fun i hi => level_le_succ hi) (fun u hu => disj_level_zero hu)
    (fun i hi u hu => disj_level_succ hi hu) φ k le_rfl
  rwa [level_top, Submodule.starProjection_top, ContinuousLinearMap.id_apply] at this

end IntersectingFamilyDegree
