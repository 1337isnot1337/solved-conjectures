import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Farkas' lemma and Euler characteristics of relatively open cones
-/

namespace AugmentedChowSimplexMinimum

open Finset Module

/-- **Farkas' lemma** for a finite family of vectors. -/
lemma farkas {U ι : Type*} [AddCommGroup U] [Module ℝ U] (s : Finset ι) (g : ι → U) (b : U)
    (h : ¬ ∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) ∧ b = ∑ i ∈ s, c i • g i) :
    ∃ φ : U →ₗ[ℝ] ℝ, (∀ i ∈ s, 0 ≤ φ (g i)) ∧ φ b < 0 := by
  classical
  induction s using Finset.induction_on generalizing g b with
  | empty =>
    have hb : b ≠ 0 := fun hb => h ⟨0, by simp, by simp [hb]⟩
    obtain ⟨φ, hφ⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff ℝ b).1 hb)
    rcases lt_or_gt_of_ne hφ with h1 | h1
    · exact ⟨φ, by simp, h1⟩
    · exact ⟨-φ, by simp, by simpa using h1⟩
  | insert j s hj ih =>
    obtain ⟨φ, h1, h2⟩ := ih g b fun ⟨c, hc, hb⟩ => h ⟨fun i => if i = j then 0 else c i, fun i hi => by
      dsimp only; split_ifs with hij
      · exact le_rfl
      · exact hc i ((mem_insert.1 hi).resolve_left hij), by
      rw [sum_insert hj, hb]
      simp only [ite_true, zero_smul, zero_add]
      exact sum_congr rfl fun i hi => by rw [ite_eq_right]; rintro rfl; exact hj hi⟩
    by_cases h3 : 0 ≤ φ (g j)
    · exact ⟨φ, fun i hi => (mem_insert.1 hi).elim (fun e => e ▸ h3) (h1 i), h2⟩
    push Not at h3
    let T : U →ₗ[ℝ] U := LinearMap.id - (LinearMap.toSpanSingleton ℝ U (g j)).comp ((φ (g j))⁻¹ • φ)
    have hT : ∀ x, T x = x - ((φ (g j))⁻¹ * φ x) • g j := fun x => by simp [T]
    obtain ⟨ψ, h4, h5⟩ := ih (fun i => T (g i)) (T b) fun ⟨c, hc, hb⟩ => by
      refine h ⟨fun i => if i = j then (φ (g j))⁻¹ * φ b + ∑ i ∈ s, c i * (-(φ (g j))⁻¹ * φ (g i)) else c i,
        fun i hi => ?_, ?_⟩
      · dsimp only; split_ifs with hij
        · refine add_nonneg (mul_pos_of_neg_of_neg (inv_neg''.2 h3) h2).le (sum_nonneg fun i hi => ?_)
          exact mul_nonneg (hc i hi) (mul_nonneg (neg_nonneg.2 (inv_neg''.2 h3).le) (h1 i hi))
        · exact hc i ((mem_insert.1 hi).resolve_left hij)
      · rw [sum_insert hj]
        simp only [ite_true]
        have e1 : ∑ i ∈ s, (if i = j then (φ (g j))⁻¹ * φ b + ∑ i ∈ s, c i * (-(φ (g j))⁻¹ * φ (g i))
            else c i) • g i = ∑ i ∈ s, c i • g i := sum_congr rfl fun i hi => by
          rw [ite_eq_right]; rintro rfl; exact hj hi
        rw [e1, add_smul, sum_smul]
        have e2 : b = T b + ((φ (g j))⁻¹ * φ b) • g j := by rw [hT]; abel
        conv_lhs => rw [e2, hb]
        simp only [hT, smul_sub, sum_sub_distrib]
        rw [show ∑ i ∈ s, (c i * (-(φ (g j))⁻¹ * φ (g i))) • g j =
          -∑ i ∈ s, c i • ((φ (g j))⁻¹ * φ (g i)) • g j by
          rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by module]
        abel
    refine ⟨ψ.comp T, fun i hi => ?_, h5⟩
    rcases mem_insert.1 hi with rfl | hi
    · have : T (g i) = 0 := by rw [hT, inv_mul_cancel₀ h3.ne]; simp
      simp [this]
    · exact h4 i hi

/-! ### Euler characteristics -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

open scoped Classical in
/-- `(-1) ^ dim` for a nonempty set and `0` for the empty set. -/
noncomputable def sgn (C : Set E) : ℝ :=
  if C.Nonempty then (-1) ^ finrank ℝ (Submodule.span ℝ C) else 0

/-- The sum of the values `sgn` over the nonempty pieces into which a list of linear functionals
cuts a set by their signs. -/
noncomputable def chi : List (E →ₗ[ℝ] ℝ) → Set E → ℝ
  | [], C => sgn C
  | a :: A, C => chi A (C ∩ {x | a x < 0}) + chi A (C ∩ {x | a x = 0}) + chi A (C ∩ {x | 0 < a x})

lemma sgn_empty : sgn (∅ : Set E) = 0 := by simp [sgn]

lemma chi_empty (A : List (E →ₗ[ℝ] ℝ)) : chi A (∅ : Set E) = 0 := by
  induction A with
  | nil => exact sgn_empty
  | cons a A ih => simp [chi, ih]

/-- Points with the same signs. -/
def SameSigns (A : List (E →ₗ[ℝ] ℝ)) (x y : E) : Prop :=
  ∀ a ∈ A, (a x < 0 ↔ a y < 0) ∧ (a x = 0 ↔ a y = 0)

/-- Additivity over a partition into unions of pieces. -/
lemma chi_partition {κ : Type*} (s : Finset κ) (A : List (E →ₗ[ℝ] ℝ)) (D : Set E) (C : κ → Set E)
    (h1 : ∀ x ∈ D, ∃! k, k ∈ s ∧ x ∈ C k) (h2 : ∀ k ∈ s, C k ⊆ D)
    (h3 : ∀ x ∈ D, ∀ y ∈ D, SameSigns A x y → ∀ k ∈ s, x ∈ C k → y ∈ C k) :
    chi A D = ∑ k ∈ s, chi A (C k) := by
  induction A generalizing D C with
  | nil =>
    rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [chi_empty, sum_eq_zero]
      intro k hk
      rw [Set.subset_empty_iff.1 (h2 k hk), chi_empty]
    · obtain ⟨k, ⟨hk, hxk⟩, hu⟩ := h1 x hx
      have hD : C k = D := (h2 k hk).antisymm fun y hy => h3 x hx y hy (by simp [SameSigns]) k hk hxk
      rw [sum_eq_single_of_mem k hk, hD]
      intro l hl hlk
      have : C l = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro y hy
        exact hlk (hu l ⟨hl, h3 y (h2 l hl hy) x hx (by simp [SameSigns]) l hl hy⟩)
      rw [this, chi_empty]
  | cons a A ih =>
    have key : ∀ S : Set E, (∀ x ∈ S, ∀ y ∈ S, (a x < 0 ↔ a y < 0) ∧ (a x = 0 ↔ a y = 0)) →
        chi A (D ∩ S) = ∑ k ∈ s, chi A (C k ∩ S) := by
      intro S hS
      refine ih (D ∩ S) (fun k => C k ∩ S) ?_ ?_ ?_
      · rintro x ⟨hx, hxS⟩
        obtain ⟨k, ⟨hk, hxk⟩, hu⟩ := h1 x hx
        exact ⟨k, ⟨hk, hxk, hxS⟩, fun l hl => hu l ⟨hl.1, hl.2.1⟩⟩
      · exact fun k hk => Set.inter_subset_inter_left _ (h2 k hk)
      · rintro x ⟨hx, hxS⟩ y ⟨hy, hyS⟩ h k hk ⟨hxk, -⟩
        refine ⟨h3 x hx y hy ?_ k hk hxk, hyS⟩
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hS x hxS y hyS
        · exact h b hb
    simp only [chi]
    rw [key {x | a x < 0} (by simp only [Set.mem_ofPred_eq]; intro x hx y hy; constructor <;> constructor <;> intros <;> linarith),
      key {x | a x = 0} (by simp only [Set.mem_ofPred_eq]; intro x hx y hy; simp [hx, hy]),
      key {x | 0 < a x} (by simp only [Set.mem_ofPred_eq]; intro x hx y hy; constructor <;> constructor <;> intros <;> linarith),
      sum_add_distrib, sum_add_distrib]

/-- A set that is convex, closed under positive multiples and relatively open. -/
structure OpenCone (C : Set E) : Prop where
  add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C
  smul : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C
  opn : ∀ x ∈ C, ∀ y ∈ Submodule.span ℝ C, ∃ t : ℝ, 0 < t ∧ x + t • y ∈ C

lemma OpenCone.empty : OpenCone (∅ : Set E) := ⟨by simp, by simp, by simp⟩

lemma exists_small {κ : Type*} (s : Finset κ) (a : κ → E →ₗ[ℝ] ℝ) {x : E} (y : E)
    (h1 : ∀ k ∈ s, 0 < a k x) : ∃ t : ℝ, 0 < t ∧ ∀ k ∈ s, 0 < a k (x + t • y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert j s hj ih =>
    obtain ⟨t, ht, h⟩ := ih fun k hk => h1 k (mem_insert_of_mem hk)
    have h2 := h1 j (mem_insert_self _ _)
    have hc : 0 < |a j y| + 1 := by positivity
    refine ⟨min t (a j x / (|a j y| + 1)), lt_min ht (by positivity), fun k hk => ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    rcases mem_insert.1 hk with rfl | hk
    · have h3 : min t (a k x / (|a k y| + 1)) * (|a k y| + 1) ≤ a k x := by
        rw [← le_div_iff₀ hc]; exact min_le_right _ _
      have h4 : 0 < min t (a k x / (|a k y| + 1)) := lt_min ht (by positivity)
      have h5 := neg_abs_le (a k y)
      nlinarith
    · have h3 := h k hk
      rw [map_add, map_smul, smul_eq_mul] at h3
      have h4 := h1 k (mem_insert_of_mem hk)
      have h5 : min t (a j x / (|a j y| + 1)) ≤ t := min_le_left _ _
      have h6 : 0 < min t (a j x / (|a j y| + 1)) := lt_min ht (by positivity)
      by_cases h7 : 0 ≤ a k y
      · positivity
      · push Not at h7; nlinarith

/-- An intersection of a subspace with finitely many open half-spaces is an open cone. -/
lemma OpenCone.of_ineq {κ : Type*} (s : Finset κ) (S : Submodule ℝ E) (a : κ → E →ₗ[ℝ] ℝ) :
    OpenCone {x | x ∈ S ∧ ∀ k ∈ s, 0 < a k x} where
  add x hx y hy := ⟨S.add_mem hx.1 hy.1, fun k hk => by
    rw [map_add]; exact add_pos (hx.2 k hk) (hy.2 k hk)⟩
  smul x hx t ht := ⟨S.smul_mem _ hx.1, fun k hk => by
    rw [map_smul, smul_eq_mul]; exact mul_pos ht (hx.2 k hk)⟩
  opn x hx y hy := by
    have hy' : y ∈ S := Submodule.span_le.2 (fun z hz => hz.1) hy
    obtain ⟨t, ht, h⟩ := exists_small s a y hx.2
    exact ⟨t, ht, S.add_mem hx.1 (S.smul_mem _ hy'), h⟩

section fd

variable [FiniteDimensional ℝ E]

/-- The three parts into which a functional cuts an open cone. -/
lemma OpenCone.cut {C : Set E} (hC : OpenCone C) (a : E →ₗ[ℝ] ℝ) :
    OpenCone (C ∩ {x | a x < 0}) ∧ OpenCone (C ∩ {x | a x = 0}) ∧ OpenCone (C ∩ {x | 0 < a x}) ∧
      sgn (C ∩ {x | a x < 0}) + sgn (C ∩ {x | a x = 0}) + sgn (C ∩ {x | 0 < a x}) = sgn C := by
  have hpos : ∀ a : E →ₗ[ℝ] ℝ, OpenCone (C ∩ {x | 0 < a x}) := fun a =>
    { add := fun x hx y hy => ⟨hC.add x hx.1 y hy.1, by
        have h1 := hx.2; have h2 := hy.2
        simp only [Set.mem_ofPred_eq, map_add] at *; exact add_pos h1 h2⟩
      smul := fun x hx t ht => ⟨hC.smul x hx.1 t ht, by
        have h1 := hx.2
        simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul] at *; exact mul_pos ht h1⟩
      opn := fun x hx y hy => by
        obtain ⟨t, ht, h⟩ := hC.opn x hx.1 y (Submodule.span_mono Set.inter_subset_left hy)
        have h1 : 0 < a x := hx.2
        have hc : 0 < |a y| + 1 := by positivity
        have h4 : 0 < min 1 (a x / (t * (|a y| + 1))) := lt_min one_pos (by positivity)
        set m := min 1 (a x / (t * (|a y| + 1))) with hm
        have h5 : m ≤ 1 := min_le_left _ _
        have h6 : m * (t * (|a y| + 1)) ≤ a x := by
          rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
        refine ⟨m * t, by positivity, ?_, ?_⟩
        · rcases eq_or_lt_of_le h5 with h7 | h7
          · rw [h7, one_mul]; exact h
          · have h8 := hC.add _ (hC.smul x hx.1 (1 - m) (by linarith)) _ (hC.smul _ h m h4)
            convert h8 using 1; module
        · simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
          have h7 := neg_abs_le (a y)
          have h8 : 0 < m * t := by positivity
          nlinarith }
  have hneg : C ∩ {x | a x < 0} = C ∩ {x | 0 < (-a) x} := by ext x; simp
  have hzero : OpenCone (C ∩ {x | a x = 0}) :=
    { add := fun x hx y hy => ⟨hC.add x hx.1 y hy.1, by
        have h1 : a x = 0 := hx.2; have h2 : a y = 0 := hy.2
        simp [h1, h2]⟩
      smul := fun x hx t ht => ⟨hC.smul x hx.1 t ht, by
        have h1 : a x = 0 := hx.2
        simp [h1]⟩
      opn := fun x hx y hy => by
        obtain ⟨t, ht, h⟩ := hC.opn x hx.1 y (Submodule.span_mono Set.inter_subset_left hy)
        have h1 : a x = 0 := hx.2
        have h2 : a y = 0 := by
          have : Submodule.span ℝ (C ∩ {x | a x = 0}) ≤ LinearMap.ker a :=
            Submodule.span_le.2 fun z hz => hz.2
          exact this hy
        exact ⟨t, ht, h, by simp [h1, h2]⟩ }
  refine ⟨hneg ▸ hpos (-a), hzero, hpos a, ?_⟩
  -- the span does not change for a nonempty open part
  have hspan : ∀ a : E →ₗ[ℝ] ℝ, (C ∩ {x | 0 < a x}).Nonempty →
      Submodule.span ℝ (C ∩ {x | 0 < a x}) = Submodule.span ℝ C := by
    rintro a ⟨x, hx, hxa⟩
    refine le_antisymm (Submodule.span_mono Set.inter_subset_left) (Submodule.span_le.2 fun y hy => ?_)
    have hxa' : 0 < a x := hxa
    obtain ⟨t, ht, h1⟩ : ∃ t : ℝ, 0 < t ∧ 0 < a (t • x + y) := by
      refine ⟨(|a y| + 1) / a x, by positivity, ?_⟩
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hxa'.ne']
      have := neg_abs_le (a y); linarith
    have h2 : t • x + y ∈ C ∩ {x | 0 < a x} := ⟨hC.add _ (hC.smul x hx t ht) _ hy, h1⟩
    have h3 := Submodule.sub_mem _ (Submodule.subset_span h2)
      (Submodule.smul_mem _ t (Submodule.subset_span (show x ∈ C ∩ {x | 0 < a x} from ⟨hx, hxa⟩)))
    rwa [add_sub_cancel_left] at h3
  by_cases h : ∃ x ∈ C, a x ≠ 0
  · obtain ⟨x, hx, hxa⟩ := h
    by_cases h0 : (C ∩ {x | a x = 0}).Nonempty
    · obtain ⟨z, hz, hza⟩ := h0
      have hza' : a z = 0 := hza
      have hxs : x ∈ Submodule.span ℝ C := Submodule.subset_span hx
      obtain ⟨t, ht, h1⟩ := hC.opn z hz x hxs
      obtain ⟨t', ht', h1'⟩ := hC.opn z hz (-x) (Submodule.neg_mem _ hxs)
      have hp : (C ∩ {x | 0 < a x}).Nonempty := by
        rcases lt_or_gt_of_ne hxa with h2 | h2
        · exact ⟨_, h1', by simp only [Set.mem_ofPred_eq, map_add, map_smul, hza', map_neg, smul_eq_mul]; nlinarith⟩
        · exact ⟨_, h1, by simp only [Set.mem_ofPred_eq, map_add, map_smul, hza', smul_eq_mul]; nlinarith⟩
      have hn : (C ∩ {x | 0 < (-a) x}).Nonempty := by
        rcases lt_or_gt_of_ne hxa with h2 | h2
        · exact ⟨_, h1, by simp only [Set.mem_ofPred_eq, map_add, map_smul, hza', LinearMap.neg_apply, smul_eq_mul]; nlinarith⟩
        · exact ⟨_, h1', by simp only [Set.mem_ofPred_eq, map_add, map_smul, hza', map_neg, LinearMap.neg_apply, smul_eq_mul]; nlinarith⟩
      -- the span of the zero part has codimension one
      have hz0 : Submodule.span ℝ (C ∩ {x | a x = 0}) = Submodule.span ℝ C ⊓ LinearMap.ker a := by
        refine le_antisymm (Submodule.span_le.2 fun y hy => ⟨Submodule.subset_span hy.1, hy.2⟩) ?_
        rintro y ⟨hy, hya⟩
        have hya' : a y = 0 := hya
        obtain ⟨s, hs, h2⟩ := hC.opn z hz y hy
        have h3 := Submodule.sub_mem (Submodule.span ℝ (C ∩ {x | a x = 0})) (Submodule.subset_span
          (show z + s • y ∈ C ∩ {x | a x = 0} from ⟨h2, by simp [hza', hya']⟩))
          (Submodule.subset_span (show z ∈ C ∩ {x | a x = 0} from ⟨hz, hza⟩))
        rw [add_sub_cancel_left] at h3
        have h4 := Submodule.smul_mem _ s⁻¹ h3
        rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h4
      have hdim : finrank ℝ (Submodule.span ℝ C) = finrank ℝ (Submodule.span ℝ (C ∩ {x | a x = 0})) + 1 := by
        have h2 := LinearMap.finrank_range_add_finrank_ker (a.domRestrict (Submodule.span ℝ C))
        have h3 : LinearMap.range (a.domRestrict (Submodule.span ℝ C)) = ⊤ := by
          refine LinearMap.range_eq_top.2 (LinearMap.surjective fun h => hxa ?_)
          have := congrArg (fun f => f ⟨x, hxs⟩) h
          simpa using this
        have h4 : finrank ℝ (LinearMap.ker (a.domRestrict (Submodule.span ℝ C))) =
            finrank ℝ (Submodule.span ℝ (C ∩ {x | a x = 0})) := by
          have h5 : Submodule.map (Submodule.span ℝ C).subtype (LinearMap.ker (a.domRestrict (Submodule.span ℝ C))) =
              Submodule.span ℝ (C ∩ {x | a x = 0}) := by
            rw [hz0]; ext y
            simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
              Submodule.subtype_apply, Submodule.mem_inf]
            exact ⟨fun ⟨w, h, e⟩ => e ▸ ⟨w.2, h⟩, fun ⟨h, h'⟩ => ⟨⟨y, h⟩, h', rfl⟩⟩
          rw [← h5, Submodule.finrank_map_subtype_eq]
        rw [h3, finrank_top, finrank_self, h4] at h2
        omega
      rw [hneg, sgn, sgn, sgn, sgn, ite_eq_left hn, ite_eq_left ⟨z, hz, hza⟩, ite_eq_left hp, ite_eq_left ⟨x, hx⟩,
        hspan _ hn, hspan _ hp, hdim, pow_succ]
      ring
    · rw [Set.not_nonempty_iff_eq_empty.1 h0, sgn_empty, add_zero]
      have hconv : ∀ b : E →ₗ[ℝ] ℝ, C ∩ {x | b x = 0} = ∅ → 0 < b x → ∀ y ∈ C, 0 < b y := by
        intro b hb hbx y hy
        by_contra h1
        push Not at h1
        rcases eq_or_lt_of_le h1 with h1 | h1
        · exact Set.eq_empty_iff_forall_notMem.1 hb y ⟨hy, h1⟩
        · refine Set.eq_empty_iff_forall_notMem.1 hb ((-b y) • x + (b x) • y)
            ⟨hC.add _ (hC.smul x hx _ (by linarith)) _ (hC.smul y hy _ hbx), ?_⟩
          simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]; ring
      have h0' := Set.not_nonempty_iff_eq_empty.1 h0
      rcases lt_or_gt_of_ne hxa with h1 | h1
      · have h2 := hconv (-a) (by rw [← h0']; ext; simp) (by simpa using h1)
        have e1 : C ∩ {x | a x < 0} = C := Set.inter_eq_left.2 fun y hy => by simpa using h2 y hy
        have e2 : C ∩ {x | 0 < a x} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy => by
          have h3 := h2 y hy.1; have h4 : 0 < a y := hy.2
          rw [LinearMap.neg_apply] at h3; linarith
        rw [e1, e2, sgn_empty, add_zero]
      · have h2 := hconv a h0' h1
        have e1 : C ∩ {x | 0 < a x} = C := Set.inter_eq_left.2 fun y hy => h2 y hy
        have e2 : C ∩ {x | a x < 0} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy => by
          have h3 := h2 y hy.1; have h4 : a y < 0 := hy.2
          linarith
        rw [e1, e2, sgn_empty, zero_add]
  · push Not at h
    have e1 : C ∩ {x | a x = 0} = C := Set.inter_eq_left.2 fun y hy => h y hy
    have e2 : C ∩ {x | a x < 0} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy => by
      have h4 : a y < 0 := hy.2
      rw [h y hy.1] at h4; exact lt_irrefl _ h4
    have e3 : C ∩ {x | 0 < a x} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy => by
      have h4 : 0 < a y := hy.2
      rw [h y hy.1] at h4; exact lt_irrefl _ h4
    rw [e1, e2, e3, sgn_empty, zero_add, add_zero]

lemma OpenCone.chi_eq {C : Set E} (hC : OpenCone C) (A : List (E →ₗ[ℝ] ℝ)) : chi A C = sgn C := by
  induction A generalizing C with
  | nil => rfl
  | cons a A ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hC.cut a
    rw [chi, ih h1, ih h2, ih h3, h4]

end fd

end AugmentedChowSimplexMinimum
