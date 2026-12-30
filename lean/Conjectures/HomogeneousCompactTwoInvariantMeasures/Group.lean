import Conjectures.HomogeneousCompactTwoInvariantMeasures.Values
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Topology.Homeomorph.Defs

/-!
# The group `Lam`

`Lam` is the group `Λ` of Section 2 of the written proof. Its elements permute the cells of some
level `n`, preserve their types and do not change the coordinates after `n`. The file contains the
properties (Λ1), (Λ2), (Λ3) and Lemma 1(a).
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology

namespace HomogeneousCompactTwoInvariantMeasures

/-- `g` permutes the cells of level `n`, preserves their types and does not change the coordinates
after `n`. -/
def IsLevel (n : ℕ) (g : B ≃ₜ B) : Prop :=
  (∀ x y, y ∈ cell n x → g y ∈ cell n (g x)) ∧ (∀ x i, n < i → g x i = x i) ∧
    ∀ x, ty n (g x) = ty n x

lemma IsLevel.succ {n : ℕ} {g : B ≃ₜ B} (h : IsLevel n g) : IsLevel (n + 1) g := by
  refine ⟨fun x y hy i hi ↦ ?_, fun x i hi ↦ h.2.1 x i (by omega), fun x ↦ ?_⟩
  · rcases Nat.lt_or_ge n i with h1 | h1
    · rw [h.2.1 _ _ h1, h.2.1 _ _ h1, hy i hi]
    · exact h.1 x y (cell_anti n.le_succ x hy) i h1
  · rw [ty, ty, h.2.2, h.2.1 _ _ n.lt_succ_self]

lemma IsLevel.mono {m n : ℕ} (hmn : m ≤ n) {g : B ≃ₜ B} (h : IsLevel m g) : IsLevel n g := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact ih.succ

lemma IsLevel.mem_cell_iff {n : ℕ} {g : B ≃ₜ B} (h : IsLevel n g) {x y : B} :
    g y ∈ cell n (g x) ↔ y ∈ cell n x := by
  refine ⟨fun hy ↦ ?_, h.1 x y⟩
  have h1 : glue n x y ∈ cell n x := glue_mem_cell n x y
  have h2 : g (glue n x y) = g y := by
    funext i
    by_cases hi : i ≤ n
    · rw [h.1 _ _ h1 i hi, hy i hi]
    · rw [h.2.1 _ _ (not_le.1 hi), h.2.1 _ _ (not_le.1 hi), glue_of_lt (not_le.1 hi)]
  rwa [g.injective h2] at h1

/-- The group `Λ`. -/
def Lam : Subgroup (B ≃ₜ B) where
  carrier := {g | ∃ n, IsLevel n g}
  one_mem' := ⟨0, fun _ _ h ↦ h, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro g g' ⟨n, h⟩ ⟨n', h'⟩
    replace h := h.mono (le_max_left n n')
    replace h' := h'.mono (le_max_right n n')
    exact ⟨_, fun x y hy ↦ h.1 _ _ (h'.1 x y hy), fun x i hi ↦ (h.2.1 _ i hi).trans (h'.2.1 x i hi),
      fun x ↦ (h.2.2 _).trans (h'.2.2 x)⟩
  inv_mem' := by
    rintro g ⟨n, h⟩
    refine ⟨n, fun x y hy ↦ ?_, fun x i hi ↦ ?_, fun x ↦ ?_⟩
    · rw [← h.mem_cell_iff]
      simpa using hy
    · have := h.2.1 (g⁻¹ x) i hi
      simpa using this.symm
    · have := h.2.2 (g⁻¹ x)
      simpa using this.symm

/-- The points `x` and `y` lie in the same orbit of `Λ`. -/
def orb : Setoid B where
  r x y := ∃ g ∈ Lam, g x = y
  iseqv :=
    ⟨fun _ ↦ ⟨1, Lam.one_mem, rfl⟩,
      fun {x _} ⟨g, hg, h⟩ ↦ ⟨g⁻¹, Lam.inv_mem hg, by rw [← h]; exact g.symm_apply_apply x⟩,
      fun ⟨g, hg, h⟩ ⟨g', hg', h'⟩ ↦ ⟨g' * g, Lam.mul_mem hg' hg, by rw [← h', ← h]; rfl⟩⟩

lemma mk_orb {g : B ≃ₜ B} (hg : g ∈ Lam) (x : B) : Quotient.mk orb (g x) = Quotient.mk orb x :=
  Quotient.sound ⟨g⁻¹, Lam.inv_mem hg, g.symm_apply_apply x⟩

lemma mem_Lam {g : B ≃ₜ B} : g ∈ Lam ↔ ∃ n, IsLevel n g := Iff.rfl

/-- If a measure takes values on cells that depend only on the level and the type, then `Λ`
preserves it. -/
lemma map_eq_of_values {μ : Measure B} [IsFiniteMeasure μ] {c : ℕ → Bool → ℝ}
    (h : ∀ n x, μ.real (cell n x) = c n (ty n x)) {g : B ≃ₜ B} (hg : g ∈ Lam) : μ.map g = μ := by
  obtain ⟨n, hn⟩ := hg
  have := Measure.isFiniteMeasure_map μ g
  refine ext_of_cell n (c := c) (fun k hk x ↦ ?_) fun k _ x ↦ h k x
  have h1 := hn.mono hk
  rw [map_measureReal_apply g.continuous.measurable (isClopen_cell k x).isOpen.measurableSet]
  have h2 : g ⁻¹' cell k x = cell k (g.symm x) := by
    ext y
    rw [← h1.mem_cell_iff, g.apply_symm_apply, mem_preimage]
  rw [h2, h, ← h1.2.2, g.apply_symm_apply]

/-- Property (Λ1). -/
theorem map_m (t : Bool) {g : B ≃ₜ B} (hg : g ∈ Lam) : (m t).map g = m t :=
  map_eq_of_values (m_cell t) hg

/-- Two elements of `Λ` that agree at `x` agree on a neighbourhood of `x`. This is property (Λ2). -/
theorem eq_on_cell {g g' : B ≃ₜ B} (hg : g ∈ Lam) (hg' : g' ∈ Lam) {x : B} (h : g x = g' x) :
    ∃ n, ∀ y ∈ cell n x, g y = g' y := by
  obtain ⟨n, hn⟩ := hg
  obtain ⟨n', hn'⟩ := hg'
  replace hn := hn.mono (le_max_left n n')
  replace hn' := hn'.mono (le_max_right n n')
  refine ⟨max n n', fun y hy ↦ funext fun i ↦ ?_⟩
  by_cases hi : i ≤ max n n'
  · rw [hn.1 x y hy i hi, hn'.1 x y hy i hi, h]
  · rw [hn.2.1 y i (not_le.1 hi), hn'.2.1 y i (not_le.1 hi)]

instance : Countable Lam := by
  have h : ∀ n, {g | IsLevel n g}.Finite := by
    intro n
    refine Set.Finite.of_finite_image (f := fun g : B ≃ₜ B ↦ fun s : Rep n ↦ rp n (g s.1))
      (Set.toFinite _) ?_
    intro g hg g' hg' h
    refine Homeomorph.ext fun x ↦ funext fun i ↦ ?_
    by_cases hi : i ≤ n
    · have h1 := rp_eq_rp_iff.1 (congrFun h (rp n x)) i hi
      rwa [← hg.1 _ _ (rp_mem_cell n x) i hi, ← hg'.1 _ _ (rp_mem_cell n x) i hi]
    · rw [hg.2.1 _ _ (not_le.1 hi), hg'.2.1 _ _ (not_le.1 hi)]
  have h2 : (Lam : Set (B ≃ₜ B)) = ⋃ n, {g | IsLevel n g} := by
    ext g
    simp [mem_Lam]
  have h3 : (Lam : Set (B ≃ₜ B)).Countable := by
    rw [h2]
    exact countable_iUnion fun n ↦ (h n).countable
  exact h3.to_subtype

/-- A function on `B` that is constant on the cells of level `n` is continuous. -/
lemma continuous_of_cell {Z : Type*} [TopologicalSpace Z] (n : ℕ) {f : B → Z}
    (h : ∀ x y, y ∈ cell n x → f y = f x) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  refine (continuousAt_const (y := f x)).congr ?_
  filter_upwards [cell_mem_nhds n x] with y hy
  exact (h x y hy).symm

/-- The map of `B` defined by a map of the representatives of the cells of level `n`. -/
def permFun (n : ℕ) (σ : Rep n → Rep n) (x : B) : B := glue n (σ (rp n x)).1 x

lemma permFun_mem_cell (n : ℕ) (σ : Rep n → Rep n) (x : B) :
    permFun n σ x ∈ cell n (σ (rp n x)).1 := glue_mem_cell _ _ _

lemma continuous_permFun (n : ℕ) (σ : Rep n → Rep n) : Continuous (permFun n σ) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ≤ n
  · refine continuous_of_cell n fun x y hy ↦ ?_
    rw [permFun_mem_cell n σ x i hi, permFun_mem_cell n σ y i hi, rp_eq_rp_iff.2 hy]
  · have : (fun x ↦ permFun n σ x i) = fun x ↦ x i := funext fun x ↦ glue_of_lt (not_le.1 hi) _ _
    rw [this]
    exact continuous_apply i

lemma permFun_permFun {n : ℕ} {σ τ : Rep n → Rep n} (h : ∀ s, σ (τ s) = s) (x : B) :
    permFun n σ (permFun n τ x) = x := by
  have h1 : rp n (permFun n τ x) = τ (rp n x) := rp_eq_iff.2 (permFun_mem_cell n τ x)
  funext i
  by_cases hi : i ≤ n
  · rw [permFun_mem_cell n σ _ i hi, h1, h, rp_mem_cell n x i hi]
  · rw [permFun, glue_of_lt (not_le.1 hi), permFun, glue_of_lt (not_le.1 hi)]

/-- Every permutation of the cells of level `n` that preserves the types defines an element of
`Λ`. -/
lemma exists_of_perm (n : ℕ) (σ : Equiv.Perm (Rep n)) (hσ : ∀ s, ty n (σ s).1 = ty n s.1) :
    ∃ g ∈ Lam, ∀ x, g x ∈ cell n (σ (rp n x)).1 := by
  let g : B ≃ₜ B :=
    { toFun := permFun n σ
      invFun := permFun n σ.symm
      left_inv := permFun_permFun σ.symm_apply_apply
      right_inv := permFun_permFun σ.apply_symm_apply
      continuous_toFun := continuous_permFun n σ
      continuous_invFun := continuous_permFun n σ.symm }
  refine ⟨g, ⟨n, fun x y hy ↦ ?_, fun x i hi ↦ glue_of_lt hi _ _, fun x ↦ ?_⟩, permFun_mem_cell n σ⟩
  · change permFun n σ y ∈ cell n (permFun n σ x)
    rw [cell_eq_of_mem (permFun_mem_cell n σ x), ← rp_eq_rp_iff.2 hy]
    exact permFun_mem_cell n σ y
  · change ty n (permFun n σ x) = _
    rw [ty_eq_of_mem (permFun_mem_cell n σ x), hσ, ty_eq_of_mem (rp_mem_cell n x)]

/-- **Lemma 1(a).** Clopen sets with the same values are exchanged by an element of `Λ`. -/
theorem exists_mem_Lam {U V : Set B} (hU : IsClopen U) (hV : IsClopen V) (h : v U = v V) :
    ∃ g ∈ Lam, ∀ x, g x ∈ V ↔ x ∈ U := by
  classical
  obtain ⟨n₁, h1⟩ := exists_sat hU
  obtain ⟨n₂, h2⟩ := exists_sat hV
  set n := max n₁ n₂
  replace h1 : Sat n U := h1.mono (le_max_left n₁ n₂)
  replace h2 : Sat n V := h2.mono (le_max_right n₁ n₂)
  have h3 : ∀ t, cnt n U t = cnt n V t := fun t ↦ by
    have := congrFun ((isVal_cnt h1).unique (h ▸ isVal_cnt h2)) t
    exact_mod_cast this
  have h4 : ∀ t, ∃ σ : Equiv.Perm {s : Rep n // ty n s.1 = t},
      ∀ s, (σ s).1.1 ∈ V ↔ s.1.1 ∈ U := by
    intro t
    have h5 : ∀ W : Set B, Fintype.card {s : {s : Rep n // ty n s.1 = t} // s.1.1 ∈ W} =
        cnt n W t := by
      intro W
      rw [cnt, ← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun s ↦ ⟨s.1.1, s.2, s.1.2⟩
          invFun := fun s ↦ ⟨⟨s.1, s.2.2⟩, s.2.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    let q := Fintype.equivOfCardEq ((h5 U).trans ((h3 t).trans (h5 V).symm))
    refine ⟨q.extendSubtype, fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ q.extendSubtype_mem s hs⟩⟩
    by_contra hs'
    exact q.extendSubtype_not_mem s hs' hs
  choose σ hσ using h4
  let q := Equiv.sigmaFiberEquiv fun s : Rep n ↦ ty n s.1
  let τ : Equiv.Perm (Rep n) := q.symm.trans ((Equiv.sigmaCongrRight σ).trans q)
  have hτ : ∀ s, τ s = (σ (ty n s.1) ⟨s, rfl⟩).1 := fun s ↦ rfl
  obtain ⟨g, hg, hg'⟩ := exists_of_perm n τ fun s ↦ by
    rw [hτ]
    exact (σ (ty n s.1) ⟨s, rfl⟩).2
  refine ⟨g, hg, fun x ↦ ?_⟩
  rw [h2.mem_iff (hg' x), hτ, hσ, h1.mem_iff (rp_mem_cell n x)]

/-- Cells of the same level and type are exchanged by an element of `Λ`. -/
lemma exists_map_cell {n : ℕ} {x y : B} (h : ty n x = ty n y) :
    ∃ g ∈ Lam, ∀ z, g z ∈ cell n y ↔ z ∈ cell n x :=
  exists_mem_Lam (isClopen_cell n x) (isClopen_cell n y) (funext fun t ↦ by
    rw [v, v, m_cell, m_cell, h])

/-- Every cell of level `n` contains cells of level `n + 1` of both types. -/
lemma exists_subcell (n : ℕ) (y : B) (s : Bool) : ∃ z ∈ cell n y, ty (n + 1) z = s := by
  have h1 : ∀ j, Function.update y (n + 1) j ∈ cell n y := fun j i hi ↦
    Function.update_of_ne (by omega) _ _
  have h2 : ∀ j, ty (n + 1) (Function.update y (n + 1) j) = xor (ty n y) (decide (j = 0)) := by
    intro j
    rw [ty, ty_eq_of_mem (h1 j), Function.update_self]
  obtain ⟨j, hj⟩ : ∃ j : Fin (width (n + 1)), j ≠ 0 :=
    ⟨⟨1, by have := four_le_K n; simp only [width]; omega⟩, fun h ↦ by
      simpa using congrArg Fin.val h⟩
  by_cases h4 : ty n y = s
  · refine ⟨_, h1 j, ?_⟩
    rw [h2, h4, decide_eq_false hj, Bool.xor_false]
  · refine ⟨_, h1 0, ?_⟩
    rw [h2]
    revert h4
    cases ty n y <;> cases s <;> simp

/-- Property (Λ3): all orbits are dense. -/
theorem exists_mem_cell (x y : B) (n : ℕ) : ∃ g ∈ Lam, g x ∈ cell n y := by
  obtain ⟨z, hz, hz'⟩ := exists_subcell n y (ty (n + 1) x)
  obtain ⟨g, hg, h1⟩ := exists_map_cell hz'.symm
  refine ⟨g, hg, ?_⟩
  rw [← cell_eq_of_mem hz]
  exact cell_anti n.le_succ z ((h1 x).2 (mem_cell_self _ _))

end HomogeneousCompactTwoInvariantMeasures
