/-
Illumination of the product of a convex body with planar bodies, after
`results/illumination-smooth-planar-products/PROOF.md`.
-/
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Lagrange

namespace IlluminationPlanar

open Finset Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A convex body: compact, convex, with nonempty interior. -/
structure Body (K : Set E) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  solid : (interior K).Nonempty

/-- The direction `v` illuminates the point `x`. -/
def Lights (K : Set E) (x v : E) : Prop := ∃ t > (0 : ℝ), x + t • v ∈ interior K

/-- The directions `D` illuminate every boundary point of `K`. -/
def Illuminates (K : Set E) (D : Finset E) : Prop := ∀ x ∈ frontier K, ∃ v ∈ D, Lights K x v

/-- Every nonzero functional has a boundary maximum, and only directions on which it is
negative illuminate that point. -/
theorem exists_support {K : Set E} (hK : Body K) (f : E →L[ℝ] ℝ) (hf : f ≠ 0) :
    ∃ x ∈ frontier K, ∀ v, Lights K x v → f v < 0 := by
  obtain ⟨x, xK, max⟩ := hK.compact.exists_isMaxOn (hK.solid.mono interior_subset)
    f.continuous.continuousOn
  have inner : ∀ y ∈ interior K, f y < f x := by
    intro y hy
    refine lt_of_le_of_ne (max (interior_subset hy)) fun e => hf ?_
    have loc : IsLocalMax f y := by
      filter_upwards [isOpen_interior.mem_nhds hy] with z hz
      rw [e]
      exact max (interior_subset hz)
    exact loc.hasFDerivAt_eq_zero f.hasFDerivAt
  refine ⟨x, ?_, fun v ⟨t, tpos, h⟩ => ?_⟩
  · rw [hK.compact.isClosed.frontier_eq]
    exact ⟨xK, fun h => lt_irrefl _ (inner x h)⟩
  · have := inner _ h
    rw [map_add, map_smul, smul_eq_mul] at this
    exact neg_of_mul_neg_right (by linarith) tpos.le

/-- A direction on which every supporting functional at `x` is negative illuminates `x`. -/
theorem lights_of_support {K : Set E} (hK : Body K) {x v : E} (hx : x ∈ frontier K)
    (h : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → (∀ y ∈ K, f y ≤ f x) → f v < 0) : Lights K x v := by
  by_contra no
  set ray := (fun t : ℝ => x + t • v) '' Set.Ici 0 with hray
  have cray : Convex ℝ ray := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a b ha hb ab
    refine ⟨a * s + b * t, add_nonneg (mul_nonneg ha hs) (mul_nonneg hb ht), ?_⟩
    calc x + (a * s + b * t) • v = (a + b) • x + (a * s + b * t) • v := by rw [ab, one_smul]
      _ = a • (x + s • v) + b • (x + t • v) := by module
  have xK : x ∈ K := hK.compact.isClosed.frontier_subset hx
  have dis : Disjoint (interior K) ray := by
    refine Set.disjoint_left.2 fun y hy ⟨t, ht, e⟩ => ?_
    rcases (Set.mem_Ici.1 ht).lt_or_eq with p | p
    · exact no ⟨t, p, by rwa [← e] at hy⟩
    · rw [← p] at e
      simp only [zero_smul, add_zero] at e
      rw [hK.compact.isClosed.frontier_eq] at hx
      exact hx.2 (e ▸ hy)
  obtain ⟨f, s, low, high⟩ :=
    geometric_hahn_banach_open hK.convex.interior isOpen_interior cray dis
  have xray : x ∈ ray := ⟨0, Set.self_mem_Ici, by simp⟩
  have top : ∀ y ∈ K, f y ≤ s := by
    intro y hy
    have : K ⊆ closure (interior K) := by
      rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.solid]
      exact subset_closure
    exact closure_minimal (fun z hz => (low z hz).le)
      (isClosed_le f.continuous continuous_const) (this hy)
  have fx : f x = s := le_antisymm (top x xK) (high x xray)
  have f0 : f ≠ 0 := by
    intro z
    obtain ⟨y, hy⟩ := hK.solid
    have a := low y hy
    have b := high x xray
    simp [z] at a b
    linarith
  have neg := h f f0 fun y hy => fx ▸ top y hy
  have := high (x + (1 : ℝ) • v) ⟨1, Set.mem_Ici.2 zero_le_one, rfl⟩
  rw [map_add, map_smul, one_smul, fx] at this
  linarith

/-! ### Lower bounds -/

theorem lights_prod {A : Set E} {B : Set F} {a : E} {b : F} {v : E × F}
    (h : Lights (A ×ˢ B) (a, b) v) : Lights A a v.1 ∧ Lights B b v.2 := by
  obtain ⟨t, tpos, h⟩ := h
  rw [interior_prod_eq] at h
  exact ⟨⟨t, tpos, h.1⟩, t, tpos, h.2⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem mem_frontier_prod {A : Set E} {B : Set F} (hA : IsCompact A) (hB : IsCompact B) {a : E}
    {b : F} (ha : a ∈ A) (hb : b ∈ B) (h : a ∈ frontier A ∨ b ∈ frontier B) :
    (a, b) ∈ frontier (A ×ˢ B) := by
  rw [(hA.isClosed.prod hB.isClosed).frontier_eq]
  refine ⟨⟨ha, hb⟩, fun c => ?_⟩
  rw [interior_prod_eq] at c
  rcases h with h | h
  · rw [hA.isClosed.frontier_eq] at h
    exact h.2 c.1
  · rw [hB.isClosed.frontier_eq] at h
    exact h.2 c.2

/-- A functional vanishing on fewer vectors than the dimension. -/
theorem exists_vanishing [FiniteDimensional ℝ E] (S : Finset E) (h : S.card < finrank ℝ E) :
    ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∀ v ∈ S, f v = 0 := by
  have lt : Submodule.span ℝ (S : Set E) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun e => ?_
    have := finrank_span_finset_le_card (R := ℝ) S
    rw [Set.finrank, e, finrank_top] at this
    omega
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  refine ⟨f.toContinuousLinearMap, fun c => f0 ?_, fun v hv => ?_⟩
  · ext x
    exact DFunLike.congr_fun c x
  · exact hf (Submodule.subset_span hv)

/-- Illuminating a body needs more directions than its dimension. -/
theorem finrank_lt_card [FiniteDimensional ℝ E] {K : Set E} (hK : Body K) {D : Finset E}
    (h : Illuminates K D) (d : 0 < finrank ℝ E) : finrank ℝ E < D.card := by
  classical
  by_contra c
  -- a functional nonnegative on the whole list
  have : ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∀ v ∈ D, 0 ≤ f v := by
    rcases D.eq_empty_or_nonempty with e | ⟨w, hw⟩
    · obtain ⟨f, f0, -⟩ := exists_vanishing (∅ : Finset E) (by simpa using d)
      exact ⟨f, f0, by simp [e]⟩
    obtain ⟨f, f0, hf⟩ := exists_vanishing (D.erase w) (by
      rw [card_erase_of_mem hw]
      have := card_pos.2 ⟨w, hw⟩
      omega)
    rcases le_total 0 (f w) with s | s
    · refine ⟨f, f0, fun v hv => ?_⟩
      by_cases e : v = w
      · rw [e]; exact s
      · rw [hf v (mem_erase.2 ⟨e, hv⟩)]
    · refine ⟨-f, neg_ne_zero.2 f0, fun v hv => ?_⟩
      by_cases e : v = w
      · rw [e]; simpa using s
      · simp [hf v (mem_erase.2 ⟨e, hv⟩)]
  obtain ⟨f, f0, pos⟩ := this
  obtain ⟨x, hx, neg⟩ := exists_support hK f f0
  obtain ⟨v, hv, l⟩ := h x hx
  exact absurd (neg v l) (not_lt.2 (pos v hv))

/-- **Antipodal slicing.** If every illumination of `B` needs `m` directions, then every
illumination of `A × B` needs `2 m + dim A - 1`. -/
theorem card_prod_ge [FiniteDimensional ℝ E] {A : Set E} {B : Set F} (hA : Body A)
    (hB : Body B) (d : 0 < finrank ℝ E) {m : ℕ} (hm : ∀ C : Finset F, Illuminates B C → m ≤ C.card)
    (D : Finset (E × F)) (h : Illuminates (A ×ˢ B) D) (size : finrank ℝ E - 1 ≤ D.card) :
    2 * m + (finrank ℝ E - 1) ≤ D.card := by
  classical
  obtain ⟨S, SD, Sc⟩ := exists_subset_card_eq size
  obtain ⟨f, f0, hf⟩ := exists_vanishing (S.image Prod.fst)
    (lt_of_le_of_lt card_image_le (by omega))
  have side : ∀ g : E →L[ℝ] ℝ, g ≠ 0 → m ≤ (D.filter fun v => g v.1 < 0).card := by
    intro g g0
    obtain ⟨a, ha, neg⟩ := exists_support hA g g0
    refine (hm ((D.filter fun v => g v.1 < 0).image Prod.snd) fun b hb => ?_).trans card_image_le
    have mem := mem_frontier_prod hA.compact hB.compact (hA.compact.isClosed.frontier_subset ha)
      (hB.compact.isClosed.frontier_subset hb) (.inl ha)
    obtain ⟨v, vD, l⟩ := h _ mem
    obtain ⟨la, lb⟩ := lights_prod l
    exact ⟨v.2, mem_image_of_mem _ (mem_filter.2 ⟨vD, neg _ la⟩), lb⟩
  have one := side f f0
  have two := side (-f) (neg_ne_zero.2 f0)
  have dis : Disjoint (D.filter fun v => f v.1 < 0) (D.filter fun v => (-f) v.1 < 0) := by
    refine disjoint_filter.2 fun v _ a b => ?_
    have : -f v.1 < 0 := b
    linarith
  have disS : Disjoint ((D.filter fun v => f v.1 < 0) ∪ (D.filter fun v => (-f) v.1 < 0)) S := by
    refine disjoint_right.2 fun v hv c => ?_
    have z := hf v.1 (mem_image_of_mem _ hv)
    rcases mem_union.1 c with c | c
    · exact (mem_filter.1 c).2.ne z
    · have : -f v.1 < 0 := (mem_filter.1 c).2
      rw [z, neg_zero] at this
      exact lt_irrefl _ this
  have := card_le_card (union_subset (union_subset (filter_subset (fun v => f v.1 < 0) D)
    (filter_subset (fun v => (-f) v.1 < 0) D)) SD)
  rw [card_union_of_disjoint disS, card_union_of_disjoint dis] at this
  omega

/-! ### The parity obstruction -/

/-- `d + 1` vectors in dimension `d` meeting every open half-space have a strictly positive
dependence, and the first `d` of them are a basis. -/
theorem positive_relation [FiniteDimensional ℝ E] {d : ℕ} (hd : finrank ℝ E = d)
    (w : Fin (d + 1) → E) (span : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∃ i, f (w i) < 0) :
    ∃ c : Fin (d + 1) → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • w i = 0 ∧
      LinearIndependent ℝ (fun i : Fin d => w i.castSucc) := by
  classical
  have nonneg_zero : ∀ f : E →L[ℝ] ℝ, (∀ i, 0 ≤ f (w i)) → f = 0 := by
    intro f h
    by_contra f0
    obtain ⟨i, hi⟩ := span f f0
    exact absurd hi (not_lt.2 (h i))
  have erase2 : ∀ p q : Fin (d + 1), p ≠ q → ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧
      ∀ i, i ≠ p → i ≠ q → f (w i) = 0 := by
    intro p q pq
    have card : (((univ : Finset (Fin (d + 1))).erase p).erase q).card < d := by
      rw [card_erase_of_mem (mem_erase.2 ⟨pq.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      have := Fin.val_ne_of_ne pq
      omega
    obtain ⟨f, f0, hf⟩ := exists_vanishing ((((univ : Finset (Fin (d + 1))).erase p).erase q).image
      w)
      (lt_of_le_of_lt card_image_le (hd ▸ card))
    exact ⟨f, f0, fun i ip iq =>
      hf _ (mem_image_of_mem _ (mem_erase.2 ⟨iq, mem_erase.2 ⟨ip, mem_univ _⟩⟩))⟩
  have relf : ∀ (c : Fin (d + 1) → ℝ), ∑ i, c i • w i = 0 → ∀ f : E →L[ℝ] ℝ,
      ∑ i, c i * f (w i) = 0 := by
    intro c rel f
    have := congrArg f rel
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using this
  -- in a nontrivial relation every coefficient is nonzero
  have full : ∀ c : Fin (d + 1) → ℝ, ∑ i, c i • w i = 0 → (∃ i, c i ≠ 0) → ∀ p, c p ≠ 0 := by
    rintro c rel ⟨k, ck⟩ p cp
    have pk : p ≠ k := fun e => ck (e ▸ cp)
    obtain ⟨f, f0, hf⟩ := erase2 p k pk
    have fk : f (w k) = 0 := by
      have h := relf c rel f
      rw [sum_eq_single k (fun i _ ik => ?_) (by simp)] at h
      · exact (mul_eq_zero.1 h).resolve_left ck
      by_cases ip : i = p
      · rw [ip, cp, zero_mul]
      · rw [hf i ip ik, mul_zero]
    have others : ∀ i, i ≠ p → f (w i) = 0 := fun i ip => by
      by_cases ik : i = k
      · rw [ik, fk]
      · exact hf i ip ik
    rcases le_total 0 (f (w p)) with h | h
    · refine f0 (nonneg_zero f fun i => ?_)
      by_cases ip : i = p
      · rwa [ip]
      · rw [others i ip]
    · refine neg_ne_zero.2 f0 (nonneg_zero (-f) fun i => ?_)
      by_cases ip : i = p
      · rw [ip]
        simpa using h
      · simp [others i ip]
  obtain ⟨c, rel, ne⟩ : ∃ c : Fin (d + 1) → ℝ, ∑ i, c i • w i = 0 ∧ ∃ i, c i ≠ 0 := by
    refine Fintype.not_linearIndependent_iff.1 fun li => ?_
    have := li.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  have nz := full c rel ne
  have same : ∀ p q, 0 < c p → ¬c q < 0 := by
    intro p q cp cq
    have pq : p ≠ q := fun e => by
      rw [e] at cp
      exact lt_asymm cp cq
    obtain ⟨f, f0, hf⟩ := erase2 p q pq
    have two : c p * f (w p) + c q * f (w q) = 0 := by
      rw [← relf c rel f, ← sum_subset (subset_univ {p, q}), sum_pair pq]
      intro i _ hi
      rw [mem_insert, mem_singleton, not_or] at hi
      rw [hf i hi.1 hi.2, mul_zero]
    have key : ∀ g : E →L[ℝ] ℝ, (∀ i, i ≠ p → i ≠ q → g (w i) = 0) →
        c p * g (w p) + c q * g (w q) = 0 → 0 < g (w q) → g = 0 := by
      intro g hg t gq
      refine nonneg_zero g fun i => ?_
      by_cases ip : i = p
      · rw [ip]
        have : 0 < c p * g (w p) := by
          have := mul_neg_of_neg_of_pos cq gq
          linarith
        exact (pos_of_mul_pos_right this cp.le).le
      by_cases iq : i = q
      · rw [iq]
        exact gq.le
      · rw [hg i ip iq]
    rcases lt_trichotomy (f (w q)) 0 with h | h | h
    · refine neg_ne_zero.2 f0 (key (-f) (fun i a b => by simp [hf i a b]) ?_ (by simpa using h))
      simp only [neg_apply]
      linarith
    · refine f0 (nonneg_zero f fun i => ?_)
      have wp : f (w p) = 0 := by
        rw [h, mul_zero, add_zero] at two
        exact (mul_eq_zero.1 two).resolve_left cp.ne'
      by_cases ip : i = p
      · rw [ip, wp]
      by_cases iq : i = q
      · rw [iq, h]
      · rw [hf i ip iq]
    · exact f0 (key f hf two h)
  have li : LinearIndependent ℝ (fun i : Fin d => w i.castSucc) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    by_contra gi
    refine full (Fin.snoc g 0) ?_ ⟨i.castSucc, by simpa using gi⟩ (Fin.last d) (by simp)
    rw [Fin.sum_univ_castSucc]
    simpa using hg
  rcases lt_or_gt_of_ne (nz 0) with h | h
  · refine ⟨-c, fun i => ?_, by simpa [sum_neg_distrib] using rel, li⟩
    rcases lt_or_gt_of_ne (nz i) with a | a
    · simpa using a
    · exact absurd h (same i 0 a)
  · refine ⟨c, fun i => ?_, rel, li⟩
    rcases lt_or_gt_of_ne (nz i) with a | a
    · exact absurd a (same 0 i h)
    · exact a

/-- Moving the window of a positive dependence multiplies its determinant by a positive number
times `(-1) ^ d`. -/
theorem det_shift [FiniteDimensional ℝ E] {d : ℕ} (d0 : 0 < d) (b : Basis (Fin d) ℝ E)
    (w : Fin (d + 1) → E) (c : Fin (d + 1) → ℝ) (pos : ∀ i, 0 < c i)
    (rel : ∑ i, c i • w i = 0) :
    b.det (fun i => w i.succ) = (-1) ^ d * (c 0 / c (Fin.last d)) *
      b.det fun i => w i.castSucc := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  set u : Fin (n + 1) → E := fun i => w i.castSucc with hu
  set t := c 0 / c (Fin.last (n + 1)) with ht
  have last : w (Fin.last (n + 1))
      = ∑ i : Fin (n + 1), (-(c i.castSucc / c (Fin.last (n + 1)))) • u i := by
    have h := rel
    rw [Fin.sum_univ_castSucc, add_comm, add_eq_zero_iff_eq_neg] at h
    have := congrArg (fun x => (c (Fin.last (n + 1)))⁻¹ • x) h
    simp only [smul_neg, smul_sum, smul_smul, inv_mul_cancel₀ (pos _).ne', one_smul] at this
    rw [this, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [neg_smul, hu, div_eq_inv_mul]
  have shifted : (fun i : Fin (n + 1) => w i.succ)
      = Function.update (u ∘ finRotate (n + 1)) (Fin.last n) (w (Fin.last (n + 1))) := by
    funext i
    by_cases e : i = Fin.last n
    · rw [e, Function.update_self, Fin.succ_last]
    · rw [Function.update_of_ne e, Function.comp_apply, hu]
      dsimp only
      congr 1
      ext
      rw [Fin.val_succ, Fin.val_castSucc, coe_finRotate_of_ne_last e]
  have only : ∀ i : Fin (n + 1),
      b.det (Function.update (u ∘ finRotate (n + 1)) (Fin.last n) (u i))
        = if i = 0 then b.det (u ∘ finRotate (n + 1)) else 0 := by
    intro i
    split_ifs with h
    · rw [h, show u 0 = (u ∘ finRotate (n + 1)) (Fin.last n) by simp, Function.update_eq_self]
    · obtain ⟨j, hj⟩ : ∃ j, finRotate (n + 1) j = i := (finRotate (n + 1)).surjective i
      have jl : j ≠ Fin.last n := fun e => h (by rw [← hj, e, finRotate_last])
      refine b.det.map_eq_zero_of_eq _ (i := j) (j := Fin.last n) ?_ jl
      rw [Function.update_of_ne jl, Function.update_self, Function.comp_apply, hj]
  rw [shifted, last, b.det.map_update_sum]
  simp only [b.det.map_update_smul, only, smul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ite_true]
  rw [b.det.map_perm, sign_finRotate, Fin.castSucc_zero, ← ht]
  simp only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [show n + 1 - 1 = n by omega, pow_succ]
  ring

/-- The cross product in the coordinates of a basis of the plane. -/
def cross (b : Basis (Fin 2) ℝ F) (v w : F) : ℝ := b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0

/-- The angle of a planar vector. -/
noncomputable def angle (b : Basis (Fin 2) ℝ F) (v : F) : ℝ :=
  Complex.arg ⟨b.repr v 0, b.repr v 1⟩

/-- The length in coordinates. -/
noncomputable def radius (b : Basis (Fin 2) ℝ F) (v : F) : ℝ :=
  ‖(⟨b.repr v 0, b.repr v 1⟩ : ℂ)‖

theorem cross_eq_sin (b : Basis (Fin 2) ℝ F) (v w : F) :
    cross b v w = radius b v * radius b w * Real.sin (angle b w - angle b v) := by
  have x : ∀ u : F, b.repr u 0 = radius b u * Real.cos (angle b u) := fun u =>
    (Complex.norm_mul_cos_arg ⟨b.repr u 0, b.repr u 1⟩).symm
  have y : ∀ u : F, b.repr u 1 = radius b u * Real.sin (angle b u) := fun u =>
    (Complex.norm_mul_sin_arg ⟨b.repr u 0, b.repr u 1⟩).symm
  rw [cross, x v, x w, y v, y w, Real.sin_sub]
  ring

/-- The functional `cross b v`. -/
noncomputable def crossL [FiniteDimensional ℝ F] (b : Basis (Fin 2) ℝ F) (v : F) : F →L[ℝ] ℝ :=
  (b.repr v 0 • b.coord 1 - b.repr v 1 • b.coord 0).toContinuousLinearMap

theorem crossL_apply [FiniteDimensional ℝ F] (b : Basis (Fin 2) ℝ F) (v w : F) :
    crossL b v w = cross b v w := by
  simp [crossL, cross]

theorem crossL_ne [FiniteDimensional ℝ F] (b : Basis (Fin 2) ℝ F) {v : F} (hv : v ≠ 0) :
    crossL b v ≠ 0 := by
  intro h
  apply hv
  refine b.ext_elem fun i => ?_
  have h0 := DFunLike.congr_fun h (b 0)
  have h1 := DFunLike.congr_fun h (b 1)
  simp [crossL_apply, cross] at h0 h1
  rw [map_zero, Finsupp.zero_apply]
  fin_cases i
  exacts [h1, h0]

/-- **The parity obstruction.** Suppose every block of `d + 1` cyclically consecutive vectors of
an odd cycle meets every open half-space. Then `d` is even. -/
theorem even_of_windows [FiniteDimensional ℝ E] {d N : ℕ} (d0 : 0 < d) (hd : finrank ℝ E = d)
    [NeZero N] (odd : Odd N) (u : ZMod N → E)
    (span : ∀ p : ZMod N, ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∃ i : Fin (d + 1), f (u (p + i.val)) < 0) :
    Even d := by
  by_contra dodd
  rw [Nat.not_even_iff_odd] at dodd
  let b : Basis (Fin d) ℝ E := Module.finBasisOfFinrankEq ℝ E hd
  set D : ZMod N → ℝ := fun p => b.det fun i : Fin d => u (p + i.val) with hD
  have step : ∀ p, D p ≠ 0 ∧ ∃ t > 0, D (p + 1) = -t * D p := by
    intro p
    obtain ⟨c, cpos, rel, li⟩ := positive_relation hd (fun i : Fin (d + 1) => u (p + i.val))
      (span p)
    have Dne : D p ≠ 0 := by
      have top := li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hd])
      have := (b.is_basis_iff_det.1 ⟨li, top⟩).ne_zero
      simpa [hD] using this
    refine ⟨Dne, c 0 / c (Fin.last d), div_pos (cpos _) (cpos _), ?_⟩
    have h := det_shift d0 b (fun i : Fin (d + 1) => u (p + i.val)) c cpos rel
    rw [dodd.neg_one_pow, neg_one_mul] at h
    have e : D (p + 1) = b.det fun i : Fin d => u (p + (i.succ.val : ℕ)) := by
      simp only [hD]
      congr 1
      funext i
      rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    rw [e, h]
    simp only [hD, Fin.val_castSucc]
  have iter : ∀ n : ℕ, ∃ t > 0, D (0 + n) = (-1) ^ n * t * D 0 := by
    intro n
    induction n with
    | zero => exact ⟨1, one_pos, by simp⟩
    | succ n ih =>
      obtain ⟨t, tpos, h⟩ := ih
      obtain ⟨-, s, spos, h'⟩ := step (0 + n)
      refine ⟨s * t, mul_pos spos tpos, ?_⟩
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, h', h, pow_succ]
      ring
  obtain ⟨t, tpos, h⟩ := iter N
  rw [ZMod.natCast_self, add_zero, odd.neg_one_pow] at h
  have : (1 + t) * D 0 = 0 := by linarith
  exact (step 0).1 ((mul_eq_zero.1 this).resolve_left (by positivity))


/-! ### The product with one planar factor -/

/-- A list on which every nonzero functional is somewhere negative is longer than the
dimension. -/
theorem finrank_lt_card_of_spans [FiniteDimensional ℝ E] {ι : Type*} (S : Finset ι) (w : ι → E)
    (h : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∃ i ∈ S, f (w i) < 0) (d : 0 < finrank ℝ E) :
    finrank ℝ E < S.card := by
  classical
  by_contra c
  have : ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∀ i ∈ S, 0 ≤ f (w i) := by
    rcases S.eq_empty_or_nonempty with e | ⟨a, ha⟩
    · obtain ⟨f, f0, -⟩ := exists_vanishing (∅ : Finset E) (by simpa using d)
      exact ⟨f, f0, by simp [e]⟩
    obtain ⟨f, f0, hf⟩ := exists_vanishing ((S.erase a).image w) (by
      refine lt_of_le_of_lt card_image_le ?_
      rw [card_erase_of_mem ha]
      have := card_pos.2 ⟨a, ha⟩
      omega)
    have z : ∀ i ∈ S, i ≠ a → f (w i) = 0 := fun i hi e =>
      hf _ (mem_image_of_mem _ (mem_erase.2 ⟨e, hi⟩))
    rcases le_total 0 (f (w a)) with s | s
    · refine ⟨f, f0, fun i hi => ?_⟩
      by_cases e : i = a
      · rw [e]; exact s
      · rw [z i hi e]
    · refine ⟨-f, neg_ne_zero.2 f0, fun i hi => ?_⟩
      by_cases e : i = a
      · rw [e]; simpa using s
      · simp [z i hi e]
  obtain ⟨f, f0, pos⟩ := this
  obtain ⟨i, hi, neg⟩ := h f f0
  exact absurd neg (not_lt.2 (pos i hi))

/-- Every pair of nonzero functionals is simultaneously negative on some direction. -/
theorem both_negative {A : Set E} {B : Set F} (hA : Body A) (hB : Body B) {D : Finset (E × F)}
    (h : Illuminates (A ×ˢ B) D) {f : E →L[ℝ] ℝ} (f0 : f ≠ 0) {g : F →L[ℝ] ℝ} (g0 : g ≠ 0) :
    ∃ v ∈ D, f v.1 < 0 ∧ g v.2 < 0 := by
  obtain ⟨a, ha, na⟩ := exists_support hA f f0
  obtain ⟨b, hb, nb⟩ := exists_support hB g g0
  obtain ⟨v, vD, l⟩ := h _ (mem_frontier_prod hA.compact hB.compact
    (hA.compact.isClosed.frontier_subset ha) (hB.compact.isClosed.frontier_subset hb) (.inl ha))
  obtain ⟨la, lb⟩ := lights_prod l
  exact ⟨v, vD, na _ la, nb _ lb⟩

/-- Each side of each planar line has more entries than the dimension of the other factor. -/
theorem side_card [FiniteDimensional ℝ E] {A : Set E} {B : Set F} (hA : Body A) (hB : Body B)
    {D : Finset (E × F)} (h : Illuminates (A ×ˢ B) D) (d : 0 < finrank ℝ E) {g : F →L[ℝ] ℝ}
    (g0 : g ≠ 0) : finrank ℝ E < (D.filter fun v => g v.2 < 0).card := by
  classical
  refine finrank_lt_card_of_spans _ Prod.fst (fun f f0 => ?_) d
  obtain ⟨v, vD, a, b⟩ := both_negative hA hB h f0 g0
  exact ⟨v, mem_filter.2 ⟨vD, b⟩, a⟩

section Lower

variable [FiniteDimensional ℝ E] {A : Set E} {B : Set F} {D : Finset (E × F)}

/-- The two open sides of a line and the entries on it. -/
theorem sides [FiniteDimensional ℝ F] (hA : Body A) (hB : Body B) (h : Illuminates (A ×ˢ B) D)
    (d : 0 < finrank ℝ E) {g : F →L[ℝ] ℝ} (g0 : g ≠ 0) :
    (D.filter fun v => g v.2 < 0).card + (D.filter fun v => (-g) v.2 < 0).card
        + (D.filter fun v => g v.2 = 0).card ≤ D.card ∧
      finrank ℝ E < (D.filter fun v => g v.2 < 0).card ∧
      finrank ℝ E < (D.filter fun v => (-g) v.2 < 0).card := by
  classical
  refine ⟨?_, side_card hA hB h d g0, side_card hA hB h d (neg_ne_zero.2 g0)⟩
  have e : (D.filter fun v => (-g) v.2 < 0) = D.filter fun v => 0 < g v.2 :=
    filter_congr fun v _ => neg_lt_zero
  have d1 : Disjoint (D.filter fun v => g v.2 < 0) (D.filter fun v => 0 < g v.2) :=
    disjoint_filter.2 fun v _ a b => lt_asymm a b
  have d2 : Disjoint ((D.filter fun v => g v.2 < 0) ∪ (D.filter fun v => 0 < g v.2))
      (D.filter fun v => g v.2 = 0) := by
    refine disjoint_union_left.2 ⟨disjoint_filter.2 fun v _ a b => a.ne b,
      disjoint_filter.2 fun v _ a b => a.ne' b⟩
  rw [e, ← card_union_of_disjoint d1, ← card_union_of_disjoint d2]
  exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _))

/-- **The lower bound** `2 d + 3` for the product of a `d`-dimensional body and a planar
one. -/
theorem planar_lower (plane : finrank ℝ F = 2) (hA : Body A) (hB : Body B)
    (h : Illuminates (A ×ˢ B) D) (d : 0 < finrank ℝ E) : 2 * finrank ℝ E + 3 ≤ D.card := by
  classical
  have : FiniteDimensional ℝ F := FiniteDimensional.of_finrank_eq_succ plane
  let b : Basis (Fin 2) ℝ F := Module.finBasisOfFinrankEq ℝ F plane
  have nonzero : (b 0 : F) ≠ 0 := b.ne_zero 0
  obtain ⟨v, vD⟩ : D.Nonempty := by
    have := (sides hA hB h d (crossL_ne b nonzero)).2.1
    exact (card_pos.1 (lt_trans d this)).mono (filter_subset _ _)
  obtain ⟨w, w0, wv⟩ : ∃ w : F, w ≠ 0 ∧ cross b w v.2 = 0 := by
    by_cases z : v.2 = 0
    · exact ⟨b 0, nonzero, by simp [cross, z]⟩
    · exact ⟨v.2, z, by simp [cross, mul_comm]⟩
  obtain ⟨sum, one, two⟩ := sides hA hB h d (crossL_ne b w0)
  have : 0 < (D.filter fun u => crossL b w u.2 = 0).card :=
    card_pos.2 ⟨v, mem_filter.2 ⟨vD, by rw [crossL_apply, wv]⟩⟩
  omega

/-- At the size `2 d + 3` no planar projection vanishes, no two are parallel, and each side of
the line through one of them has exactly `d + 1` entries. -/
theorem tight (b : Basis (Fin 2) ℝ F) (hA : Body A) (hB : Body B)
    (h : Illuminates (A ×ˢ B) D) (d : 0 < finrank ℝ E) (size : D.card = 2 * finrank ℝ E + 3) :
    (∀ v ∈ D, ∀ w ∈ D, cross b v.2 w.2 = 0 → v = w) ∧
      ∀ v ∈ D, (D.filter fun w => 0 < cross b v.2 w.2).card = finrank ℝ E + 1 := by
  classical
  have : FiniteDimensional ℝ F := FiniteDimensional.of_finrank_eq_succ
    (by rw [finrank_eq_card_basis b, Fintype.card_fin])
  have self : ∀ v : F, cross b v v = 0 := fun v => by simp [cross, mul_comm]
  have one_zero : ∀ z : F, z ≠ 0 → ∀ v ∈ D, ∀ w ∈ D, cross b z v.2 = 0 → cross b z w.2 = 0 →
      v = w := by
    intro z z0 v vD w wD hv hw
    obtain ⟨sum, one, two⟩ := sides hA hB h d (crossL_ne b z0)
    have le : (D.filter fun u => crossL b z u.2 = 0).card ≤ 1 := by omega
    exact card_le_one.1 le v (mem_filter.2 ⟨vD, by rw [crossL_apply, hv]⟩) w
      (mem_filter.2 ⟨wD, by rw [crossL_apply, hw]⟩)
  have two_le : 1 < D.card := by omega
  have nz : ∀ v ∈ D, v.2 ≠ 0 := by
    intro v vD z
    obtain ⟨w, wD, ne⟩ := exists_mem_ne two_le v
    have other : ∃ y : F, y ≠ 0 ∧ cross b y w.2 = 0 := by
      by_cases zw : w.2 = 0
      · exact ⟨b 0, b.ne_zero 0, by simp [cross, zw]⟩
      · exact ⟨w.2, zw, self _⟩
    obtain ⟨y, y0, yw⟩ := other
    exact ne (one_zero y y0 w wD v vD yw (by simp [cross, z]))
  refine ⟨fun v vD w wD c => one_zero v.2 (nz v vD) v vD w wD (self _) c, fun v vD => ?_⟩
  obtain ⟨sum, one, two⟩ := sides hA hB h d (crossL_ne b (nz v vD))
  have z : 0 < (D.filter fun u => crossL b v.2 u.2 = 0).card :=
    card_pos.2 ⟨v, mem_filter.2 ⟨vD, by rw [crossL_apply, self]⟩⟩
  have e : (D.filter fun w => 0 < cross b v.2 w.2)
      = D.filter fun u => (-crossL b v.2) u.2 < 0 :=
    filter_congr fun u _ => by rw [neg_apply, neg_lt_zero, crossL_apply]
  rw [e]
  omega
end Lower

/-- A finite set of angles listed in increasing order. -/
theorem exists_sorted {ι : Type*} (S : Finset ι) (θ : ι → ℝ) (inj : Set.InjOn θ S) :
    ∃ e : Fin S.card → ι, (∀ i, e i ∈ S) ∧ Function.Injective e ∧ StrictMono (θ ∘ e) := by
  classical
  have card : (S.image θ).card = S.card := card_image_of_injOn inj
  have pre : ∀ i : Fin S.card, ∃ v ∈ S, θ v = (S.image θ).orderEmbOfFin card i := fun i =>
    mem_image.1 (orderEmbOfFin_mem _ card i)
  choose e eS eθ using pre
  have mono : StrictMono (θ ∘ e) := fun i j ij => by
    rw [Function.comp_apply, Function.comp_apply, eθ, eθ]
    exact ((S.image θ).orderEmbOfFin card).strictMono ij
  exact ⟨e, eS, fun i j ij => mono.injective (congrArg θ ij), mono⟩

/-- In a cyclic list of angles, if exactly `k` others lie strictly ahead by less than half a
turn, then they are the next `k`. -/
theorem ahead_eq_next {N : ℕ} [NeZero N] (θ : ZMod N → ℝ) (p : ZMod N) {k : ℕ}
    (kN : k < N) (φ : ℕ → ℝ) (φ0 : φ 0 = 0) (mono : ∀ i j, i < j → j < N → φ i < φ j)
    (top : ∀ i < N, φ i < 2 * Real.pi)
    (sin : ∀ i < N, Real.sin (φ i) = Real.sin (θ (p + i) - θ p))
    (count : ((range N).filter fun i : ℕ => 0 < Real.sin (θ (p + i) - θ p)).card = k) :
    ∀ i, 0 < i → i ≤ k → 0 < Real.sin (θ (p + i) - θ p) := by
  intro i i0 ik
  by_contra no
  have iN : i < N := lt_of_le_of_lt ik kN
  have sub : ((range N).filter fun j : ℕ => 0 < Real.sin (θ (p + j) - θ p)) ⊆ Ico 1 i := by
    intro j hj
    rw [mem_filter, mem_range] at hj
    obtain ⟨jN, pos⟩ := hj
    rw [mem_Ico]
    refine ⟨Nat.pos_of_ne_zero fun z => by simp [z] at pos, lt_of_not_ge fun ij => no ?_⟩
    -- the angle of `i` is before that of `j`, which is less than half a turn
    have nonneg : ∀ m < N, 0 ≤ φ m := by
      intro m mN
      rcases Nat.eq_zero_or_pos m with z | z
      · rw [z, φ0]
      · exact φ0 ▸ (mono 0 m z mN).le
    have jpi : φ j < Real.pi := by
      by_contra c
      rw [← sin j jN] at pos
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := φ j - 2 * Real.pi)
        (by linarith [top j jN]) (by linarith)
      rw [Real.sin_sub_two_pi] at this
      linarith
    have ipi : φ i < Real.pi := by
      rcases ij.lt_or_eq with c | c
      · exact (mono i j c jN).trans jpi
      · exact c ▸ jpi
    rw [← sin i iN]
    exact Real.sin_pos_of_pos_of_lt_pi (φ0 ▸ mono 0 i i0 iN) ipi
  have := card_le_card sub
  rw [count, Nat.card_Ico] at this
  omega

section Odd

variable [FiniteDimensional ℝ E] {A : Set E} {B : Set F} {D : Finset (E × F)}

/-- **The parity gain.** In odd dimension `2 d + 3` directions are not enough. -/
theorem planar_lower_odd (plane : finrank ℝ F = 2) (hA : Body A) (hB : Body B)
    (h : Illuminates (A ×ˢ B) D) (dodd : Odd (finrank ℝ E)) :
    2 * finrank ℝ E + 4 ≤ D.card := by
  classical
  have : FiniteDimensional ℝ F := FiniteDimensional.of_finrank_eq_succ plane
  have d0 : 0 < finrank ℝ E := dodd.pos
  set d := finrank ℝ E with hd
  have low := planar_lower plane hA hB h d0
  by_contra c
  have size : D.card = 2 * d + 3 := by omega
  let b : Basis (Fin 2) ℝ F := Module.finBasisOfFinrankEq ℝ F plane
  obtain ⟨par, count⟩ := tight b hA hB h d0 size
  set θ : E × F → ℝ := fun v => angle b v.2 with hθ
  have inj : Set.InjOn θ D := by
    intro v vD w wD e
    refine par v vD w wD ?_
    simp only [hθ] at e
    rw [cross_eq_sin, e, sub_self, Real.sin_zero, mul_zero]
  obtain ⟨N, hN⟩ : ∃ N, N = D.card := ⟨_, rfl⟩
  obtain ⟨e, eD, einj, emono⟩ : ∃ e : Fin N → E × F,
      (∀ i, e i ∈ D) ∧ Function.Injective e ∧ StrictMono (θ ∘ e) := by
    rw [hN]
    exact exists_sorted D θ inj
  have : NeZero N := ⟨by omega⟩
  -- the entries indexed cyclically
  obtain ⟨u, hu⟩ : ∃ u : ZMod N → E × F, ∀ p, u p = e ⟨p.val, ZMod.val_lt p⟩ :=
    ⟨_, fun _ => rfl⟩
  have uinj : Function.Injective u := fun p q pq =>
    ZMod.val_injective N (by
      rw [hu, hu] at pq
      exact congrArg Fin.val (einj pq))
  have um : ∀ p, u p ∈ D := fun p => hu p ▸ eD _
  have uD : univ.image u = D := by
    refine eq_of_subset_of_card_le (image_subset_iff.2 fun p _ => um p) ?_
    rw [card_image_of_injective _ uinj, card_univ, ZMod.card]
    exact hN.ge
  have θu : ∀ p q : ZMod N, p.val < q.val → θ (u p) < θ (u q) := fun p q pq => by
    rw [hu, hu]
    exact emono (show (⟨p.val, ZMod.val_lt p⟩ : Fin N) < ⟨q.val, ZMod.val_lt q⟩ from pq)
  have range_θ : ∀ v, θ v ∈ Set.Ioc (-Real.pi) Real.pi := fun v => Complex.arg_mem_Ioc _
  have cast : ∀ i < N, ((i : ZMod N)).val = i := fun i iN => ZMod.val_cast_of_lt iN
  have block : ∀ p : ZMod N, ∀ i, 0 < i → i ≤ d + 1 → 0 < cross b (u p).2 (u (p + i)).2 := by
    intro p i i0 id
    have pD : u p ∈ D := um _
    have radius_pos : ∀ v ∈ D, 0 < radius b v.2 := by
      intro v vD
      refine lt_of_le_of_ne (norm_nonneg _) fun z => ?_
      have z' : radius b v.2 = 0 := z.symm
      have : ∀ w ∈ D, w = v := fun w wD => (par v vD w wD (by
        rw [cross_eq_sin, z', zero_mul, zero_mul])).symm
      have : D.card ≤ 1 := card_le_one.2 fun x xD y yD => (this x xD).trans (this y yD).symm
      omega
    have sign : ∀ q : ZMod N, 0 < cross b (u p).2 (u q).2 ↔ 0 < Real.sin (θ (u q) - θ (u p)) := by
      intro q
      rw [cross_eq_sin]
      exact mul_pos_iff_of_pos_left (mul_pos (radius_pos _ pD) (radius_pos _ (um _)))
    have val_add : ∀ i < N, (p + (i : ZMod N)).val
        = if p.val + i < N then p.val + i else p.val + i - N := by
      intro i iN
      have pN := ZMod.val_lt p
      rw [ZMod.val_add, cast i iN]
      split_ifs with c
      · exact Nat.mod_eq_of_lt c
      · rw [Nat.mod_eq_sub_mod (not_lt.1 c), Nat.mod_eq_of_lt (by omega)]
    set φ : ℕ → ℝ := fun i =>
      θ (u (p + i)) - θ (u p) + if p.val + i < N then 0 else 2 * Real.pi with hφ
    have pN := ZMod.val_lt p
    have turn : ∀ v w : E × F, θ v - θ w < 2 * Real.pi := fun v w => by
      have := (range_θ v).2
      have := (range_θ w).1
      linarith
    have φ0 : φ 0 = 0 := by simp [hφ, pN]
    have mono : ∀ i j, i < j → j < N → φ i < φ j := by
      intro i j ij jN
      have vi := val_add i (ij.trans jN)
      have vj := val_add j jN
      simp only [hφ]
      by_cases cj : p.val + j < N
      · have ci : p.val + i < N := by omega
        rw [ite_eq_left ci] at vi
        rw [ite_eq_left cj] at vj
        rw [ite_eq_left ci, ite_eq_left cj]
        have := θu (p + i) (p + j) (by omega)
        linarith
      rw [ite_eq_right cj] at vj
      by_cases ci : p.val + i < N
      · rw [ite_eq_left ci, ite_eq_right cj]
        have := turn (u (p + i)) (u (p + j))
        linarith
      · rw [ite_eq_right ci] at vi
        rw [ite_eq_right ci, ite_eq_right cj]
        have := θu (p + i) (p + j) (by omega)
        linarith
    have top : ∀ i < N, φ i < 2 * Real.pi := by
      intro i iN
      have vi := val_add i iN
      simp only [hφ]
      split_ifs with ci
      · rw [add_zero]
        exact turn _ _
      · rw [ite_eq_right ci] at vi
        have := θu (p + i) p (by omega)
        linarith
    have sin : ∀ i < N, Real.sin (φ i) = Real.sin (θ (u (p + i)) - θ (u p)) := by
      intro i _
      simp only [hφ]
      split_ifs
      · rw [add_zero]
      · rw [Real.sin_add_two_pi]
    have card : ((range N).filter fun i : ℕ => 0 < Real.sin (θ (u (p + i)) - θ (u p))).card
        = d + 1 := by
      rw [← count (u p) pD]
      refine card_bij (fun i _ => u (p + i)) (fun i hi => ?_) (fun i hi j hj e => ?_)
        (fun w hw => ?_)
      · exact mem_filter.2 ⟨um _, (sign _).2 (mem_filter.1 hi).2⟩
      · have := congrArg ZMod.val (add_left_cancel (uinj e))
        rwa [cast i (mem_range.1 (mem_filter.1 hi).1),
          cast j (mem_range.1 (mem_filter.1 hj).1)] at this
      · obtain ⟨wD, pos⟩ := mem_filter.1 hw
        rw [← uD] at wD
        obtain ⟨q, -, rfl⟩ := mem_image.1 wD
        have back : p + (((q - p).val : ℕ) : ZMod N) = q := by
          rw [ZMod.natCast_zmod_val]
          ring
        refine ⟨(q - p).val, mem_filter.2 ⟨mem_range.2 (ZMod.val_lt _), ?_⟩, by rw [back]⟩
        rw [back]
        exact (sign q).1 pos
    exact (sign _).2 (ahead_eq_next (fun q => θ (u q)) p (k := d + 1) (by omega) φ φ0 mono top
      sin card i i0 id)
  have Nodd : Odd N := by
    rw [hN, size]
    exact ⟨d + 1, by ring⟩
  have even : Even d := by
    refine even_of_windows d0 hd.symm Nodd (fun p => (u p).1) fun p f f0 => ?_
    -- the window starting at `p` is the half-plane of the entry before it
    set q := p - 1 with hq
    set g := -crossL b (u q).2 with hg
    have g0 : g ≠ 0 := by
      refine neg_ne_zero.2 (crossL_ne b fun z => ?_)
      have := block q 1 one_pos (by omega)
      simp [cross, z] at this
    obtain ⟨v, vD, fv, gv⟩ := both_negative hA hB h f0 g0
    have pos : 0 < cross b (u q).2 v.2 := by
      rw [hg, neg_apply, neg_lt_zero, crossL_apply] at gv
      exact gv
    have set_eq : (D.filter fun w => 0 < cross b (u q).2 w.2)
        = (Icc 1 (d + 1)).image fun i : ℕ => u (q + i) := by
      refine (eq_of_subset_of_card_le (image_subset_iff.2 fun i hi => ?_) ?_).symm
      · rw [mem_Icc] at hi
        exact mem_filter.2 ⟨um _, block q i hi.1 hi.2⟩
      · rw [count _ (um _), card_image_of_injOn, Nat.card_Icc]
        · omega
        intro i hi j hj e
        rw [coe_Icc, Set.mem_Icc] at hi hj
        have := congrArg ZMod.val (add_left_cancel (uinj e))
        rwa [cast i (by omega), cast j (by omega)] at this
    have : v ∈ (Icc 1 (d + 1)).image fun i : ℕ => u (q + i) := by
      rw [← set_eq]
      exact mem_filter.2 ⟨vD, pos⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.1 this
    rw [mem_Icc] at hi
    refine ⟨⟨i - 1, by omega⟩, ?_⟩
    have : p + ((i - 1 : ℕ) : ZMod N) = q + (i : ZMod N) := by
      rw [Nat.cast_sub hi.1, Nat.cast_one, hq]
      ring
    simpa only [this] using fv
  exact Nat.not_even_iff_odd.2 dodd even

end Odd

/-! ### The construction for smooth factors -/

/-- A body is smooth when two supporting functionals at a boundary point are positive multiples
of each other. -/
def Smooth (K : Set E) : Prop :=
  ∀ x ∈ frontier K, ∀ f g : E →L[ℝ] ℝ, f ≠ 0 → g ≠ 0 → (∀ y ∈ K, f y ≤ f x) →
    (∀ y ∈ K, g y ≤ g x) → ∃ c > (0 : ℝ), g = c • f

/-- Every boundary point of a body has a supporting functional. -/
theorem exists_supporting {K : Set E} (hK : Body K) {x : E} (hx : x ∈ frontier K) :
    ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ K, f y ≤ f x := by
  have out : x ∉ interior K := by
    rw [hK.compact.isClosed.frontier_eq] at hx
    exact hx.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.convex.interior isOpen_interior out
  refine ⟨f, fun z => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := hK.solid
    have := hf y hy
    simp [z] at this
  · have : K ⊆ closure (interior K) := by
      rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.solid]
      exact subset_closure
    exact closure_minimal (fun z hz => (hf z hz).le)
      (isClosed_le f.continuous continuous_const) (this hy)

/-- What a single functional at each point of a smooth body allows one to illuminate. -/
theorem exists_test {K : Set E} (hK : Body K) (sm : Smooth K) [Nontrivial E] {x : E}
    (hx : x ∈ K) : ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∀ v, f v < 0 → Lights K x v := by
  by_cases b : x ∈ frontier K
  · obtain ⟨f, f0, top⟩ := exists_supporting hK b
    refine ⟨f, f0, fun v neg => lights_of_support hK b fun g g0 gtop => ?_⟩
    obtain ⟨c, c0, rfl⟩ := sm x b f g f0 g0 top gtop
    simpa using mul_neg_of_pos_of_neg c0 neg
  · have int : x ∈ interior K := by
      rw [hK.compact.isClosed.frontier_eq] at b
      by_contra c
      exact b ⟨hx, c⟩
    obtain ⟨y, hy⟩ := exists_ne (0 : E)
    obtain ⟨f, fy⟩ := exists_dual_vector' ℝ y
    refine ⟨f, fun z => ?_, fun v _ => ?_⟩
    · rw [z] at fy
      exact hy (norm_eq_zero.1 (by simpa using fy.2.symm))
    have : ∀ᶠ t : ℝ in nhds 0, x + t • v ∈ interior K := by
      have c : Continuous fun t : ℝ => x + t • v := by fun_prop
      exact c.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds int)
    obtain ⟨ε, ε0, h⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨ε / 2, by linarith, h ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : (0 : ℝ) < ε / 2)]
    linarith

theorem lights_mono {K : Set E} (hK : Body K) {x v : E} (hx : x ∈ K) {t s : ℝ} (s0 : 0 < s)
    (st : s ≤ t) (t0 : 0 < t) (h : x + t • v ∈ interior K) : x + s • v ∈ interior K := by
  have := hK.convex.add_smul_mem_interior hx h (t := s / t)
    ⟨div_pos s0 t0, (div_le_one t0).2 st⟩
  rwa [smul_smul, div_mul_cancel₀ _ t0.ne'] at this

/-- Directions which pass every pair of functional tests illuminate the product. -/
theorem illuminates_prod {A : Set E} {B : Set F} (hA : Body A) (hB : Body B) (sA : Smooth A)
    (sB : Smooth B) [Nontrivial E] [Nontrivial F] (D : Finset (E × F))
    (h : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∀ g : F →L[ℝ] ℝ, g ≠ 0 → ∃ v ∈ D, f v.1 < 0 ∧ g v.2 < 0) :
    Illuminates (A ×ˢ B) D := by
  intro x hx
  have mem : x ∈ A ×ˢ B := (hA.compact.isClosed.prod hB.compact.isClosed).frontier_subset hx
  obtain ⟨f, f0, tf⟩ := exists_test hA sA mem.1
  obtain ⟨g, g0, tg⟩ := exists_test hB sB mem.2
  obtain ⟨v, vD, a, b⟩ := h f f0 g g0
  obtain ⟨t, t0, ht⟩ := tf _ a
  obtain ⟨s, s0, hs⟩ := tg _ b
  refine ⟨v, vD, min t s, lt_min t0 s0, ?_⟩
  rw [interior_prod_eq]
  exact ⟨lights_mono hA mem.1 (lt_min t0 s0) (min_le_left _ _) t0 ht,
    lights_mono hB mem.2 (lt_min t0 s0) (min_le_right _ _) s0 hs⟩

/-- Alternately signed points of the moment curve positively span, along any increasing choice
of `d + 1` indices whose parities alternate. -/
theorem moment_spans {d : ℕ} (b : Basis (Fin d) ℝ E) (j : Fin (d + 1) → ℕ) (mono : StrictMono j)
    (par : ∀ m : Fin (d + 1), Even (j m + m.val + j 0)) (f : E →L[ℝ] ℝ) (f0 : f ≠ 0) :
    ∃ m, f ((-1 : ℝ) ^ j m • ∑ l : Fin d, ((j m : ℝ) ^ l.val) • b l) < 0 := by
  by_contra no
  push Not at no
  set t : Fin (d + 1) → ℝ := fun m => (j m : ℝ) with ht
  have tmono : StrictMono t := fun a c ac => Nat.cast_lt.2 (mono ac)
  set P : Polynomial ℝ := ∑ l : Fin d, Polynomial.C (f (b l)) * Polynomial.X ^ l.val with hP
  have eval : ∀ x : ℝ, P.eval x = ∑ l : Fin d, x ^ l.val * f (b l) := by
    intro x
    simp only [hP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact sum_congr rfl fun l _ => mul_comm _ _
  have deg : P.degree < (d : WithBot ℕ) := Polynomial.degree_sum_fin_lt _
  have coeff : P.coeff d = 0 := Polynomial.coeff_eq_zero_of_degree_lt deg
  have sum := Lagrange.coeff_eq_sum (s := univ) (v := t) (P := P) tmono.injective.injOn
    (by
      rw [card_univ, Fintype.card_fin]
      exact deg.trans (by exact_mod_cast Nat.lt_succ_self d))
  rw [card_univ, Fintype.card_fin, Nat.add_sub_cancel, coeff] at sum
  -- every term has the sign `(-1) ^ (j 0 + d)`
  set term : Fin (d + 1) → ℝ := fun m =>
    (-1) ^ (j 0 + d) * (P.eval (t m) / ∏ k ∈ univ.erase m, (t m - t k)) with hterm
  have den : ∀ m : Fin (d + 1), 0 < (-1 : ℝ) ^ (d - m.val) * ∏ k ∈ univ.erase m, (t m - t k) := by
    intro m
    have split : univ.erase m = Iio m ∪ Ioi m := by
      ext k
      simp [lt_or_lt_iff_ne]
    have dis : Disjoint (Iio m) (Ioi m) :=
      disjoint_left.2 fun k a c => lt_asymm (mem_Iio.1 a) (mem_Ioi.1 c)
    have flip : ∏ k ∈ Ioi m, (t m - t k) = (-1) ^ (d - m.val) * ∏ k ∈ Ioi m, (t k - t m) := by
      have : (Ioi m).card = d - m.val := by
        rw [Fin.card_Ioi]
        omega
      rw [← this, ← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun k _ => by ring
    rw [split, prod_union dis, flip, mul_left_comm, ← mul_assoc ((-1 : ℝ) ^ (d - m.val)),
      ← mul_pow]
    rw [neg_one_mul, neg_neg, one_pow, one_mul]
    exact mul_pos (prod_pos fun k hk => sub_pos.2 (tmono (mem_Iio.1 hk)))
      (prod_pos fun k hk => sub_pos.2 (tmono (mem_Ioi.1 hk)))
  have value : ∀ m, 0 ≤ (-1 : ℝ) ^ j m * P.eval (t m) := by
    intro m
    have := no m
    rwa [map_smul, map_sum, smul_eq_mul,
      show (∑ l : Fin d, f (((j m : ℝ) ^ l.val) • b l)) = P.eval (t m) by
        rw [eval]
        exact sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]] at this
  have sign : ∀ m : Fin (d + 1), (-1 : ℝ) ^ (j 0 + d) = (-1) ^ j m * (-1) ^ (d - m.val) := by
    intro m
    have mle : m.val ≤ d := Nat.le_of_lt_succ m.isLt
    rw [← pow_add]
    refine neg_one_pow_congr ?_
    have := par m
    rw [Nat.even_iff, Nat.even_iff] at *
    omega
  have nonneg : ∀ m, 0 ≤ term m := by
    intro m
    have e : term m = ((-1) ^ j m * P.eval (t m)) /
        ((-1) ^ (d - m.val) * ∏ k ∈ univ.erase m, (t m - t k)) := by
      have sq : ((-1 : ℝ) ^ (d - m.val)) * (-1) ^ (d - m.val) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have ne : (-1 : ℝ) ^ (d - m.val) ≠ 0 := pow_ne_zero _ (by norm_num)
      have pne : ∏ k ∈ univ.erase m, (t m - t k) ≠ 0 := fun z => by
        have := den m
        rw [z, mul_zero] at this
        exact lt_irrefl _ this
      simp only [hterm, sign m]
      field_simp
      linear_combination (P.eval (t m)) * sq
    rw [e]
    exact div_nonneg (value m) (den m).le
  have total : ∑ m, term m = 0 := by
    simp only [hterm, ← mul_sum, ← sum, mul_zero]
  have roots : ∀ m, P.eval (t m) = 0 := by
    intro m
    have z := (sum_eq_zero_iff_of_nonneg fun m _ => nonneg m).1 total m (mem_univ _)
    simp only [hterm] at z
    have pne : ∏ k ∈ univ.erase m, (t m - t k) ≠ 0 := fun z => by
      have := den m
      rw [z, mul_zero] at this
      exact lt_irrefl _ this
    rcases mul_eq_zero.1 z with z | z
    · exact absurd z (pow_ne_zero _ (by norm_num))
    · exact (div_eq_zero_iff.1 z).resolve_right pne
  have P0 : P = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := univ)
      tmono.injective.injOn ?_ fun m _ => roots m
    rw [card_univ, Fintype.card_fin]
    exact deg.trans (by exact_mod_cast Nat.lt_succ_self d)
  apply f0
  have : ∀ l : Fin d, f (b l) = 0 := by
    intro l
    have := congrArg (fun Q : Polynomial ℝ => Q.coeff l.val) P0
    simpa only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
      sum_ite_eq, mem_univ, ite_true, Polynomial.coeff_zero] using this
  have z : (f : E →ₗ[ℝ] ℝ) = 0 := b.ext fun l => by simpa using this l
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun z x

/-- A cyclic block of `d + 1` indices modulo `N`, listed increasingly, has alternating parity
when `N - d` is odd. -/
theorem block_parity {d N r : ℕ} (rN : r < N) (dN : d < N) (odd : Odd (N - d)) :
    ∃ j : Fin (d + 1) → ℕ, StrictMono j ∧ (∀ m : Fin (d + 1), Even (j m + m.val + j 0)) ∧
      ∀ m, j m < N ∧ ∃ i ≤ d, j m = (r + i) % N := by
  rw [Nat.odd_iff] at odd
  by_cases wrap : r + d < N
  · refine ⟨fun m => r + m.val, fun a c ac => Nat.add_lt_add_left ac r, fun m => ?_, fun m => ?_⟩
    · rw [Nat.even_iff]
      simp only [Fin.val_zero]
      omega
    have := Nat.le_of_lt_succ m.isLt
    have lt : r + m.val < N := by omega
    exact ⟨lt, m.val, this, (Nat.mod_eq_of_lt lt).symm⟩
  · set s := r + d - N with hs
    refine ⟨fun m => if m.val ≤ s then m.val else m.val + (N - d - 1), fun a c ac => ?_,
      fun m => ?_, fun m => ?_⟩
    · have : a.val < c.val := ac
      dsimp only
      split_ifs <;> omega
    · rw [Nat.even_iff]
      simp only [Fin.val_zero, Nat.zero_le, ite_true]
      split_ifs <;> omega
    have := Nat.le_of_lt_succ m.isLt
    dsimp only
    split_ifs with c
    · refine ⟨by omega, m.val + N - r, by omega, ?_⟩
      rw [show r + (m.val + N - r) = m.val + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · refine ⟨by omega, m.val + (N - d - 1) - r, by omega, ?_⟩
      rw [show r + (m.val + (N - d - 1) - r) = m.val + (N - d - 1) by omega,
        Nat.mod_eq_of_lt (by omega)]

/-- Every open half-plane contains the directions of `d + 1` consecutive roots of unity of order
at least `2 d + 3`. -/
theorem window_in_half_plane {d N : ℕ} (hN : 2 * d + 3 ≤ N) (α β : ℝ) (ne : α ≠ 0 ∨ β ≠ 0) :
    ∃ r < N, ∀ i ≤ d, α * Real.cos (2 * Real.pi * ((r + i) % N : ℕ) / N)
      + β * Real.sin (2 * Real.pi * ((r + i) % N : ℕ) / N) < 0 := by
  set z : ℂ := ⟨α, β⟩ with hz
  have z0 : z ≠ 0 := fun h => by
    rcases ne with ne | ne
    exacts [ne (congrArg Complex.re h), ne (congrArg Complex.im h)]
  set R := ‖z‖ with hR
  set ψ := z.arg with hψ
  have R0 : 0 < R := norm_pos_iff.2 z0
  have a : α = R * Real.cos ψ := (Complex.norm_mul_cos_arg z).symm
  have bb : β = R * Real.sin ψ := (Complex.norm_mul_sin_arg z).symm
  have Npos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have pi := Real.pi_pos
  set x : ℝ := (ψ + Real.pi / 2) * N / (2 * Real.pi) with hx
  set k : ℤ := ⌊x⌋ + 1 with hk
  have kN : (0 : ℤ) < N := by exact_mod_cast (by omega : 0 < N)
  set r : ℕ := (k % (N : ℤ)).toNat with hr
  have rk : (r : ℤ) = k % N := Int.toNat_of_nonneg (Int.emod_nonneg _ kN.ne')
  refine ⟨r, by
    have := Int.emod_lt_of_pos k kN
    omega, fun i id => ?_⟩
  -- the index agrees with `k + i` up to full turns
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (((r + i) % N : ℕ) : ℤ) = k + i + q * N := by
    refine ⟨-(k / N) - ((r + i) / N : ℕ), ?_⟩
    have h1 : ((((r + i) % N : ℕ)) : ℤ) + (N : ℤ) * (((r + i) / N : ℕ) : ℤ) = r + i := by
      exact_mod_cast Nat.mod_add_div (r + i) N
    have h2 := Int.emod_add_mul_ediv k (N : ℤ)
    rw [← rk] at h2
    linear_combination h1 + h2
  have angle : 2 * Real.pi * (((r + i) % N : ℕ) : ℝ) / N
      = 2 * Real.pi * ((k : ℝ) + i) / N + (q : ℝ) * (2 * Real.pi) := by
    have : ((((r + i) % N : ℕ)) : ℝ) = (k : ℝ) + i + q * N := by
      rw [← Int.cast_natCast (R := ℝ) ((r + i) % N), hq]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [this]
    field_simp
  rw [angle, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, a, bb]
  set θ := 2 * Real.pi * ((k : ℝ) + i) / N with hθ
  have e : R * Real.cos ψ * Real.cos θ + R * Real.sin ψ * Real.sin θ = R * Real.cos (θ - ψ) := by
    rw [Real.cos_sub]
    ring
  rw [e]
  refine mul_neg_of_pos_of_neg R0 (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_)
  · have : x < k := by
      rw [hk]
      push_cast
      exact Int.lt_floor_add_one x
    have : ψ + Real.pi / 2 < 2 * Real.pi * k / N := by
      rw [hx, div_lt_iff₀ (by positivity)] at this
      rw [lt_div_iff₀ Npos]
      linarith
    have : 2 * Real.pi * k / N ≤ θ := by
      rw [hθ]
      gcongr
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    linarith
  · have le : (k : ℝ) ≤ x + 1 := by
      rw [hk]
      push_cast
      linarith [Int.floor_le x]
    have count : 2 * (d : ℝ) + 2 < N := by exact_mod_cast (by omega : 2 * d + 2 < N)
    have i' : (i : ℝ) ≤ d := by exact_mod_cast id
    have : θ ≤ 2 * Real.pi * (x + 1 + d) / N := by
      rw [hθ]
      gcongr
    have x' : 2 * Real.pi * (x + 1 + d) / N = ψ + Real.pi / 2 + 2 * Real.pi * (d + 1) / N := by
      rw [hx]
      field_simp
      ring
    have : 2 * Real.pi * (d + 1) / N < Real.pi := by
      rw [div_lt_iff₀ Npos]
      nlinarith
    linarith

/-- **The matching construction** for smooth bodies. -/
theorem planar_upper [FiniteDimensional ℝ E] {A : Set E} {B : Set F} (plane : finrank ℝ F = 2)
    (hA : Body A) (hB : Body B) (sA : Smooth A) (sB : Smooth B) (d0 : 0 < finrank ℝ E) :
    ∃ D : Finset (E × F), Illuminates (A ×ˢ B) D ∧
      D.card ≤ 2 * finrank ℝ E + 3 + finrank ℝ E % 2 := by
  classical
  have : FiniteDimensional ℝ F := FiniteDimensional.of_finrank_eq_succ plane
  have : Nontrivial E := Module.nontrivial_of_finrank_pos d0
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ plane
  set d := finrank ℝ E with hd
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * d + 3 + d % 2 := ⟨_, rfl⟩
  have odd : Odd (N - d) := by
    rw [Nat.odd_iff]
    omega
  let be : Basis (Fin d) ℝ E := Module.finBasisOfFinrankEq ℝ E hd.symm
  let bf : Basis (Fin 2) ℝ F := Module.finBasisOfFinrankEq ℝ F plane
  set u : ℕ → E := fun j => (-1 : ℝ) ^ j • ∑ l : Fin d, ((j : ℝ) ^ l.val) • be l with hu
  set v : ℕ → F := fun j =>
    Real.cos (2 * Real.pi * j / N) • bf 0 + Real.sin (2 * Real.pi * j / N) • bf 1 with hv
  refine ⟨(range N).image fun j => (u j, v j), ?_, hN ▸ card_image_le.trans (card_range N).le⟩
  refine illuminates_prod hA hB sA sB _ fun f f0 g g0 => ?_
  have ne : g (bf 0) ≠ 0 ∨ g (bf 1) ≠ 0 := by
    by_contra c
    rw [not_or, not_not, not_not] at c
    have z : (g : F →ₗ[ℝ] ℝ) = 0 := bf.ext fun i => by
      fin_cases i
      exacts [by simpa using c.1, by simpa using c.2]
    exact g0 (ContinuousLinearMap.ext fun x => DFunLike.congr_fun z x)
  obtain ⟨r, rN, win⟩ := window_in_half_plane (d := d) (N := N) (by omega) _ _ ne
  obtain ⟨j, mono, par, mem⟩ := block_parity rN (by omega : d < N) odd
  obtain ⟨m, neg⟩ := moment_spans be j mono par f f0
  obtain ⟨jN, i, id, e⟩ := mem m
  refine ⟨(u (j m), v (j m)), mem_image.2 ⟨j m, mem_range.2 jN, rfl⟩, neg, ?_⟩
  have := win i id
  rw [← e] at this
  simp only [hv, map_add, map_smul, smul_eq_mul]
  linarith

/-- **The illumination number of a smooth product with one planar factor**: `2 d + 3` in even
dimension `d`, and `2 d + 4` in odd dimension. -/
theorem illumination_smooth_planar [FiniteDimensional ℝ E] {A : Set E} {B : Set F}
    (plane : finrank ℝ F = 2) (hA : Body A) (hB : Body B) (sA : Smooth A) (sB : Smooth B)
    (d0 : 0 < finrank ℝ E) :
    IsLeast {n | ∃ D : Finset (E × F), Illuminates (A ×ˢ B) D ∧ D.card = n}
      (2 * finrank ℝ E + 3 + finrank ℝ E % 2) := by
  have low : ∀ D : Finset (E × F), Illuminates (A ×ˢ B) D →
      2 * finrank ℝ E + 3 + finrank ℝ E % 2 ≤ D.card := by
    intro D h
    rcases Nat.even_or_odd (finrank ℝ E) with e | o
    · rw [Nat.even_iff.1 e]
      exact planar_lower plane hA hB h d0
    · rw [Nat.odd_iff.1 o]
      exact planar_lower_odd plane hA hB h o
  refine ⟨?_, fun n ⟨D, h, e⟩ => e ▸ low D h⟩
  obtain ⟨D, h, le⟩ := planar_upper plane hA hB sA sB d0
  exact ⟨D, h, le_antisymm le (low D h)⟩

end IlluminationPlanar
