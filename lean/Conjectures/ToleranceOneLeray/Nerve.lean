import Conjectures.ToleranceOneLeray.Partition
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Nerves of convex sets and the colourful Helly theorem with tolerance one

The nerve of a finite family of convex sets in a real vector space of dimension `d` is `d`-Leray.
With Theorem 2 and the theorem of Kalai and Meshulam this gives the colourful Helly theorem of
Section 7 of the written proof.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

section Nerve

variable {V : Type*} {E : Type*}

/-- The nerve of a family of sets: the finite sets of indices whose members have a common point. -/
def nerve (A : V → Set E) : Set (Finset V) := {F | ∃ x, ∀ v ∈ F, x ∈ A v}

theorem down_nerve (A : V → Set E) : Down (nerve A) := fun _ ⟨x, hx⟩ _ hG =>
  ⟨x, fun v hv => hx v (hG hv)⟩

variable [Fintype V] [DecidableEq V] {k : Type*} [Field k] {ε : V → Finset V → k}

omit [DecidableEq V] in
/-- A family of convex sets can be replaced by compact convex sets with the same nerve. -/
theorem exists_compact_nerve {n : ℕ} (A : V → Set (Fin n → ℝ)) (hA : ∀ v, Convex ℝ (A v)) :
    ∃ B : V → Set (Fin n → ℝ), (∀ v, Convex ℝ (B v)) ∧ (∀ v, IsCompact (B v)) ∧
      nerve B = nerve A := by
  classical
  have h1 : ∀ F : Finset V, ∃ x, F ∈ nerve A → ∀ v ∈ F, x ∈ A v := fun F => by
    by_cases h : F ∈ nerve A
    · obtain ⟨x, hx⟩ := h; exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose p hp using h1
  let P : V → Finset (Fin n → ℝ) := fun v => (univ.filter fun F => F ∈ nerve A ∧ v ∈ F).image p
  have hPA : ∀ v, convexHull ℝ (P v : Set (Fin n → ℝ)) ⊆ A v := fun v =>
    convexHull_min (fun x hx => by
      obtain ⟨F, hF, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      obtain ⟨-, h2, h3⟩ := mem_filter.mp hF
      exact hp F h2 v h3) (hA v)
  refine ⟨fun v => convexHull ℝ (P v), fun v => convex_convexHull ℝ _,
    fun v => (P v).finite_toSet.isCompact_convexHull (𝕜 := ℝ), Set.ext fun F => ⟨?_, fun hF => ?_⟩⟩
  · rintro ⟨x, hx⟩; exact ⟨x, fun v hv => hPA v (hx v hv)⟩
  · refine ⟨p F, fun v hv => subset_convexHull ℝ _ (mem_coe.mpr (mem_image_of_mem p ?_))⟩
    exact mem_filter.mpr ⟨mem_univ _, hF, hv⟩

/-- The nerve of a finite family of convex sets in `ℝⁿ` has regularity at most `n`. -/
theorem regLE_nerve (hε : Inc ε) (n : ℕ) : ∀ A : V → Set (Fin n → ℝ), (∀ v, Convex ℝ (A v)) →
    RegLE ε (nerve A) n := by
  classical
  induction n with
  | zero =>
    intro A _
    have e : nerve A = {F | F ⊆ univ.filter fun v => (0 : Fin 0 → ℝ) ∈ A v} := by
      ext F
      constructor
      · rintro ⟨x, hx⟩ v hv
        exact mem_filter.mpr ⟨mem_univ _, Subsingleton.elim x 0 ▸ hx v hv⟩
      · intro h; exact ⟨0, fun v hv => (mem_filter.mp (h hv)).2⟩
    rw [e]; exact regLE_simplex hε _
  | succ n ih =>
    intro A₀ hA₀
    obtain ⟨A, hA, hAc, hAn⟩ := exists_compact_nerve A₀ hA₀
    rw [← hAn]
    -- the levels of the first coordinate at the points of an intersection
    let I : Finset V → Set ℝ := fun F => {t | ∃ y : Fin (n + 1) → ℝ, (∀ v ∈ F, y ∈ A v) ∧ y 0 = t}
    have hI : ∀ F, (I F).OrdConnected := fun F => by
      have h1 : Convex ℝ {y : Fin (n + 1) → ℝ | ∀ v ∈ F, y ∈ A v} := by
        have : {y : Fin (n + 1) → ℝ | ∀ v ∈ F, y ∈ A v} = ⋂ v ∈ F, A v := by ext; simp
        rw [this]; exact convex_iInter₂ fun v _ => hA v
      exact (h1.linear_image (LinearMap.proj 0 : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ)).ordConnected
    have hIc : ∀ F ∈ nerve A, F.Nonempty → IsCompact (I F) ∧ (I F).Nonempty := by
      rintro F ⟨x, hx⟩ ⟨v, hv⟩
      refine ⟨?_, x 0, x, hx, rfl⟩
      have h1 : IsCompact {y : Fin (n + 1) → ℝ | ∀ v ∈ F, y ∈ A v} := by
        have : {y : Fin (n + 1) → ℝ | ∀ v ∈ F, y ∈ A v} = ⋂ v ∈ F, A v := by ext; simp
        rw [this]
        exact (hAc v).of_isClosed_subset (isClosed_biInter fun v _ => (hAc v).isClosed)
          (Set.biInter_subset_of_mem hv)
      exact h1.image (continuous_apply 0)
    have hext : ∀ F, ∃ p : ℝ × ℝ, F ∈ nerve A → F.Nonempty →
        IsLeast (I F) p.1 ∧ IsGreatest (I F) p.2 := fun F => by
      by_cases h : F ∈ nerve A ∧ F.Nonempty
      · obtain ⟨h1, h2⟩ := hIc F h.1 h.2
        exact ⟨(sInf (I F), sSup (I F)), fun _ _ => ⟨h1.isLeast_sInf h2, h1.isGreatest_sSup h2⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose p hp using hext
    let T : Finset ℝ := (univ.image fun F => (p F).1) ∪ univ.image fun F => (p F).2
    have hT1 : ∀ F, (p F).1 ∈ T := fun F =>
      mem_union_left _ (mem_image_of_mem (fun F => (p F).1) (mem_univ F))
    have hT2 : ∀ F, (p F).2 ∈ T := fun F =>
      mem_union_right _ (mem_image_of_mem (fun F => (p F).2) (mem_univ F))
    have hnerve : ∀ F t, t ∈ I F → F ∈ nerve A := fun F t ⟨y, hy, _⟩ => ⟨y, hy⟩
    have hempty : ∀ t, t ∈ I ∅ := fun t => ⟨fun _ => t, by simp, rfl⟩
    have hdown : ∀ {F G : Finset V}, G ⊆ F → I F ⊆ I G := fun hG t ⟨y, hy, h⟩ =>
      ⟨y, fun v hv => hy v (hG hv), h⟩
    -- the nerve of the slice at a level
    let N : ℝ → Set (Finset V) := fun t => {F | t ∈ I F}
    have hNd : ∀ t, Down (N t) := fun t F hF G hG => hdown hG hF
    have hN : ∀ t, RegLE ε (N t) n := fun t => by
      have e : N t = nerve fun v => {y : Fin n → ℝ | (Fin.cons t y : Fin (n + 1) → ℝ) ∈ A v} := by
        ext F
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨Fin.tail y, fun v hv => by
            rw [Set.mem_ofPred_eq, Fin.cons_self_tail]; exact hy v hv⟩
        · rintro ⟨y, hy⟩; exact ⟨Fin.cons t y, hy, Fin.cons_zero _ _⟩
      rw [e]
      refine ih _ fun v y hy z hz a b ha hb hab => ?_
      have h1 := hA v hy hz ha hb hab
      have e1 : (Fin.cons t (a • y + b • z) : Fin (n + 1) → ℝ) =
          a • Fin.cons t y + b • Fin.cons t z := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [← add_mul, hab]
        · simp
      rwa [Set.mem_ofPred_eq, e1]
    let L : ℝ → Set (Finset V) := fun c => {F | ∃ t ∈ I F, t < c}
    have hLd : ∀ c, Down (L c) := fun c F ⟨t, ht, h⟩ G hG => ⟨t, hdown hG ht, h⟩
    have hL : ∀ j c, #{t ∈ T | t < c} = j → RegLE ε (L c) (n + 1) := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ihj =>
        intro c hj
        rcases ({t ∈ T | t < c} : Finset ℝ).eq_empty_or_nonempty with h0 | h0
        · intro W s hs
          rw [relExact_iff_exactAt (down_res (hLd c) W)]
          refine exactAt_of_large fun F ⟨⟨t, ht, htc⟩, _⟩ => ?_
          rcases F.eq_empty_or_nonempty with rfl | hF
          · rw [card_empty]; omega
          · have h1 := (hp F (hnerve F t ht) hF).1.2 ht
            have h2 : (p F).1 ∈ ({t ∈ T | t < c} : Finset ℝ) :=
              mem_filter.mpr ⟨hT1 F, h1.trans_lt htc⟩
            rw [h0] at h2; simp at h2
        · -- the largest value below `c` and a level just below it
          obtain ⟨t, ht, htmax⟩ := exists_max_image _ id h0
          obtain ⟨htT, htc⟩ := mem_filter.mp ht
          obtain ⟨b, hbt, hb⟩ : ∃ b < t, ∀ s ∈ T, s < t → s < b := by
            rcases ({s ∈ T | s < t} : Finset ℝ).eq_empty_or_nonempty with h1 | h1
            · refine ⟨t - 1, by linarith, fun s hs hst => ?_⟩
              have : s ∈ ({s ∈ T | s < t} : Finset ℝ) := mem_filter.mpr ⟨hs, hst⟩
              rw [h1] at this; simp at this
            · obtain ⟨u, hu, humax⟩ := exists_max_image _ id h1
              obtain ⟨b, h2, h3⟩ := exists_between (mem_filter.mp hu).2
              exact ⟨b, h3, fun s hs hst => (humax s (mem_filter.mpr ⟨hs, hst⟩)).trans_lt h2⟩
          have h1 : L t ⊆ L c := fun F ⟨s, hs, h⟩ => ⟨s, hs, h.trans htc⟩
          refine RegLE.extension hε (down_ordConnected (hLd c)) h1 (down_downIn (hLd t) _)
            (ihj _ ?_ t rfl) ?_
          · rw [← hj]
            refine card_lt_card ((ssubset_iff_of_subset fun s hs => ?_).mpr ⟨t, ht, by simp⟩)
            obtain ⟨h2, h3⟩ := mem_filter.mp hs
            exact mem_filter.mpr ⟨h2, h3.trans htc⟩
          have hbN : N b ⊆ N t := fun F hF => by
            rcases F.eq_empty_or_nonempty with rfl | hFn
            · exact hempty t
            · obtain ⟨-, h2, h3⟩ := hp F (hnerve F b hF) hFn
              refine (hI F).out hF h2 ⟨hbt.le, ?_⟩
              by_contra h4
              exact absurd (hb _ (hT2 F) (not_le.mp h4)) (not_lt.mpr (h3 hF))
          have e : L c \ L t = N t \ N b := by
            ext F
            constructor
            · rintro ⟨⟨s, hs, hsc⟩, h2⟩
              have hFn : F.Nonempty := by
                by_contra h3
                rw [not_nonempty_iff_eq_empty.mp h3] at h2
                exact h2 ⟨b, hempty b, hbt⟩
              obtain ⟨⟨h3, h4⟩, -⟩ := hp F (hnerve F s hs) hFn
              have h5 : (p F).1 ≤ t :=
                htmax _ (mem_filter.mpr ⟨hT1 F, (h4 hs).trans_lt hsc⟩)
              have h6 : (p F).1 = t := le_antisymm h5 (not_lt.mp fun h7 => h2 ⟨_, h3, h7⟩)
              exact ⟨h6 ▸ h3, fun h7 => h2 ⟨b, h7, hbt⟩⟩
            · rintro ⟨h2, h3⟩
              refine ⟨⟨t, h2, htc⟩, fun ⟨s, hs, hst⟩ => h3 ?_⟩
              have hFn : F.Nonempty := by
                by_contra h4
                rw [not_nonempty_iff_eq_empty.mp h4] at h3
                exact h3 (hempty b)
              obtain ⟨⟨h4, h5⟩, -⟩ := hp F (hnerve F t h2) hFn
              exact (hI F).out h4 h2 ⟨(hb _ (hT1 F) ((h5 hs).trans_lt hst)).le, hbt.le⟩
          rw [e]
          exact RegLE.quotient hε (down_ordConnected (hNd t)) hbN (down_downIn (hNd b) _)
            ((hN t).mono (Nat.le_succ n)) (hN b)
    obtain ⟨c, hc⟩ : ∃ c, ∀ t ∈ T, t < c := by
      obtain ⟨M, hM⟩ := T.bddAbove
      exact ⟨M + 1, fun t ht => (hM ht).trans_lt (by linarith)⟩
    have e : L c = nerve A := by
      ext F
      constructor
      · rintro ⟨t, ht, -⟩; exact hnerve F t ht
      · intro hF
        rcases F.eq_empty_or_nonempty with rfl | hFn
        · exact ⟨c - 1, hempty _, by linarith⟩
        · exact ⟨_, (hp F hF hFn).1.1, hc _ (hT1 F)⟩
    rw [← e]
    exact hL _ c rfl

/-- The nerve of a finite family of convex sets in a real vector space of dimension at most `d` is
`d`-Leray. -/
theorem isLeray_nerve [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    (hd : Module.finrank ℝ E ≤ d) (A : V → Set E) (hA : ∀ v, Convex ℝ (A v)) :
    IsLeray k (nerve A) d := by
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  refine (isLeray_iff (inc_orderSign o) (down_nerve A)).mpr (RegLE.mono ?_ hd)
  let f : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFun
  have e : nerve A = nerve fun v => f '' A v := by
    ext F
    constructor
    · rintro ⟨x, hx⟩; exact ⟨f x, fun v hv => Set.mem_image_of_mem f (hx v hv)⟩
    · rintro ⟨x, hx⟩
      refine ⟨f.symm x, fun v hv => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hx v hv
      rwa [f.symm_apply_apply]
  rw [e]
  exact regLE_nerve (inc_orderSign o) _ _ fun v => (hA v).linear_image f.toLinearMap

end Nerve

section Helly

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)] {E : Type*}

/-- The colourful Helly theorem with tolerance one for all families of sets whose nerve is
`d`-Leray over some field, for example for good covers in `ℝᵈ`. -/
theorem colourful_helly_of_isLeray [DecidableEq ((i : ι) × κ i)] [Nonempty E] (k : Type*) [Field k]
    {d : ℕ} (hι : Fintype.card ι = (d + 3) ^ 2 / 4) (𝓕 : ∀ i, κ i → Set E)
    (hL : IsLeray k (nerve fun a : (i : ι) × κ i => 𝓕 a.1 a.2) d)
    (h : ∀ s : ∀ i, κ i, ∃ j, ∃ x, ∀ i ≠ j, x ∈ 𝓕 i (s i)) :
    ∃ i x, ∀ a b, x ∉ 𝓕 i a → x ∉ 𝓕 i b → a = b := by
  classical
  by_cases hne : ∀ i, Nonempty (κ i)
  · set K := nerve fun a : (i : ι) × κ i => 𝓕 a.1 a.2 with hK
    have hKd : Down K := down_nerve _
    have hm : 1 ≤ (d + 3) ^ 2 / 4 := by
      rw [Nat.one_le_div_iff (by norm_num)]
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 3 d) 2)
    obtain ⟨i, η, ⟨x, hx⟩, h1, h2⟩ := kalai_meshulam_partition (k := k)
      (fun a : (i : ι) × κ i => a.1) (down_tolerance hKd 1) (n := (d + 3) ^ 2 / 4 - 1) (by omega)
      (isLeray_iff_lerayNumber_le.mpr (theorem_two hKd hL)) fun F hF => by
        let s : ∀ i, κ i := fun i =>
          if h : ∃ a : κ i, (⟨i, a⟩ : (i : ι) × κ i) ∈ F then h.choose else (hne i).some
        have hs : ∀ a ∈ F, a.2 = s a.1 := by
          rintro ⟨i, a⟩ ha
          have h1 : ∃ a : κ i, (⟨i, a⟩ : (i : ι) × κ i) ∈ F := ⟨a, ha⟩
          have h2 : s i = h1.choose := dite_eq_left h1
          have h3 := hF _ ha _ h1.choose_spec rfl
          rw [h2]
          exact eq_of_heq (Sigma.mk.inj h3).2
        obtain ⟨j, x, hx⟩ := h s
        refine ⟨F.filter fun a => a.1 ≠ j, ⟨x, fun a ha => ?_⟩, filter_subset _ _, ?_⟩
        · obtain ⟨h1, h2⟩ := mem_filter.mp ha
          change x ∈ 𝓕 a.1 a.2
          rw [hs a h1]; exact hx _ h2
        · refine card_le_one.mpr fun a ha b hb => ?_
          simp only [mem_sdiff, mem_filter, not_and, not_not] at ha hb
          exact hF a ha.1 b hb.1 ((ha.2 ha.1).trans (hb.2 hb.1).symm)
    refine ⟨i, x, fun a b ha hb => ?_⟩
    have h3 : ∀ a, x ∉ 𝓕 i a →
        (⟨i, a⟩ : (i : ι) × κ i) ∈ univ.filter (fun a : (i : ι) × κ i => a.1 = i) \ η :=
      fun a ha => mem_sdiff.mpr ⟨by simp, fun h4 => ha (hx _ h4)⟩
    exact eq_of_heq (Sigma.mk.inj (card_le_one.mp h2 _ (h3 a ha) _ (h3 b hb))).2
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Classical.arbitrary E, fun a => (hi.false a).elim⟩

/-- **The colourful Helly theorem with tolerance one.** Let `m = ⌊(d + 3)² / 4⌋` and let
`𝓕 1, …, 𝓕 m` be finite families of convex sets in a real vector space of dimension `d`. Suppose
that among any `m` sets, one from each family, there are `m - 1` with a common point. Then there are
an `i` and a point that lies in all members of `𝓕 i` except at most one. -/
theorem colourful_helly [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hι : Fintype.card ι = (Module.finrank ℝ E + 3) ^ 2 / 4) (𝓕 : ∀ i, κ i → Set E)
    (hconv : ∀ i a, Convex ℝ (𝓕 i a))
    (h : ∀ s : ∀ i, κ i, ∃ j, ∃ x, ∀ i ≠ j, x ∈ 𝓕 i (s i)) :
    ∃ i x, ∀ a b, x ∉ 𝓕 i a → x ∉ 𝓕 i b → a = b := by
  classical
  exact colourful_helly_of_isLeray ℚ hι 𝓕 (isLeray_nerve le_rfl _ fun a => hconv a.1 a.2) h

end Helly

end ToleranceOneLeray
