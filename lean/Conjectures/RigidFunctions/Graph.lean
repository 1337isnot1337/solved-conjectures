import Conjectures.RigidFunctions.Basic
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Connected.Clopen

/-!
# Isometries between graphs and the recession cone

An isometry between two graphs extends to the whole space. Such an extension maps the region above
one graph to the region above or below the other one. So its linear part maps the recession cone of
the first epigraph to plus or minus the second one.
-/

open Filter Topology Set
open scoped RealInnerProductSpace

namespace RigidFunctions

section Extension

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Two families with the same inner products differ by a linear isometry of the whole space. -/
lemma exists_linearIsometryEquiv_of_inner_eq {ι : Type*} (v w : ι → W)
    (h : ∀ i j, ⟪v i, v j⟫ = ⟪w i, w j⟫) : ∃ A : W ≃ₗᵢ[ℝ] W, ∀ i, A (v i) = w i := by
  let Lv := Finsupp.linearCombination ℝ v
  let Lw := Finsupp.linearCombination ℝ w
  have hn : ∀ c, ‖Lv c‖ = ‖Lw c‖ := fun c => by
    have : ⟪Lv c, Lv c⟫ = ⟪Lw c, Lw c⟫ := by
      simp only [Lv, Lw, Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
        inner_smul_left, inner_smul_right, h]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  obtain ⟨r, hr⟩ := Lv.rangeRestrict.exists_rightInverse_of_surjective Lv.range_rangeRestrict
  have hr' : ∀ y, Lv (r y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hr y)
  let g : LinearMap.range Lv →ₗᵢ[ℝ] W := ⟨Lw ∘ₗ r, fun y => by
    rw [LinearMap.comp_apply, ← hn, hr']; rfl⟩
  refine ⟨LinearIsometryEquiv.ofSurjective g.extend
    (LinearMap.injective_iff_surjective.1 g.extend.injective), fun i => ?_⟩
  have hi : v i ∈ LinearMap.range Lv := ⟨Finsupp.single i 1, by simp [Lv]⟩
  have h1 : g.extend (v i) = Lw (r ⟨v i, hi⟩) := g.extend_apply ⟨v i, hi⟩
  have h2 : ‖Lw (r ⟨v i, hi⟩ - Finsupp.single i 1)‖ = 0 := by
    rw [← hn, map_sub, hr']; simp [Lv]
  rw [map_sub, norm_eq_zero, sub_eq_zero] at h2
  simp only [LinearIsometryEquiv.coe_ofSurjective]
  rw [h1, h2]
  simp [Lw]

/-- An isometry between two subsets of a Euclidean space extends to the whole space. -/
theorem exists_extension {S T : Set W} (e : S ≃ᵢ T) :
    ∃ (A : W ≃ₗᵢ[ℝ] W) (τ : W), ∀ p, p ∈ S ↔ A p + τ ∈ T := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, h₀⟩
  · refine ⟨.refl ℝ W, 0, fun p => ⟨fun h => h.elim, fun h => (e.symm ⟨_, h⟩).2.elim⟩⟩
  have hd : ∀ s t : S, ‖(e s : W) - e t‖ = ‖(s : W) - t‖ := fun s t => by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact e.dist_eq s t
  obtain ⟨A, hA⟩ := exists_linearIsometryEquiv_of_inner_eq (fun s : S => (s : W) - p₀)
    (fun s : S => (e s : W) - e ⟨p₀, h₀⟩) (fun s t => by
      rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
        real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
      simp only [sub_sub_sub_cancel_right, hd])
  have key : ∀ s : S, A s + ((e ⟨p₀, h₀⟩ : W) - A p₀) = e s := fun s => by
    have := hA s
    rw [map_sub, sub_eq_iff_eq_add] at this
    rw [this]; abel
  refine ⟨A, e ⟨p₀, h₀⟩ - A p₀, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · rw [key ⟨p, hp⟩]; exact (e _).2
  · obtain ⟨s, hs⟩ := e.surjective ⟨_, hp⟩
    have h1 := key s
    rw [hs] at h1
    have h2 : (s : W) = p := A.injective (add_right_cancel h1)
    exact h2 ▸ s.2

omit [FiniteDimensional ℝ W] in
/-- An affine isometry of the whole space that carries `S` onto `T` restricts to `S ≃ᵢ T`. -/
lemma nonempty_isometryEquiv {S T : Set W} (A : W ≃ₗᵢ[ℝ] W) (τ : W)
    (h : ∀ p, p ∈ S ↔ A p + τ ∈ T) : Nonempty (S ≃ᵢ T) := by
  let φ : W ≃ᵢ W := A.toIsometryEquiv.trans (IsometryEquiv.addRight τ)
  have hφ : ∀ p, φ p = A p + τ := fun _ => rfl
  refine ⟨⟨⟨fun p => ⟨φ p, (h p).1 p.2⟩, fun q => ⟨φ.symm q, (h _).2 ?_⟩, fun p => ?_, fun q => ?_⟩,
    fun p q => ?_⟩⟩
  · rw [← hφ, φ.apply_symm_apply]; exact q.2
  · exact Subtype.ext (φ.symm_apply_apply _)
  · exact Subtype.ext (φ.apply_symm_apply _)
  · exact φ.isometry.edist_eq p q

end Extension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The epigraph of `f`. -/
def epi (f : E → ℝ) : Set (Sp E) := {p | f p.fst ≤ p.snd}

omit [InnerProductSpace ℝ E] in
lemma isClosed_epi {f : E → ℝ} (hf : Continuous f) : IsClosed (epi f) :=
  isClosed_le (by fun_prop) (by fun_prop)

/-- The recession cone of the epigraph of a continuous function. -/
def recCone (f : E → ℝ) (hf : Continuous f) : ProperCone ℝ (Sp E) where
  carrier := {u | ∀ p ∈ epi f, ∀ s : ℝ, 0 ≤ s → p + s • u ∈ epi f}
  add_mem' {u v} hu hv p hp s hs := by
    rw [smul_add, ← add_assoc]; exact hv _ (hu p hp s hs) s hs
  zero_mem' p hp s hs := by simpa using hp
  smul_mem' r u hu p hp s hs := by
    change p + s • ((r : ℝ) • u) ∈ epi f
    rw [smul_smul]; exact hu p hp _ (mul_nonneg hs r.2)
  isClosed' := by
    have : {u | ∀ p ∈ epi f, ∀ s : ℝ, 0 ≤ s → p + s • u ∈ epi f} =
        ⋂ p ∈ epi f, ⋂ s : ℝ, ⋂ _ : 0 ≤ s, {u | p + s • u ∈ epi f} := by ext; simp
    change IsClosed {u | ∀ p ∈ epi f, ∀ s : ℝ, 0 ≤ s → p + s • u ∈ epi f}
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_iInter fun s => isClosed_iInter fun _ =>
      (isClosed_epi hf).preimage (by fun_prop)

lemma mem_recCone {f : E → ℝ} {hf : Continuous f} {u : Sp E} :
    u ∈ recCone f hf ↔ ∀ p ∈ epi f, ∀ s : ℝ, 0 ≤ s → p + s • u ∈ epi f := Iff.rfl

lemma vertical_mem_recCone {f : E → ℝ} (hf : Continuous f) : pt 0 1 ∈ recCone f hf := by
  intro p hp s hs
  change f (p.fst + s • (0 : E)) ≤ p.snd + s * 1
  rw [smul_zero, add_zero, mul_one]
  exact le_add_of_le_of_nonneg hp hs

/-- An isometry between graphs maps the region above the first graph to the region above or below the
second one. -/
lemma above_or_below {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) (φ : Sp E ≃ₜ Sp E)
    (h : ∀ p, p ∈ graph f ↔ φ p ∈ graph g) :
    (∀ p, f p.fst < p.snd ↔ g (φ p).fst < (φ p).snd) ∨
      (∀ p, f p.fst < p.snd ↔ (φ p).snd < g (φ p).fst) := by
  have hc : ∀ s : Set ℝ, IsPreconnected s →
      IsPreconnected ((fun q : E × ℝ => φ (pt q.1 (f q.1 + q.2))) '' (univ ×ˢ s)) := fun s hs =>
    (isPreconnected_univ.prod hs).image _ (by fun_prop)
  have hU : IsOpen {p : Sp E | g p.fst < p.snd} := isOpen_lt (by fun_prop) (by fun_prop)
  have hV : IsOpen {p : Sp E | p.snd < g p.fst} := isOpen_lt (by fun_prop) (by fun_prop)
  have hd : Disjoint {p : Sp E | g p.fst < p.snd} {p : Sp E | p.snd < g p.fst} :=
    disjoint_left.2 fun p (h1 : g p.fst < p.snd) (h2 : p.snd < g p.fst) => lt_asymm h1 h2
  have hne : ∀ p : Sp E, p.snd ≠ f p.fst → g (φ p).fst < (φ p).snd ∨ (φ p).snd < g (φ p).fst :=
    fun p hp => (lt_or_gt_of_ne fun h' => hp ((h p).2 h'.symm))
  have hsplit : ∀ s : Set ℝ, IsPreconnected s → (0 : ℝ) ∉ s →
      (∀ p : Sp E, p.snd - f p.fst ∈ s → g (φ p).fst < (φ p).snd) ∨
        (∀ p : Sp E, p.snd - f p.fst ∈ s → (φ p).snd < g (φ p).fst) := by
    intro s hs h0
    have hmem : ∀ p : Sp E, p.snd - f p.fst ∈ s →
        φ p ∈ (fun q : E × ℝ => φ (pt q.1 (f q.1 + q.2))) '' (univ ×ˢ s) := fun p hp =>
      ⟨(p.fst, p.snd - f p.fst), ⟨trivial, hp⟩, congrArg φ (sp_ext rfl (add_sub_cancel _ _))⟩
    refine ((hc s hs).subset_or_subset hU hV hd ?_).imp (fun H p hp => H (hmem p hp))
      (fun H p hp => H (hmem p hp))
    rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
    refine hne _ fun h' => h0 ?_
    have : f x + t = f x := h'
    rwa [show t = 0 by linarith] at ht
  have h1 := hsplit (Ioi 0) isPreconnected_Ioi (by simp)
  have h2 := hsplit (Iio 0) isPreconnected_Iio (by simp)
  simp only [mem_Ioi, sub_pos, mem_Iio, sub_neg] at h1 h2
  have hsurj : ∀ q, ∃ p, φ p = q := φ.surjective
  have heq : ∀ p : Sp E, p.snd = f p.fst → (φ p).snd = g (φ p).fst := fun p hp => (h p).1 hp
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · obtain ⟨p, hp⟩ := hsurj (pt 0 (g 0 - 1))
    have : (φ p).snd < g (φ p).fst := by rw [hp]; exact sub_one_lt (g 0)
    rcases lt_trichotomy p.snd (f p.fst) with h3 | h3 | h3
    · exact absurd this (lt_asymm (h2 p h3))
    · exact absurd (heq p h3) this.ne
    · exact absurd this (lt_asymm (h1 p h3))
  · left
    refine fun p => ⟨h1 p, fun hp => ?_⟩
    rcases lt_trichotomy p.snd (f p.fst) with h3 | h3 | h3
    · exact absurd hp (lt_asymm (h2 p h3))
    · exact absurd (heq p h3) hp.ne'
    · exact h3
  · right
    refine fun p => ⟨h1 p, fun hp => ?_⟩
    rcases lt_trichotomy p.snd (f p.fst) with h3 | h3 | h3
    · exact absurd hp (lt_asymm (h2 p h3))
    · exact absurd (heq p h3) hp.ne
    · exact h3
  · obtain ⟨p, hp⟩ := hsurj (pt 0 (g 0 + 1))
    have : g (φ p).fst < (φ p).snd := by rw [hp]; exact lt_add_one (g 0)
    rcases lt_trichotomy p.snd (f p.fst) with h3 | h3 | h3
    · exact absurd this (lt_asymm (h2 p h3))
    · exact absurd (heq p h3) this.ne'
    · exact absurd this (lt_asymm (h1 p h3))

/-- **Lemma 1.** The linear part of an isometry between graphs maps the recession cone of the first
epigraph onto plus or minus the second one. -/
theorem recCone_map {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) (A : Sp E ≃ₗᵢ[ℝ] Sp E)
    (τ : Sp E) (h : ∀ p, p ∈ graph f ↔ A p + τ ∈ graph g) :
    (∀ u, u ∈ recCone f hf ↔ A u ∈ recCone g hg) ∨
      (∀ u, u ∈ recCone f hf ↔ -A u ∈ recCone g hg) := by
  let φ : Sp E ≃ₜ Sp E := A.toHomeomorph.trans (Homeomorph.addRight τ)
  have hφ : ∀ p, φ p = A p + τ := fun _ => rfl
  have hadd : ∀ p u (s : ℝ), φ (p + s • u) = φ p + s • A u := fun p u s => by
    simp only [hφ, map_add, map_smul]; abel
  have hgr : ∀ p, p.snd = f p.fst ↔ (φ p).snd = g (φ p).fst := h
  rcases above_or_below hf hg φ h with h1 | h1
  · left
    have he : ∀ p, p ∈ epi f ↔ φ p ∈ epi g := fun p => by
      change f p.fst ≤ p.snd ↔ g (φ p).fst ≤ (φ p).snd
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, eq_comm (a := f _), hgr, eq_comm (a := g _)]
    refine fun u => ⟨fun hu q hq s hs => ?_, fun hu p hp s hs => ?_⟩
    · obtain ⟨p, rfl⟩ := φ.surjective q
      rw [← hadd, ← he]; exact hu p ((he p).2 hq) s hs
    · rw [he, hadd]; exact hu _ ((he p).1 hp) s hs
  · right
    -- strictly above `f` corresponds to strictly below `g`
    have hb : ∀ p, p.snd < f p.fst ↔ g (φ p).fst < (φ p).snd := fun p => by
      have h2 := h1 p
      have h3 := hgr p
      constructor
      · intro h4
        rcases lt_trichotomy (φ p).snd (g (φ p).fst) with h5 | h5 | h5
        · exact absurd (h2.2 h5) (lt_asymm h4)
        · exact absurd (h3.2 h5) h4.ne
        · exact h5
      · intro h4
        rcases lt_trichotomy p.snd (f p.fst) with h5 | h5 | h5
        · exact h5
        · exact absurd (h3.1 h5) h4.ne'
        · exact absurd (h2.1 h5) (lt_asymm h4)
    -- it suffices to test the recession property on strict inequalities
    have strict : ∀ (F : E → ℝ) (hF : Continuous F) (u : Sp E), u ∈ recCone F hF ↔
        ∀ p : Sp E, F p.fst < p.snd → ∀ s : ℝ, 0 ≤ s → F (p + s • u).fst ≤ (p + s • u).snd := by
      refine fun F hF u => ⟨fun hu p hp s hs => hu p hp.le s hs, fun hu p hp s hs => ?_⟩
      change F (p + s • u).fst ≤ (p + s • u).snd
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h2 : F (p + ε • pt 0 1).fst < (p + ε • pt 0 1).snd := by
        change F (p.fst + ε • (0 : E)) < p.snd + ε * 1
        have hp' : F p.fst ≤ p.snd := hp
        rw [smul_zero, add_zero, mul_one]; linarith
      have h3 := hu _ h2 s hs
      have h4 : p + ε • pt 0 1 + s • u = p + s • u + ε • pt 0 1 := by abel
      rw [h4] at h3
      change F ((p + s • u).fst + ε • (0 : E)) ≤ (p + s • u).snd + ε * 1 at h3
      rwa [smul_zero, add_zero, mul_one] at h3
    intro u
    rw [strict f hf, strict g hg]
    constructor
    · intro hu q hq s hs
      obtain ⟨p, rfl⟩ := φ.surjective q
      by_contra! hcon
      have h2 : φ p + s • -A u = φ (p + s • -u) := by rw [hadd, map_neg]
      rw [h2, ← h1] at hcon
      have h3 := hu _ hcon s hs
      have h4 : p + s • -u + s • u = p := by rw [smul_neg]; abel
      rw [h4] at h3
      exact absurd h3 (not_le.2 ((hb p).2 hq))
    · intro hu p hp s hs
      by_contra! hcon
      rw [hb, hadd] at hcon
      have h3 := hu _ hcon s hs
      have h4 : φ p + s • A u + s • -A u = φ p := by rw [smul_neg]; abel
      rw [h4] at h3
      exact absurd h3 (not_le.2 ((h1 p).1 hp))

end RigidFunctions
