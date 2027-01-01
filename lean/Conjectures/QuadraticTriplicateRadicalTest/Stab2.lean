import Conjectures.QuadraticTriplicateRadicalTest.Stab

/-!
# The stability lemma for almost scalar degree-two maps

The lemma of `results/quadratic-triplicate-functions/RADICALS.md`: a degree-two map `K` with
`K 0 = 0` and `K z ∈ {0, ψ z}` for all but fewer than a quarter of the inputs is
`ℓ(z) ψ(z)`, possibly plus `ψ(p)` times the indicator of an affine subspace of codimension two
that misses zero and contains `p`.

The proof here is not the exterior-algebra argument of RADICALS.md. If every non-exceptional
input has a nice polar form, `assemble` applies. Otherwise `nice_or_hyperplane` gives a subgroup
of index two free of exceptions; on it `K` is scalar, and the analysis of the remaining coset
produces the correction term.
-/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

section stab2

variable {X Y : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Fintype X] [DecidableEq X]
  [AddCommGroup Y] [Module (ZMod 2) Y] [DecidableEq Y]

lemma isSub_univ : IsSub (univ : Finset X) := ⟨mem_univ _, fun _ _ _ _ => mem_univ _⟩

lemma IsSub.add_mem_of_two {H : Finset X} (hH : IsSub H) (hc : 2 * H.card = Fintype.card X)
    {a b : X} (ha : a ∉ H) (hb : b ∉ H) : a + b ∈ H :=
  hH.add_mem_of_index_two isSub_univ (subset_univ _) (by simpa using hc) (mem_univ _)
    (mem_univ _) ha hb

lemma IsSub.add_notMem {H : Finset X} (hH : IsSub H) {a b : X} (ha : a ∈ H) (hb : b ∉ H) :
    a + b ∉ H := by
  intro hab
  apply hb
  have := hH.2 _ ha _ hab
  rwa [← add_assoc, a2, zero_add] at this

lemma exists_notMem_of_card {H : Finset X} (hc : 2 * H.card = Fintype.card X) :
    ∃ z0, z0 ∉ H := by
  by_contra h
  push Not at h
  have : H = univ := eq_univ_of_forall h
  rw [this, card_univ] at hc
  have := Fintype.card_pos (α := X)
  omega

/-- A map additive on a subgroup of index two extends to a functional. -/
lemma IsSub.ext_index_two {H : Finset X} (hH : IsSub H) (hc : 2 * H.card = Fintype.card X)
    {z0 : X} (hz0 : z0 ∉ H) (f : X → ZMod 2) (hf : ∀ a ∈ H, ∀ b ∈ H, f (a + b) = f a + f b) :
    ∃ η : X →+ ZMod 2, ∀ t ∈ H, η t = f t := by
  classical
  let g : X → ZMod 2 := fun z => if z ∈ H then f z else f (z + z0)
  have hadd : ∀ a b, g (a + b) = g a + g b := by
    intro a b
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
    · simp [g, ha, hb, hH.2 _ ha _ hb, hf _ ha _ hb]
    · have h1 := hH.add_notMem ha hb
      have h2 := hH.add_mem_of_two hc hb hz0
      simp only [g, ha, hb, h1, ↓reduceIte]
      rw [add_assoc, hf _ ha _ h2]
    · have h1 : a + b ∉ H := by rw [add_comm]; exact hH.add_notMem hb ha
      have h2 := hH.add_mem_of_two hc ha hz0
      simp only [g, ha, hb, h1, ↓reduceIte]
      rw [add_right_comm, hf _ h2 _ hb]
    · have h1 := hH.add_mem_of_two hc ha hb
      have h2 := hH.add_mem_of_two hc ha hz0
      have h3 := hH.add_mem_of_two hc hb hz0
      simp only [g, ha, hb, h1, ↓reduceIte]
      rw [← hf _ h2 _ h3]
      congr 1
      rw [add_add_add_comm, a2, add_zero]
  exact ⟨AddMonoidHom.mk' g hadd, fun t ht => by simp [g, ht]⟩

variable (ψ : X →+ Y) (hψ : Function.Injective ψ)

include hψ in
/-- The correction term, from a subgroup of index two inside `H` on which the polar map of the
remaining coset vanishes. -/
lemma build_A {H : Finset X} (hH : IsSub H) (hHc : 2 * H.card = Fintype.card X)
    {h : X →+ ZMod 2} (hh : ∀ z, h z = 0 ↔ z ∈ H) {z0 : X} (hz0 : z0 ∉ H) (N : X →+ Y) (c : Y)
    (K1 : X → Y) (hvan : ∀ t ∈ H, K1 t = 0) (hcos : ∀ t ∈ H, K1 (z0 + t) = c + N t)
    (hD : 2 * (H.filter fun t => N t = 0).card = H.card) {t0 : X} (ht0 : t0 ∈ H)
    (hc0 : c + N t0 = 0) {t1 : X} (ht1 : t1 ∈ H) (hc1 : c + N t1 = ψ (z0 + t1)) :
    ∃ (β : X →+ ZMod 2) (b : ZMod 2) (p : X),
      (∃ z₁ z₂, h z₁ = 1 ∧ β z₁ = 0 ∧ h z₂ = 0 ∧ β z₂ = 1) ∧ h p = 1 ∧ β p = b ∧
        ∀ z, K1 z = if h z = 1 ∧ β z = b then ψ p else 0 := by
  classical
  set D0 := H.filter fun t => N t = 0 with hD0
  have hD0s : IsSub D0 := by
    refine ⟨mem_filter.2 ⟨hH.1, map_zero N⟩, fun a ha b hb => ?_⟩
    rw [mem_filter] at ha hb ⊢
    exact ⟨hH.2 _ ha.1 _ hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  have hD0H : D0 ⊆ H := filter_subset _ _
  have hh1 : ∀ z, z ∉ H → h z = 1 := fun z hz => zmod2_ne_zero fun h0 => hz ((hh z).1 h0)
  -- the functional detecting `D0` inside `H`
  let f : X → ZMod 2 := fun t => if t ∈ D0 then 0 else 1
  have hf : ∀ a ∈ H, ∀ b ∈ H, f (a + b) = f a + f b := by
    intro a ha b hb
    by_cases ha' : a ∈ D0 <;> by_cases hb' : b ∈ D0
    · simp [f, ha', hb', hD0s.2 _ ha' _ hb']
    · simp [f, ha', hb', hD0s.add_notMem ha' hb']
    · have : a + b ∉ D0 := by rw [add_comm]; exact hD0s.add_notMem hb' ha'
      simp [f, ha', hb', this]
    · have := hD0s.add_mem_of_index_two hH hD0H hD ha hb ha' hb'
      simp only [f, ha', hb', this, ↓reduceIte]; decide
  obtain ⟨η, hη⟩ := hH.ext_index_two hHc hz0 f hf
  have hcN : c = N t0 := eq_iff_add_eq_zero.2 hc0
  have hp0 : z0 + t1 ≠ 0 := by
    intro h0
    apply hz0
    have : z0 = t1 := eq_iff_add_eq_zero.2 h0
    rw [this]; exact ht1
  have hv : ψ (z0 + t1) ≠ 0 := psi_ne_zero ψ hψ hp0
  have h01 : t0 + t1 ∉ D0 := by
    intro hm
    rw [mem_filter] at hm
    apply hv
    rw [← hc1, hcN, ← map_add, hm.2]
  have h01H : t0 + t1 ∈ H := hH.2 _ ht0 _ ht1
  -- values on the coset
  have key : ∀ t ∈ H, K1 (z0 + t) = if t0 + t ∈ D0 then 0 else ψ (z0 + t1) := by
    intro t ht
    rw [hcos t ht, hcN, ← map_add]
    split_ifs with hm
    · exact (mem_filter.1 hm).2
    · have hs := hD0s.add_mem_of_index_two hH hD0H hD (hH.2 _ ht0 _ ht) h01H hm h01
      have e : t0 + t = (t0 + t1) + ((t0 + t) + (t0 + t1)) := by
        rw [← add_assoc, add_comm (t0 + t1) (t0 + t), add_assoc, a2, add_zero]
      rw [e, map_add, (mem_filter.1 hs).2, add_zero, ← hc1, hcN, map_add]
  set b : ZMod 2 := 1 + η t0 + η z0 with hb
  have hpH : z0 + t1 ∉ H := by rw [add_comm]; exact hH.add_notMem ht1 hz0
  have hηD : ∀ t ∈ H, (η t = 0 ↔ t ∈ D0) := by
    intro t ht
    rw [hη t ht]
    by_cases hm : t ∈ D0 <;> simp [f, hm]
  obtain ⟨t', ht'H, ht'D⟩ : ∃ t' ∈ H, t' ∉ D0 := by
    by_contra hcon
    push Not at hcon
    have : H ⊆ D0 := fun t ht => hcon t ht
    have := card_le_card this
    have : 0 < H.card := card_pos.2 ⟨0, hH.1⟩
    omega
  have hηt' : η t' = 1 := zmod2_ne_zero fun h0 => ht'D ((hηD t' ht'H).1 h0)
  refine ⟨η, b, z0 + t1, ?_, hh1 _ hpH, ?_, ?_⟩
  · have hz0' : h z0 = 1 := hh1 _ hz0
    have hz0t' : h (z0 + t') = 1 := hh1 _ (by rw [add_comm]; exact hH.add_notMem ht'H hz0)
    have ht'0 : h t' = 0 := (hh t').2 ht'H
    rcases zmod2_cases (η z0) with e | e
    · exact ⟨z0, t', hz0', e, ht'0, hηt'⟩
    · refine ⟨z0 + t', t', hz0t', ?_, ht'0, hηt'⟩
      rw [map_add, e, hηt']; decide
  · have h1 : η (t0 + t1) = 1 := zmod2_ne_zero fun h0 => h01 ((hηD _ h01H).1 h0)
    rw [map_add] at h1
    rw [hb, map_add]
    generalize η t0 = x at h1 ⊢
    generalize η t1 = y at h1 ⊢
    generalize η z0 = w
    revert x y w; decide
  · intro z
    by_cases hz : z ∈ H
    · rw [hvan z hz, (hh z).2 hz]
      simp
    · have hzt : z0 + z ∈ H := hH.add_mem_of_two hHc hz0 hz
      have ez : z = z0 + (z0 + z) := by rw [← add_assoc, a2, zero_add]
      have hhz := hh1 z hz
      have hmem : t0 + (z0 + z) ∈ H := hH.2 _ ht0 _ hzt
      have e2 : η z = η z0 + η (z0 + z) := by
        conv_lhs => rw [ez]
        rw [map_add]
      have hcond : η z = b ↔ t0 + (z0 + z) ∉ D0 := by
        rw [hb, e2]
        by_cases hm : t0 + (z0 + z) ∈ D0
        · have h0 : η (t0 + (z0 + z)) = 0 := (hηD _ hmem).2 hm
          rw [map_add] at h0
          simp only [hm, not_true_eq_false, iff_false]
          generalize η t0 = x at h0 ⊢
          generalize η (z0 + z) = y at h0 ⊢
          generalize η z0 = w
          revert x y w; decide
        · have h1 : η (t0 + (z0 + z)) = 1 := zmod2_ne_zero fun h0 => hm ((hηD _ hmem).1 h0)
          rw [map_add] at h1
          simp only [hm, not_false_eq_true, iff_true]
          generalize η t0 = x at h1 ⊢
          generalize η (z0 + z) = y at h1 ⊢
          generalize η z0 = w
          revert x y w; decide
      have hK := key _ hzt
      rw [← ez] at hK
      rw [hK]
      by_cases hm : t0 + (z0 + z) ∈ D0 <;> simp [hm, hhz, hcond]

end stab2

end QuadraticTriplicateRadicalTest
