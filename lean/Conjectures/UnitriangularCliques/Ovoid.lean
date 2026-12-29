import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Partial ovoids of the symplectic quadrangle and an affine chart

A partial ovoid of `W(3,q)` is a set of points of projective three-space, no two of which are
orthogonal for a nondegenerate alternating form. The largest size is one more than the largest
size of a pairwise nonorthogonal set in the chart of points `(1, u, v, w)`.
-/

namespace UnitriangularCliques

open Finset

/-- The largest size of a finite set whose distinct elements are pairwise in relation `r`. -/
noncomputable def pairMax {α : Type*} (r : α → α → Prop) : ℕ :=
  sSup {m | ∃ I : Finset α, (I : Set α).Pairwise r ∧ I.card = m}

section pairMax

variable {α : Type*} [Finite α]

theorem exists_pairMax (r : α → α → Prop) :
    ∃ I : Finset α, (I : Set α).Pairwise r ∧ I.card = pairMax r := by
  have := Fintype.ofFinite α
  have hne : {m | ∃ I : Finset α, (I : Set α).Pairwise r ∧ I.card = m}.Nonempty :=
    ⟨0, ∅, by simp, rfl⟩
  refine Nat.sSup_mem hne ⟨Fintype.card α, ?_⟩
  rintro _ ⟨I, -, rfl⟩
  exact card_le_univ I

theorem card_le_pairMax {r : α → α → Prop} {I : Finset α} (h : (I : Set α).Pairwise r) :
    I.card ≤ pairMax r := by
  have := Fintype.ofFinite α
  refine le_csSup ⟨Fintype.card α, ?_⟩ ⟨I, h, rfl⟩
  rintro _ ⟨I, -, rfl⟩
  exact card_le_univ I

end pairMax

variable {F : Type*} [Field F]

/-- The standard nondegenerate alternating form on a four-dimensional space, in the coordinates
`(s, u, v, w)`. -/
def symp (x y : Fin 4 → F) : F := x 3 * y 0 - x 0 * y 3 + x 1 * y 2 - x 2 * y 1

/-- The largest size `μ` of a partial ovoid of the symplectic quadrangle `W(3,q)`: a set of
projective points, no two of which are orthogonal. -/
noncomputable def ovoidNumber (F : Type*) [Field F] : ℕ :=
  pairMax fun p q : Projectivization F (Fin 4 → F) => symp p.rep q.rep ≠ 0

/-- The alternating form on the representatives `(1, u, v, w)`. -/
def chartForm (x y : F × F × F) : F := x.2.2 - y.2.2 + x.1 * y.2.1 - x.2.1 * y.1

/-- The largest pairwise nonorthogonal set in the affine chart. -/
noncomputable def chartNumber (F : Type*) [Field F] : ℕ :=
  pairMax fun x y : F × F × F => chartForm x y ≠ 0

theorem symp_self (x : Fin 4 → F) : symp x x = 0 := by unfold symp; ring

theorem symp_neg_swap (x y : Fin 4 → F) : symp x y = - symp y x := by unfold symp; ring

theorem symp_smul_left (c : F) (x y : Fin 4 → F) : symp (c • x) y = c * symp x y := by
  simp only [symp, Pi.smul_apply, smul_eq_mul]; ring

theorem symp_smul_right (c : F) (x y : Fin 4 → F) : symp x (c • y) = c * symp x y := by
  simp only [symp, Pi.smul_apply, smul_eq_mul]; ring

theorem symp_add_left (x y z : Fin 4 → F) : symp (x + y) z = symp x z + symp y z := by
  simp only [symp, Pi.add_apply]; ring

theorem symp_add_right (x y z : Fin 4 → F) : symp x (y + z) = symp x y + symp x z := by
  simp only [symp, Pi.add_apply]; ring

theorem symp_sub_right (x y z : Fin 4 → F) : symp x (y - z) = symp x y - symp x z := by
  simp only [symp, Pi.sub_apply]; ring

/-- The form is nondegenerate. -/
theorem exists_symp_ne_zero {x : Fin 4 → F} (hx : x ≠ 0) : ∃ y, symp x y ≠ 0 := by
  by_contra! h
  apply hx
  ext i
  fin_cases i
  · simpa [symp] using h ![0, 0, 0, -1]
  · simpa [symp] using h ![0, 0, 1, 0]
  · simpa [symp] using h ![0, -1, 0, 0]
  · simpa [symp] using h ![1, 0, 0, 0]

theorem exists_symp_ne_zero_two {x y : Fin 4 → F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z, symp x z ≠ 0 ∧ symp y z ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_symp_ne_zero hx
  obtain ⟨b, hb⟩ := exists_symp_ne_zero hy
  by_cases h1 : symp y a = 0
  · by_cases h2 : symp x b = 0
    · exact ⟨a + b, by simp [symp_add_right, h2, ha], by simp [symp_add_right, h1, hb]⟩
    · exact ⟨b, h2, hb⟩
  · exact ⟨a, ha, h1⟩

/-- A symplectic transvection moves a vector to any vector not orthogonal to it. -/
theorem exists_isometry_of_ne_zero {x y : Fin 4 → F} (h : symp x y ≠ 0) :
    ∃ g : (Fin 4 → F) →ₗ[F] (Fin 4 → F), (∀ a b, symp (g a) (g b) = symp a b) ∧ g x = y := by
  let g : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
    { toFun := fun a => a + ((symp x y)⁻¹ * symp a (x - y)) • (x - y)
      map_add' := fun a b => by
        rw [symp_add_left, mul_add, add_smul]; abel
      map_smul' := fun c a => by
        rw [symp_smul_left, RingHom.id_apply, smul_add, smul_smul]; congr 2; ring }
  have hg : ∀ a, g a = a + ((symp x y)⁻¹ * symp a (x - y)) • (x - y) := fun _ => rfl
  refine ⟨g, fun a b => ?_, ?_⟩
  · rw [hg, hg]
    simp only [symp_add_left, symp_add_right, symp_smul_left, symp_smul_right, symp_self]
    rw [symp_neg_swap (x - y) b]
    ring
  · rw [hg, symp_sub_right, symp_self, zero_sub, mul_neg, inv_mul_cancel₀ h]
    simp

/-- The symplectic group is transitive on nonzero vectors. -/
theorem exists_isometry {x y : Fin 4 → F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : (Fin 4 → F) →ₗ[F] (Fin 4 → F), (∀ a b, symp (g a) (g b) = symp a b) ∧ g x = y := by
  obtain ⟨z, hz, hz'⟩ := exists_symp_ne_zero_two hx hy
  obtain ⟨g, hg, hgx⟩ := exists_isometry_of_ne_zero hz
  obtain ⟨g', hg', hgx'⟩ := exists_isometry_of_ne_zero (x := z) (y := y)
    (by rw [symp_neg_swap]; exact neg_ne_zero.2 hz')
  exact ⟨g' ∘ₗ g, fun a b => by simp [hg, hg'], by simp [hgx, hgx']⟩

theorem chartForm_eq_symp (x y : F × F × F) :
    chartForm x y = symp ![1, x.1, x.2.1, x.2.2] ![1, y.1, y.2.1, y.2.2] := by
  simp [chartForm, symp]

theorem chartForm_self (x : F × F × F) : chartForm x x = 0 := by unfold chartForm; ring

/-- Orthogonality does not depend on the representatives of the points. -/
theorem symp_rep_mk_ne_zero_iff {x y : Fin 4 → F} (hx : x ≠ 0) (hy : y ≠ 0) :
    symp (Projectivization.mk F x hx).rep (Projectivization.mk F y hy).rep ≠ 0 ↔
      symp x y ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F x hx
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep F y hy
  rw [← ha, ← hb, Units.smul_def, Units.smul_def, symp_smul_left, symp_smul_right]
  simp

section Finite

variable [Finite F]

/-- The largest partial ovoid has exactly one point more than the largest set in the chart. -/
theorem ovoidNumber_eq : ovoidNumber F = chartNumber F + 1 := by
  classical
  apply le_antisymm
  · obtain ⟨O, hO, hc⟩ := exists_pairMax
      fun p q : Projectivization F (Fin 4 → F) => symp p.rep q.rep ≠ 0
    change O.card = ovoidNumber F at hc
    rw [← hc]
    rcases O.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · simp
    have he : (![0, 0, 0, 1] : Fin 4 → F) ≠ 0 := by
      intro h; simpa using congrFun h 3
    obtain ⟨g, hg, hgp⟩ := exists_isometry p₀.rep_nonzero he
    have h0 : ∀ p ∈ O.erase p₀, g p.rep 0 ≠ 0 := by
      intro p hp
      obtain ⟨hne, hpO⟩ := mem_erase.1 hp
      have : symp p.rep p₀.rep ≠ 0 := hO hpO hp₀ hne
      rw [← hg, hgp] at this
      simpa [symp] using this
    let f : Projectivization F (Fin 4 → F) → F × F × F := fun p =>
      (g p.rep 1 / g p.rep 0, g p.rep 2 / g p.rep 0, g p.rep 3 / g p.rep 0)
    have hf : ∀ p ∈ O.erase p₀, ∀ q ∈ O.erase p₀, p ≠ q → chartForm (f p) (f q) ≠ 0 := by
      intro p hp q hq hpq
      have h1 := h0 p hp
      have h2 := h0 q hq
      have h3 := hO (mem_of_mem_erase hp) (mem_of_mem_erase hq) hpq
      have h4 : chartForm (f p) (f q) = symp p.rep q.rep / (g p.rep 0 * g q.rep 0) := by
        rw [← hg p.rep q.rep]
        simp only [chartForm, f, symp]
        field_simp
      rw [h4]
      exact div_ne_zero h3 (mul_ne_zero h1 h2)
    have hinj : Set.InjOn f (O.erase p₀ : Finset _) := by
      intro p hp q hq h
      by_contra hne
      exact hf p hp q hq hne (by rw [h, chartForm_self])
    have h5 : ((O.erase p₀).image f).card ≤ chartNumber F := by
      refine card_le_pairMax ?_
      rw [coe_image]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
      exact hf p hp q hq (fun e => hne (e ▸ rfl))
    rw [card_image_of_injOn hinj, card_erase_of_mem hp₀] at h5
    omega
  · obtain ⟨T, hT, hc⟩ := exists_pairMax fun x y : F × F × F => chartForm x y ≠ 0
    change T.card = chartNumber F at hc
    let v : F × F × F → Fin 4 → F := fun x => ![1, x.1, x.2.1, x.2.2]
    have hv : ∀ x, v x ≠ 0 := by
      intro x h; simpa [v] using congrFun h 0
    have he : (![0, 0, 0, 1] : Fin 4 → F) ≠ 0 := by
      intro h; simpa using congrFun h 3
    let f : F × F × F → Projectivization F (Fin 4 → F) := fun x => Projectivization.mk F (v x) (hv x)
    let p₀ := Projectivization.mk F _ he
    have h1 : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → symp (f x).rep (f y).rep ≠ 0 := by
      intro x hx y hy hxy
      rw [symp_rep_mk_ne_zero_iff, ← chartForm_eq_symp]
      exact hT hx hy hxy
    have h2 : ∀ x, symp (f x).rep p₀.rep ≠ 0 := by
      intro x
      rw [symp_rep_mk_ne_zero_iff]
      simp [symp, v]
    have h3 : p₀ ∉ T.image f := by
      intro h
      obtain ⟨x, -, hx⟩ := mem_image.1 h
      apply h2 x
      rw [hx, symp_self]
    have hinj : Set.InjOn f (T : Set _) := by
      intro x hx y hy h
      by_contra hne
      exact h1 x hx y hy hne (by rw [h, symp_self])
    have h4 : (insert p₀ (T.image f)).card ≤ ovoidNumber F := by
      refine card_le_pairMax ?_
      rw [coe_insert, Set.pairwise_insert]
      refine ⟨?_, ?_⟩
      · rw [coe_image]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
        exact h1 x hx y hy (fun e => hne (e ▸ rfl))
      · intro q hq _
        rw [coe_image] at hq
        obtain ⟨x, -, rfl⟩ := hq
        exact ⟨by rw [symp_neg_swap]; exact neg_ne_zero.2 (h2 x), h2 x⟩
    rw [card_insert_of_notMem h3, card_image_of_injOn hinj, hc] at h4
    exact h4

end Finite

section Fintype

variable [Fintype F]

/-- The elementary affine bound `μ - 1 ≤ q²`. -/
theorem chartNumber_le : chartNumber F ≤ Fintype.card F ^ 2 := by
  classical
  obtain ⟨T, hT, hc⟩ := exists_pairMax fun x y : F × F × F => chartForm x y ≠ 0
  change T.card = chartNumber F at hc
  rw [← hc]
  have hinj : Set.InjOn (fun x : F × F × F => (x.1, x.2.2 - x.1 * x.2.1)) (T : Set _) := by
    intro x hx y hy h
    by_contra hne
    simp only [Prod.mk.injEq] at h
    refine hT hx hy hne ?_
    unfold chartForm
    linear_combination h.2 + (x.2.1 + y.2.1) * h.1
  calc T.card = (T.image fun x : F × F × F => (x.1, x.2.2 - x.1 * x.2.1)).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (F × F) := card_le_univ _
    _ = _ := by rw [Fintype.card_prod, sq]

/-- In characteristic two there is an ovoid. -/
theorem chartNumber_of_char_two [CharP F 2] : chartNumber F = Fintype.card F ^ 2 := by
  classical
  refine le_antisymm chartNumber_le ?_
  -- an element outside the image of `x ↦ x² + x`
  obtain ⟨c, hc⟩ : ∃ c : F, ∀ x : F, x ^ 2 + x ≠ c := by
    by_contra! h
    have hs : Function.Surjective fun x : F => x ^ 2 + x := fun c => h c
    have hi := (Finite.injective_iff_surjective.2 hs) (a₁ := 0) (a₂ := 1) (by
      simp [CharTwo.add_self_eq_zero])
    exact zero_ne_one hi
  let f : F × F → F × F × F := fun p => (p.1, p.2, p.1 ^ 2 + p.1 * p.2 + c * p.2 ^ 2)
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hkey : ∀ x y : F × F, x ≠ y → chartForm (f x) (f y) ≠ 0 := by
    intro x y hxy h0
    have h1 : (x.1 - y.1) ^ 2 + (x.1 - y.1) * (x.2 - y.2) + c * (x.2 - y.2) ^ 2 = 0 := by
      have h0' : x.1 ^ 2 + x.1 * x.2 + c * x.2 ^ 2 - (y.1 ^ 2 + y.1 * y.2 + c * y.2 ^ 2)
        + x.1 * y.2 - x.2 * y.1 = 0 := h0
      linear_combination h0' + (y.1 ^ 2 - x.1 * y.1 + y.1 * y.2 + c * y.2 ^ 2 - c * x.2 * y.2
        - x.1 * y.2) * h2
    by_cases hb : x.2 - y.2 = 0
    · rw [hb] at h1
      have ha : x.1 - y.1 = 0 := by simpa using h1
      exact hxy (Prod.ext (sub_eq_zero.1 ha) (sub_eq_zero.1 hb))
    · refine hc ((x.1 - y.1) / (x.2 - y.2)) ?_
      field_simp
      linear_combination h1 - c * (x.2 - y.2) ^ 2 * h2
  have h3 : (univ.image f).card ≤ chartNumber F := by
    refine card_le_pairMax ?_
    rw [coe_image]
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    exact hkey x y (fun e => hne (e ▸ rfl))
  rwa [card_image_of_injective _ hf, card_univ, Fintype.card_prod, ← sq] at h3

end Fintype

end UnitriangularCliques
