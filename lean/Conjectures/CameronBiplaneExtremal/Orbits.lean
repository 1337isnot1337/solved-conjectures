import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The point set and the blocks of type 1

`K ⊆ F` are finite fields and `H` is a subgroup of `Kˣ`. The points of the construction are the
orbits `orb H x` of the nonzero vectors `x` of `F × F` under `H`. The `q`-class of a point is
given by `cl`, the slope of the vector, and its `r`-class by `ray`, the orbit under `Kˣ`. The
blocks of type 1 are `blockB H a = {[x] : a · x ∈ H}`; this file proves Lemma 1 about them.
-/

namespace CameronBiplaneExtremal

open Finset

variable {K F : Type} [Field K] [Field F] [Algebra K F] {H : Subgroup Kˣ}

variable (F) in
/-- The element of `F` given by an element of `H`. -/
def el (h : H) : F := algebraMap K F ((h : Kˣ) : K)

lemma el_ne_zero (h : H) : el F h ≠ 0 := by simp [el]

lemma el_mul (g h : H) : el F (g * h) = el F g * el F h := by simp [el]

lemma el_one : el F (1 : H) = 1 := by simp [el]

lemma el_inv (h : H) : el F h⁻¹ = (el F h)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [← el_mul, inv_mul_cancel, el_one])

lemma el_injective : Function.Injective (el F : H → F) := by
  intro g h e
  have := (algebraMap K F).injective e
  exact Subtype.ext (Units.ext this)

lemma smul_vec (h : H) (x : F × F) : h • x = (el F h) • x := by
  have : ∀ z : F, h • z = el F h * z := fun z => by
    rw [Subgroup.smul_def, Units.smul_def, Algebra.smul_def, el]
  ext <;> simp [this]

lemma units_smul_vec (k : Kˣ) (x : F × F) : k • x = (algebraMap K F (k : K)) • x := by
  rw [Units.smul_def, algebraMap_smul]

variable [Fintype H] [DecidableEq F]

variable (H) in
/-- The point `[x] = H x`, as a finite set of vectors. -/
def orb (x : F × F) : Finset (F × F) := univ.image fun h : H => h • x

lemma mem_orb {x y : F × F} : y ∈ orb H x ↔ ∃ h : H, h • x = y := by simp [orb]

lemma self_mem_orb (x : F × F) : x ∈ orb H x := mem_orb.2 ⟨1, one_smul _ _⟩

lemma orb_smul (h : H) (x : F × F) : orb H (h • x) = orb H x := by
  ext y
  rw [mem_orb, mem_orb]
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨g * h, mul_smul _ _ _⟩
  · rintro ⟨g, rfl⟩; exact ⟨g * h⁻¹, by rw [smul_smul, inv_mul_cancel_right]⟩

lemma orb_eq_iff {x y : F × F} : orb H x = orb H y ↔ ∃ h : H, y = el F h • x := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := mem_orb.1 (h ▸ self_mem_orb (H := H) y)
    exact ⟨g, by rw [← smul_vec, hg]⟩
  · rintro ⟨h, rfl⟩
    rw [← smul_vec, orb_smul]

/-- A representative of a point. -/
noncomputable def rep (p : Finset (F × F)) : F × F :=
  open Classical in if h : p.Nonempty then h.choose else 0

lemma rep_orb (x : F × F) : ∃ h : H, rep (orb H x) = el F h • x := by
  have hne : (orb H x).Nonempty := ⟨x, self_mem_orb x⟩
  have : rep (orb H x) ∈ orb H x := by
    rw [rep, dite_eq_left hne]; exact hne.choose_spec
  obtain ⟨h, hh⟩ := mem_orb.1 this
  exact ⟨h, by rw [← smul_vec, hh]⟩

lemma orb_rep (x : F × F) : orb H (rep (orb H x)) = orb H x := by
  obtain ⟨h, hh⟩ := rep_orb (H := H) x
  exact (orb_eq_iff.2 ⟨h, hh⟩).symm

section Points

variable [Fintype F]

variable (H) in
/-- The point set `P = (V \ 0) / H`. -/
def points : Finset (Finset (F × F)) := (univ.erase (0 : F × F)).image (orb H)

lemma mem_points {p : Finset (F × F)} : p ∈ points H ↔ ∃ x : F × F, x ≠ 0 ∧ orb H x = p := by
  simp [points]

lemma orb_mem_points {x : F × F} (hx : x ≠ 0) : orb H x ∈ points H := mem_points.2 ⟨x, hx, rfl⟩

lemma rep_spec {p : Finset (F × F)} (hp : p ∈ points H) : rep p ≠ 0 ∧ orb H (rep p) = p := by
  obtain ⟨x, hx, rfl⟩ := mem_points.1 hp
  refine ⟨?_, orb_rep x⟩
  obtain ⟨h, hh⟩ := rep_orb (H := H) x
  rw [hh]
  exact smul_ne_zero (el_ne_zero h) hx

omit [DecidableEq F] [Fintype F] in
lemma el_smul_left_cancel {x : F × F} (hx : x ≠ 0) {a b : F} (h : a • x = b • x) : a = b :=
  smul_left_injective F hx h

omit [Fintype F] in
lemma card_orb {x : F × F} (hx : x ≠ 0) : (orb H x).card = Fintype.card H := by
  rw [orb, card_image_of_injective _ _, card_univ]
  intro g h e
  simp only [smul_vec] at e
  exact el_injective (el_smul_left_cancel hx e)

/-- `|P| = (q² - 1) / |H|`. -/
lemma card_points : (points H : Finset (Finset (F × F))).card * Fintype.card H
    = Fintype.card F ^ 2 - 1 := by
  have h1 := card_eq_sum_card_image (orb H) (univ.erase (0 : F × F))
  have h2 : ∀ p ∈ (univ.erase (0 : F × F)).image (orb H),
      ((univ.erase (0 : F × F)).filter fun x => orb H x = p).card = Fintype.card H := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_points.1 hp
    rw [← card_orb (H := H) hx]
    congr 1
    ext y
    simp only [mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨_, h⟩; exact h ▸ self_mem_orb y
    · intro h
      obtain ⟨g, rfl⟩ := mem_orb.1 h
      refine ⟨?_, orb_smul g x⟩
      rw [smul_vec]; exact smul_ne_zero (el_ne_zero g) hx
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_prod, ← sq] at h1
  exact h1.symm

end Points

/-! ### Classes -/

/-- The slope of a vector: it determines the `F`-line. -/
def slope (x : F × F) : Option F := if x.1 = 0 then none else some (x.2 / x.1)

lemma slope_eq_iff {x y : F × F} (hx : x ≠ 0) (hy : y ≠ 0) :
    slope x = slope y ↔ x.1 * y.2 = x.2 * y.1 := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  simp only [slope]
  by_cases h1 : x₁ = 0 <;> by_cases h2 : y₁ = 0
  · simp [h1, h2]
  · have : x₂ ≠ 0 := fun h => hx (by simp [h1, h])
    simp [h1, h2, this]
  · have : y₂ ≠ 0 := fun h => hy (by simp [h2, h])
    simp [h1, h2, this]
  · simp only [h1, h2, ite_false, Option.some.injEq]
    rw [div_eq_div_iff h1 h2]
    constructor <;> intro h <;> linear_combination -h

lemma slope_eq_iff_smul {x y : F × F} (hx : x ≠ 0) (hy : y ≠ 0) :
    slope x = slope y ↔ ∃ c : F, y = c • x := by
  rw [slope_eq_iff hx hy]
  constructor
  · intro h
    by_cases h1 : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun h => hx (Prod.ext h1 h)
      have h3 : y.1 = 0 := by
        rw [h1, zero_mul] at h
        exact (mul_eq_zero.1 h.symm).resolve_left h2
      refine ⟨y.2 / x.2, Prod.ext ?_ ?_⟩
      · simp [h1, h3]
      · simp [h2]
    · refine ⟨y.1 / x.1, Prod.ext ?_ ?_⟩
      · simp [h1]
      · simp only [Prod.smul_snd, smul_eq_mul]
        field_simp
        linear_combination h
  · rintro ⟨c, rfl⟩
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring

lemma slope_smul {x : F × F} {c : F} (hc : c ≠ 0) : slope (c • x) = slope x := by
  simp only [slope, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_eq_zero, hc, false_or]
  split_ifs with h
  · rfl
  · rw [mul_div_mul_left _ _ hc]

/-- The `q`-class of a point. -/
noncomputable def cl (p : Finset (F × F)) : Option F := slope (rep p)

lemma cl_orb (x : F × F) : cl (orb H x) = slope x := by
  obtain ⟨h, hh⟩ := rep_orb (H := H) x
  rw [cl, hh, slope_smul (el_ne_zero h)]

/-- The `r`-class of a point, as a set of vectors. -/
noncomputable def ray [Fintype K] [DecidableEq K] (p : Finset (F × F)) : Finset (F × F) :=
  univ.image fun k : Kˣ => k • rep p

lemma ray_orb_eq [Fintype K] [DecidableEq K] (x : F × F) :
    ray (K := K) (orb H x) = univ.image fun k : Kˣ => k • x := by
  obtain ⟨h, hh⟩ := rep_orb (H := H) x
  rw [ray, hh, ← smul_vec]
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k * h, by rw [mul_smul]; rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k * (h : Kˣ)⁻¹, by rw [Subgroup.smul_def, smul_smul, inv_mul_cancel_right]⟩

lemma ray_eq_iff [Fintype K] [DecidableEq K] {x y : F × F} :
    ray (K := K) (orb H x) = ray (K := K) (orb H y) ↔ ∃ k : Kˣ, y = k • x := by
  rw [ray_orb_eq, ray_orb_eq]
  constructor
  · intro h
    have : y ∈ univ.image fun k : Kˣ => k • y := mem_image.2 ⟨1, mem_univ _, one_smul _ _⟩
    rw [← h] at this
    obtain ⟨k, _, hk⟩ := mem_image.1 this
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    ext z
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨g * k⁻¹, by rw [smul_smul, inv_mul_cancel_right]⟩
    · rintro ⟨g, rfl⟩; exact ⟨g * k, mul_smul _ _ _⟩

/-! ### Blocks of type 1 -/

/-- The bilinear form on `F × F`. -/
def dot (a x : F × F) : F := a.1 * x.1 + a.2 * x.2

omit [DecidableEq F] in
lemma dot_comm (a x : F × F) : dot a x = dot x a := by simp only [dot]; ring

omit [DecidableEq F] in
lemma dot_smul (a x : F × F) (c : F) : dot a (c • x) = c * dot a x := by simp [dot]; ring

omit [DecidableEq F] in
lemma dot_smul_left (a x : F × F) (c : F) : dot (c • a) x = c * dot a x := by simp [dot]; ring

omit [DecidableEq F] in
lemma dot_solve {x y : F × F} (h : x.1 * y.2 ≠ x.2 * y.1) (s t : F) :
    ∃! a : F × F, dot a x = s ∧ dot a y = t := by
  have hd : x.1 * y.2 - x.2 * y.1 ≠ 0 := sub_ne_zero.2 h
  refine ⟨((s * y.2 - t * x.2) / (x.1 * y.2 - x.2 * y.1),
    (t * x.1 - s * y.1) / (x.1 * y.2 - x.2 * y.1)), ⟨?_, ?_⟩, ?_⟩
  · simp only [dot]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring
  · simp only [dot]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring
  · rintro ⟨a, b⟩ ⟨h1, h2⟩
    simp only [dot] at h1 h2
    refine Prod.ext ?_ ?_
    · rw [eq_div_iff hd]; linear_combination y.2 * h1 - x.2 * h2
    · rw [eq_div_iff hd]; linear_combination x.1 * h2 - y.1 * h1

variable [Fintype F]

variable (H) in
/-- The block `B_a = {[x] : a · x ∈ H}`. -/
def blockB (a : F × F) : Finset (Finset (F × F)) :=
  (univ.filter fun x : F × F => ∃ h : H, dot a x = el F h).image (orb H)

lemma orb_mem_blockB {a x : F × F} : orb H x ∈ blockB H a ↔ ∃ h : H, dot a x = el F h := by
  simp only [blockB, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y, ⟨h, hh⟩, e⟩
    obtain ⟨g, rfl⟩ := orb_eq_iff.1 e
    exact ⟨g * h, by rw [dot_smul, hh, el_mul]⟩
  · rintro ⟨h, hh⟩; exact ⟨x, ⟨h, hh⟩, rfl⟩

lemma blockB_smul (h : H) (a : F × F) : blockB H (el F h • a) = blockB H a := by
  have key : ∀ (h : H) (a : F × F), blockB H (el F h • a) ⊆ blockB H a := by
    intro h a p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    obtain ⟨g, hg⟩ := (mem_filter.1 hx).2
    refine orb_mem_blockB.2 ⟨h⁻¹ * g, ?_⟩
    rw [el_mul, el_inv, ← hg, dot_smul_left, inv_mul_cancel_left₀ (el_ne_zero h)]
  refine Subset.antisymm (key h a) ?_
  have := key h⁻¹ (el F h • a)
  rwa [smul_smul, el_inv, inv_mul_cancel₀ (el_ne_zero h), one_smul] at this

lemma blockB_rep (a : F × F) : blockB H (rep (orb H a)) = blockB H a := by
  obtain ⟨h, hh⟩ := rep_orb (H := H) a
  rw [hh, blockB_smul]

lemma blockB_subset (a : F × F) : blockB H a ⊆ points H := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
  obtain ⟨h, hh⟩ := (mem_filter.1 hx).2
  refine orb_mem_points ?_
  rintro rfl
  exact el_ne_zero (F := F) h (by rw [← hh]; simp [dot])

/-- **Lemma 1**, first part: a pair of type 1 lies in exactly `|H|` blocks `B_a`. -/
theorem lemma1_count {x y : F × F} (hx : x ≠ 0) (hy : y ≠ 0) (h : slope x ≠ slope y) :
    ((points H).filter fun p => orb H x ∈ blockB H (rep p) ∧ orb H y ∈ blockB H (rep p)).card
      = Fintype.card H := by
  rw [Ne, slope_eq_iff hx hy] at h
  choose a ha hu using fun g : H => dot_solve h 1 (el F g)
  simp only at ha hu
  rw [← card_univ]
  symm
  have ha0 : ∀ g, a g ≠ 0 := fun g h0 => by
    have := (ha g).1
    rw [h0] at this
    simp [dot] at this
  refine card_bij (fun g _ => orb H (a g)) ?_ ?_ ?_
  · intro g _
    rw [mem_filter, blockB_rep, orb_mem_blockB, orb_mem_blockB]
    exact ⟨orb_mem_points (ha0 g), ⟨1, by rw [(ha g).1, el_one]⟩, g, (ha g).2⟩
  · intro g _ g' _ e
    obtain ⟨k, hk⟩ := orb_eq_iff.1 e
    have h1 := (ha g').1
    rw [hk, dot_smul_left, (ha g).1, mul_one] at h1
    have h2 := (ha g').2
    rw [hk, dot_smul_left, (ha g).2, h1, one_mul] at h2
    exact el_injective h2
  · intro p hp
    rw [mem_filter] at hp
    obtain ⟨hp, h1, h2⟩ := hp
    obtain ⟨b, hb, rfl⟩ := mem_points.1 hp
    rw [blockB_rep, orb_mem_blockB] at h1 h2
    obtain ⟨g₁, h1⟩ := h1
    obtain ⟨g₂, h2⟩ := h2
    refine ⟨g₁⁻¹ * g₂, mem_univ _, ?_⟩
    have := hu (g₁⁻¹ * g₂) (el F g₁⁻¹ • b) ⟨by
      rw [dot_smul_left, h1, ← el_mul, inv_mul_cancel, el_one], by rw [dot_smul_left, h2, ← el_mul]⟩
    rw [← this, ← smul_vec, orb_smul]

/-- **Lemma 1**, second part: `B_a` meets each `q`-class in at most one point, that is, a pair of
type 2 or 3 lies in no block `B_a`. -/
theorem lemma1_class {a x y : F × F} (h : slope x = slope y)
    (h1 : orb H x ∈ blockB H a) (h2 : orb H y ∈ blockB H a) : orb H x = orb H y := by
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨g, hg⟩ := orb_mem_blockB.1 h1
    exact el_ne_zero (F := F) g (by rw [← hg]; simp [dot])
  have hy : y ≠ 0 := by
    rintro rfl
    obtain ⟨g, hg⟩ := orb_mem_blockB.1 h2
    exact el_ne_zero (F := F) g (by rw [← hg]; simp [dot])
  obtain ⟨c, rfl⟩ := (slope_eq_iff_smul hx hy).1 h
  obtain ⟨g, hg⟩ := orb_mem_blockB.1 h1
  obtain ⟨g', hg'⟩ := orb_mem_blockB.1 h2
  rw [dot_smul, hg] at hg'
  refine orb_eq_iff.2 ⟨g' * g⁻¹, ?_⟩
  rw [el_mul, el_inv, ← hg', mul_inv_cancel_right₀ (el_ne_zero g)]

/-- **Lemma 1**, third part: two different blocks of type 1 meet in at most `|H|` points. -/
theorem lemma1_inter {a a' : F × F} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : orb H a ≠ orb H a') :
    (blockB H a ∩ blockB H a').card ≤ Fintype.card H := by
  by_cases hs : slope a = slope a'
  · rw [card_eq_zero.2]
    · exact Nat.zero_le _
    · rw [eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_inter] at hp
      obtain ⟨x, hx, rfl⟩ := mem_points.1 (blockB_subset _ hp.1)
      rw [orb_mem_blockB, orb_mem_blockB, dot_comm a, dot_comm a', ← orb_mem_blockB,
        ← orb_mem_blockB] at hp
      exact h (lemma1_class hs hp.1 hp.2)
  · rw [← lemma1_count ha ha' hs]
    refine card_le_card fun p hp => ?_
    rw [mem_inter] at hp
    have hpp := blockB_subset _ hp.1
    obtain ⟨x, hx, rfl⟩ := mem_points.1 hpp
    rw [mem_filter, blockB_rep, orb_mem_blockB, orb_mem_blockB, dot_comm x, dot_comm x,
      ← orb_mem_blockB, ← orb_mem_blockB]
    exact ⟨hpp, hp⟩

/-- A block of type 1 has `q` points. -/
lemma card_blockB {a : F × F} (ha : a ≠ 0) : (blockB H a).card = Fintype.card F := by
  have h1 : blockB H a = (univ.filter fun x : F × F => dot a x = 1).image (orb H) := by
    ext p
    constructor
    · intro hp
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      obtain ⟨g, hg⟩ := (mem_filter.1 hx).2
      refine mem_image.2 ⟨el F g⁻¹ • x, ?_, ?_⟩
      · simp [dot_smul, hg, el_inv, el_ne_zero]
      · rw [← smul_vec, orb_smul]
    · intro hp
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      exact orb_mem_blockB.2 ⟨1, by rw [el_one]; simpa using hx⟩
  rw [h1, card_image_of_injOn]
  · by_cases h0 : a.1 = 0
    · have h2 : a.2 ≠ 0 := fun h => ha (Prod.ext h0 h)
      rw [← card_univ]
      symm
      refine card_bij (fun z _ => (z, a.2⁻¹)) ?_ ?_ ?_
      · intro z _; simp [dot, h0, h2]
      · intro z _ z' _ h; simpa using h
      · rintro ⟨u, v⟩ hx
        have hx := (mem_filter.1 hx).2
        simp only [dot, h0, zero_mul, zero_add] at hx
        exact ⟨u, mem_univ _, by rw [eq_inv_of_mul_eq_one_right hx]⟩
    · rw [← card_univ]
      symm
      refine card_bij (fun z _ => ((1 - a.2 * z) / a.1, z)) ?_ ?_ ?_
      · intro z _
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        simp only [dot]
        rw [mul_div_cancel₀ _ h0]; ring
      · intro z _ z' _ h; simp only [Prod.mk.injEq] at h; exact h.2
      · rintro ⟨u, v⟩ hx
        have hx := (mem_filter.1 hx).2
        simp only [dot] at hx
        refine ⟨v, mem_univ _, Prod.ext ?_ rfl⟩
        simp only
        rw [div_eq_iff h0]; linear_combination -hx
  · intro x hx y hy h
    obtain ⟨g, rfl⟩ := orb_eq_iff.1 h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    rw [dot_smul, hx, mul_one] at hy
    rw [hy, one_smul]

end CameronBiplaneExtremal
