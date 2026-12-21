module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraLines.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraPlane

/-! Section 4.1. The two inputs to the projection bound, uniform in all translations. -/

@[expose] public section

open Finset

namespace Erdos66.Plane

variable {m : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {u : Fin m → F} {i : Fin m} {a b : F × F}

private theorem chord {r s : F} (hi : u i ≠ 0) (hrs : r ≠ s)
    (hr : a + r • b ∈ ordinary u i) (hs : a + s • b ∈ ordinary u i) :
    b.2 * u i = (2 * a.1 + (r + s) * b.1) * b.1 := by
  have er : (a.2 + r * b.2) * u i = (a.1 + r * b.1)^2 :=
    (eq_div_iff hi).mp (mem_ordinary.mp hr).1
  have es : (a.2 + s * b.2) * u i = (a.1 + s * b.1)^2 :=
    (eq_div_iff hi).mp (mem_ordinary.mp hs).1
  apply mul_left_cancel₀ (sub_ne_zero.mpr hrs)
  linear_combination er - es

theorem ordinary_line_card (hi : u i ≠ 0) (a b : F × F) (hb : b ≠ 0) :
    (univ.filter fun t : F ↦ a + t • b ∈ ordinary u i).card ≤ 2 := by
  by_contra! hc
  obtain ⟨r, s, t, hr, hs, ht, hrs, hrt, hst⟩ := two_lt_card_iff.mp hc
  have er := chord hi hrs (mem_filter.mp hr).2 (mem_filter.mp hs).2
  have es := chord hi hrt (mem_filter.mp hr).2 (mem_filter.mp ht).2
  have e : b.1 ^ 2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hst)
    linear_combination es - er
  have he := sq_eq_zero_iff.mp e
  rw [he, mul_zero] at er
  exact hb (Prod.ext he ((mul_eq_zero.mp er).resolve_right hi))

omit [Fintype F] in
theorem patch_card_le (z : Fin m × Fin m → F) (i : Fin m) : (patch z i).card ≤ m - 1 := by
  unfold patch
  refine card_image_le.trans ?_
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem support_line_card (hi : u i ≠ 0) (z : Fin m × Fin m → F) (a b : F × F)
    (hb : b ≠ 0) :
    (univ.filter fun t : F ↦ a + t • b ∈ support u z i).card ≤ m + 1 := by
  have hp : (univ.filter fun t : F ↦ a + t • b ∈ patch z i).card ≤ m - 1 := by
    refine (card_le_card_of_injOn (t := patch z i) (fun t ↦ a + t • b)
      (fun _ h ↦ (mem_filter.mp h).2) ?_).trans (patch_card_le z i)
    exact fun _ _ _ _ e ↦ smul_left_injective F hb (add_left_cancel e)
  have hsub : (univ.filter fun t : F ↦ a + t • b ∈ support u z i) ⊆
      (univ.filter fun t : F ↦ a + t • b ∈ ordinary u i) ∪
      (univ.filter fun t : F ↦ a + t • b ∈ patch z i) := by
    intro t ht
    simpa only [mem_union, mem_filter, mem_univ, true_and] using
      mem_support.mp (mem_filter.mp ht).2
  have hm := i.isLt
  refine (card_le_card hsub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (ordinary_line_card hi a b hb) hp).trans ?_))
  omega

theorem union_line_card (hu : ∀ i, u i ≠ 0) (z : Fin m × Fin m → F)
    (a b : F × F) (hb : b ≠ 0) :
    (univ.filter fun t : F ↦ a + t • b ∈ univ.biUnion (support u z)).card ≤ m * (m + 1) := by
  let T := fun i ↦ univ.filter fun t : F ↦ a + t • b ∈ support u z i
  have hsub : (univ.filter fun t : F ↦ a + t • b ∈ univ.biUnion (support u z)) ⊆
      univ.biUnion T := by
    intro t ht
    obtain ⟨i, hi, hmem⟩ := mem_biUnion.mp (mem_filter.mp ht).2
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
  have hbound := card_biUnion_le_card_mul univ T (m + 1)
    (fun i _ ↦ support_line_card (hu i) z a b hb)
  rw [card_univ, Fintype.card_fin] at hbound
  exact (card_le_card hsub).trans hbound

theorem union_card (u : Fin m → F) (z : Fin m × Fin m → F) :
    (univ.biUnion (support u z)).card ≤ m * (m + 1) * Fintype.card F := by
  have hc (i : Fin m) : (support u z i).card ≤ (m + 1) * Fintype.card F := by
    have ho : (ordinary u i).card ≤ Fintype.card F := by
      rw [← card_univ]
      apply card_le_card_of_injOn Prod.fst (fun _ _ ↦ mem_univ _)
      intro x hx y hy e
      exact Prod.ext e (by rw [(mem_ordinary.mp hx).1, e, (mem_ordinary.mp hy).1])
    have hm : m ≤ m * Fintype.card F := Nat.le_mul_of_pos_right _ Fintype.card_pos
    unfold support
    refine (card_union_le _ _).trans ((Nat.add_le_add ho (patch_card_le z i)).trans ?_)
    rw [Nat.add_mul, one_mul]
    omega
  have hbound := card_biUnion_le_card_mul univ (support u z) ((m + 1) * Fintype.card F)
    (fun i _ ↦ hc i)
  rw [card_univ, Fintype.card_fin, ← mul_assoc] at hbound
  exact hbound

end Erdos66.Plane
