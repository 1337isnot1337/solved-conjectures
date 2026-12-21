module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraPlane.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraParabola
public import Conjectures.Erdos66AlgebraPatch
public import Conjectures.Erdos66AlgebraSigns

/-!
Section 4.1. Ordered representations on one plane at a fixed residue of
the sum of the slope indices. The stored point is the first summand.
-/

@[expose] public section

open Finset Real

namespace Erdos66.Plane

variable {m h : ℕ}

def residues (m h : ℕ) : Finset (Fin m × Fin m) :=
  indexPairs m h ∪ indexPairs m (h + m)

@[simp] theorem mem_residues {q : Fin m × Fin m} :
    q ∈ residues m h ↔ q.1.val + q.2.val = h ∨ q.1.val + q.2.val = h + m := by
  simp [residues]

theorem residues_mod (hh : h < m) (q : Fin m × Fin m) :
    q ∈ residues m h ↔ (q.1.val + q.2.val) % m = h := by
  rw [mem_residues]
  by_cases hq : q.1.val + q.2.val < m
  · rw [Nat.mod_eq_of_lt hq]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem residues_swap {q : Fin m × Fin m} (hq : q ∈ residues m h) :
    q.swap ∈ residues m h := by
  simpa only [mem_residues, Prod.fst_swap, Prod.snd_swap, Nat.add_comm q.2.val] using hq

theorem fst_inj (m h : ℕ) : Set.InjOn Prod.fst (residues m h : Set (Fin m × Fin m)) := by
  intro q hq r hr he
  rw [mem_coe, mem_residues] at hq hr
  exact Prod.ext he (Fin.ext (by omega))

theorem snd_inj (m h : ℕ) : Set.InjOn Prod.snd (residues m h : Set (Fin m × Fin m)) := by
  intro q hq r hr he
  rw [mem_coe, mem_residues] at hq hr
  exact Prod.ext (Fin.ext (by omega)) he

theorem residues_card (hh : h < m) : (residues m h).card = m := by
  have he : (residues m h).image Prod.fst = univ := by
    apply eq_univ_of_forall
    intro i
    by_cases hi : i.val ≤ h
    · refine mem_image.mpr ⟨(i, ⟨h - i.val, by omega⟩), mem_residues.mpr (Or.inl ?_), rfl⟩
      dsimp
      omega
    · refine mem_image.mpr ⟨(i, ⟨h + m - i.val, by omega⟩), mem_residues.mpr (Or.inr ?_), rfl⟩
      dsimp
      omega
  rw [← card_image_of_injOn (fst_inj m h), he, card_univ, Fintype.card_fin]

theorem residues_diagonal (m h : ℕ) :
    ((residues m h).filter fun q ↦ q.1 = q.2).card ≤ 2 := by
  rw [residues, filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add (Signs.diag_card m h)
    (Signs.diag_card m (h + m)))

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

def complete (u : Fin m → F) (i : Fin m) : Finset (F × F) :=
  univ.filter fun x ↦ x.2 = x.1 ^ 2 / u i

def ordinary (u : Fin m → F) (i : Fin m) : Finset (F × F) :=
  (complete u i).filter fun x ↦ x.1 ≠ 0

noncomputable def patch (z : Fin m × Fin m → F) (i : Fin m) : Finset (F × F) :=
  (univ.erase i).image fun j ↦ (0, Patch.value z (i, j))

noncomputable def support (u : Fin m → F) (z : Fin m × Fin m → F) (i : Fin m) :
    Finset (F × F) := ordinary u i ∪ patch z i

def reps (S : Finset (Fin m × Fin m)) (A B : Fin m → Finset (F × F)) (n : F × F) :
    Finset ((Fin m × Fin m) × (F × F)) :=
  (S ×ˢ univ).filter fun w ↦ w.2 ∈ A w.1.1 ∧ n - w.2 ∈ B w.1.2

variable {S : Finset (Fin m × Fin m)} {A B : Fin m → Finset (F × F)}
    {u : Fin m → F} {z : Fin m × Fin m → F} {i : Fin m} {x n : F × F}
    {w : (Fin m × Fin m) × (F × F)}

@[simp] theorem mem_complete : x ∈ complete u i ↔ x.2 = x.1 ^ 2 / u i := by
  simp [complete]

@[simp] theorem mem_ordinary :
    x ∈ ordinary u i ↔ x.2 = x.1 ^ 2 / u i ∧ x.1 ≠ 0 := by
  simp [ordinary]

omit [Fintype F] in
theorem mem_patch :
    x ∈ patch z i ↔ ∃ j, j ≠ i ∧ (0, Patch.value z (i, j)) = x := by
  simp [patch]

theorem mem_support : x ∈ support u z i ↔ x ∈ ordinary u i ∨ x ∈ patch z i := mem_union

@[simp] theorem mem_reps :
    w ∈ reps S A B n ↔ w.1 ∈ S ∧ w.2 ∈ A w.1.1 ∧ n - w.2 ∈ B w.1.2 := by
  simp [reps]

omit [Fintype F] in
theorem patch_fst (hx : x ∈ patch z i) : x.1 = 0 := by
  obtain ⟨_, _, rfl⟩ := mem_patch.mp hx
  rfl

theorem support_card (i : Fin m) (good : Patch.Good (fun i ↦ (u i)⁻¹) z) :
    (support u z i).card = Fintype.card F + m - 2 := by
  have ho : (ordinary u i).card = Fintype.card F - 1 := by
    have he : ordinary u i = (univ.erase (0 : F)).image (fun a ↦ (a, a ^ 2 / u i)) := by
      ext x
      rw [mem_ordinary, mem_image]
      constructor
      · rintro ⟨he, hn⟩
        exact ⟨x.1, mem_erase.mpr ⟨hn, mem_univ _⟩, Prod.ext rfl he.symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨rfl, (mem_erase.mp ha).1⟩
    rw [he, card_image_of_injective _ (fun _ _ e ↦ congrArg Prod.fst e),
      card_erase_of_mem (mem_univ _), card_univ]
  have hp : (patch z i).card = m - 1 := by
    have hin : Function.Injective (fun j ↦ ((0 : F), Patch.value z (i, j))) :=
      fun _ _ e ↦ congrArg Prod.snd (good.value_injective (congrArg Prod.snd e))
    rw [patch, card_image_of_injective _ hin, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  have dis : Disjoint (ordinary u i) (patch z i) :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_ordinary.mp h₁).2 (patch_fst h₂)
  rw [support, card_union_of_disjoint dis, ho, hp]
  have := Fintype.card_pos (α := F)
  have hm := i.isLt
  omega

theorem ordinary_slope_unique (hinj : Function.Injective u)
    {i j : Fin m} (hi : x ∈ ordinary u i) (hj : x ∈ ordinary u j) : i = j := by
  obtain ⟨he, hn⟩ := mem_ordinary.mp hi
  apply hinj
  rw [div_eq_mul_inv] at he
  have e := (mem_ordinary.mp hj).1
  rw [div_eq_mul_inv] at e
  exact inv_injective (mul_left_cancel₀ (pow_ne_zero 2 hn) (he.symm.trans e))

omit [Fintype F] in
theorem patch_slope_unique (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    {i j : Fin m} (hi : x ∈ patch z i) (hj : x ∈ patch z j) : i = j := by
  obtain ⟨r, _, er⟩ := mem_patch.mp hi
  obtain ⟨s, _, es⟩ := mem_patch.mp hj
  exact congrArg Prod.fst (good.value_injective (congrArg Prod.snd (er.trans es.symm)))

theorem support_slope_unique (hinj : Function.Injective u)
    (good : Patch.Good (fun i ↦ (u i)⁻¹) z) {i j : Fin m}
    (hi : x ∈ support u z i) (hj : x ∈ support u z j) : i = j := by
  rcases mem_support.mp hi with hi | hi <;> rcases mem_support.mp hj with hj | hj
  · exact ordinary_slope_unique hinj hi hj
  · exact ((mem_ordinary.mp hi).2 (patch_fst hj)).elim
  · exact ((mem_ordinary.mp hj).2 (patch_fst hi)).elim
  · exact patch_slope_unique good hi hj

theorem complete_reps_card (S : Finset (Fin m × Fin m)) (u : Fin m → F) (a b : F) :
    (reps S (complete u) (complete u) (a, b)).card =
      ∑ q ∈ S, (univ.filter fun x : F ↦ x ^ 2 / u q.1 + (a - x) ^ 2 / u q.2 = b).card := by
  rw [← card_sigma]
  refine card_bij' (fun w _ ↦ ⟨w.1, w.2.1⟩)
    (fun w _ ↦ (w.1, w.2, w.2 ^ 2 / u w.1.1)) ?_ ?_ ?_ ?_
  · rintro ⟨q, x, y⟩ hw
    simp only [mem_reps, mem_complete, Prod.fst_sub, Prod.snd_sub] at hw
    obtain ⟨hq, rfl, hy⟩ := hw
    exact mem_sigma.mpr ⟨hq, mem_filter.mpr ⟨mem_univ _, add_comm _ _ |>.trans
      (sub_eq_iff_eq_add.mp hy).symm⟩⟩
  · rintro ⟨q, x⟩ hw
    obtain ⟨hq, hx⟩ := mem_sigma.mp hw
    exact mem_reps.mpr ⟨hq, mem_complete.mpr rfl, mem_complete.mpr
      (sub_eq_iff_eq_add.mpr ((mem_filter.mp hx).2.symm.trans (add_comm _ _)))⟩
  · intro w hw
    exact Prod.ext rfl (Prod.ext rfl (mem_complete.mp (mem_reps.mp hw).2.1).symm)
  · intro w _
    rfl

theorem rep_swap_card (A B : Fin m → Finset (F × F)) (n : F × F) (h : ℕ) :
    (reps (residues m h) A B n).card = (reps (residues m h) B A n).card := by
  refine card_bij' (fun w _ ↦ (w.1.swap, n - w.2)) (fun w _ ↦ (w.1.swap, n - w.2))
    ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨e, hx, hy⟩ := mem_reps.mp hw
    exact mem_reps.mpr ⟨residues_swap e, hy, by rw [sub_sub_cancel]; exact hx⟩
  · intro w hw
    obtain ⟨e, hx, hy⟩ := mem_reps.mp hw
    exact mem_reps.mpr ⟨residues_swap e, hy, by rw [sub_sub_cancel]; exact hx⟩
  · intro w _; simp
  · intro w _; simp

end Erdos66.Plane
