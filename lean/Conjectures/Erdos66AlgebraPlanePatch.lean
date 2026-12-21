module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraPlanePatch.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraPlane

/-!
Section 4.1. Exact accounting for the origin and the new points.
At every nonzero target at most two old pairs disappear, and the new
points add at most ten ordered pairs across all admissible index pairs.
-/

@[expose] public section

open Finset

namespace Erdos66.Plane

variable {m h : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {u : Fin m → F} {z : Fin m × Fin m → F}
    {i : Fin m} {x n : F × F} {B : Fin m → Finset (F × F)}

theorem complete_zero (hx : x ∈ complete u i) (he : x.1 = 0) : x = 0 := by
  exact Prod.ext he (by simpa [he] using mem_complete.mp hx)

theorem ordinary_of_complete (hx : x ∈ complete u i) (he : x ≠ 0) : x ∈ ordinary u i :=
  mem_ordinary.mpr ⟨mem_complete.mp hx, fun e ↦ he (complete_zero hx e)⟩

theorem delete_origins (hinj : Function.Injective u) (hn : n ≠ 0) (h : ℕ) :
    (reps (residues m h) (complete u) (complete u) n).card ≤
      (reps (residues m h) (ordinary u) (ordinary u) n).card + 2 := by
  let R := reps (residues m h) (complete u) (complete u) n
  let L := R.filter fun w ↦ w.2 = 0
  let U := R.filter fun w ↦ w.2 = n
  have hl : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw v hv
    obtain ⟨hw, ew⟩ := mem_filter.mp hw
    obtain ⟨hv, ev⟩ := mem_filter.mp hv
    obtain ⟨sw, _, bw⟩ := mem_reps.mp hw
    obtain ⟨sv, _, bv⟩ := mem_reps.mp hv
    rw [ew, sub_zero] at bw
    rw [ev, sub_zero] at bv
    exact Prod.ext (snd_inj m h sw sv (ordinary_slope_unique hinj
      (ordinary_of_complete bw hn) (ordinary_of_complete bv hn))) (ew.trans ev.symm)
  have hu : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw v hv
    obtain ⟨hw, ew⟩ := mem_filter.mp hw
    obtain ⟨hv, ev⟩ := mem_filter.mp hv
    obtain ⟨sw, bw, _⟩ := mem_reps.mp hw
    obtain ⟨sv, bv, _⟩ := mem_reps.mp hv
    rw [ew] at bw
    rw [ev] at bv
    exact Prod.ext (fst_inj m h sw sv (ordinary_slope_unique hinj
      (ordinary_of_complete bw hn) (ordinary_of_complete bv hn))) (ew.trans ev.symm)
  have hs : R ⊆ reps (residues m h) (ordinary u) (ordinary u) n ∪ (L ∪ U) := by
    intro w hw
    by_cases he : w.2 = 0
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hw, he⟩))))
    by_cases hf : w.2 = n
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hw, hf⟩))))
    obtain ⟨s, a, b⟩ := mem_reps.mp hw
    exact mem_union.mpr (Or.inl (mem_reps.mpr
      ⟨s, ordinary_of_complete a he, ordinary_of_complete b (sub_ne_zero.mpr (Ne.symm hf))⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le L U).trans (Nat.add_le_add hl hu)) _))

theorem patch_summand_inj (good : Patch.Good (fun i ↦ (u i)⁻¹) z) (h : ℕ)
    (B : Fin m → Finset (F × F)) (n : F × F) :
    Set.InjOn Prod.snd (reps (residues m h) (patch z) B n :
      Set ((Fin m × Fin m) × (F × F))) := by
  intro w hw v hv he
  obtain ⟨sw, aw, _⟩ := mem_reps.mp hw
  obtain ⟨sv, av, _⟩ := mem_reps.mp hv
  rw [he] at aw
  exact Prod.ext (fst_inj m h sw sv (patch_slope_unique good aw av)) he

theorem patch_ordinary_card (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (h : ℕ) (n : F × F) :
    (reps (residues m h) (patch z) (ordinary u) n).card ≤ 4 := by
  let Q := univ.filter fun q : Fin m × Fin m ↦
    ∃ i, Patch.value z q + n.1 ^ 2 * (u i)⁻¹ = n.2
  have hq : Q.card ≤ 4 := good.ordinary_bound (n.1 ^ 2) n.2 Q
    (fun _ he ↦ (mem_filter.mp he).2)
  let f := fun q ↦ ((0 : F), Patch.value z q)
  refine (card_le_card_of_injOn (t := Q.image f) Prod.snd ?_
    (patch_summand_inj good h (ordinary u) n)).trans (card_image_le.trans hq)
  intro w hw
  obtain ⟨_, ha, hb⟩ := mem_reps.mp hw
  obtain ⟨j, _, e⟩ := mem_patch.mp ha
  have hy := (mem_ordinary.mp hb).1
  rw [← e, Prod.snd_sub, Prod.fst_sub, sub_zero, div_eq_mul_inv] at hy
  exact mem_image.mpr ⟨(w.1.1, j), mem_filter.mpr ⟨mem_univ _, w.1.2,
    (add_comm _ _).trans (sub_eq_iff_eq_add.mp hy).symm⟩, e⟩

theorem patch_patch_card (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (h : ℕ) (hn : n ≠ 0) :
    (reps (residues m h) (patch z) (patch z) n).card ≤ 2 := by
  by_cases hfst : n.1 = 0
  · have hsnd : n.2 ≠ 0 := fun he ↦ hn (Prod.ext hfst he)
    let Q := univ.filter fun q : Fin m × Fin m ↦
      ∃ r, Patch.value z q + Patch.value z r = n.2
    have hq : Q.card ≤ 2 := good.vertical_bound n.2 hsnd Q (fun _ he ↦ (mem_filter.mp he).2)
    let f := fun q ↦ ((0 : F), Patch.value z q)
    refine (card_le_card_of_injOn (t := Q.image f) Prod.snd ?_
      (patch_summand_inj good h (patch z) n)).trans (card_image_le.trans hq)
    intro w hw
    obtain ⟨_, ha, hb⟩ := mem_reps.mp hw
    obtain ⟨j, _, e⟩ := mem_patch.mp ha
    obtain ⟨l, _, e'⟩ := mem_patch.mp hb
    rw [← e] at e'
    have he : n.2 - Patch.value z (w.1.1, j) = Patch.value z (w.1.2, l) :=
      congrArg Prod.snd e'.symm
    exact mem_image.mpr ⟨(w.1.1, j), mem_filter.mpr ⟨mem_univ _, (w.1.2, l),
      (add_comm _ _).trans (sub_eq_iff_eq_add.mp he).symm⟩, e⟩
  · have he : reps (residues m h) (patch z) (patch z) n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨_, ha, hb⟩ := mem_reps.mp hw
      exact hfst ((sub_eq_zero.mp (patch_fst hb)).trans (patch_fst ha))
    simp [he]

theorem support_nonzero_upper (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (h : ℕ) (hn : n ≠ 0) :
    (reps (residues m h) (support u z) (support u z) n).card ≤
      (reps (residues m h) (complete u) (complete u) n).card + 10 := by
  let S := residues m h
  let C := complete u
  let O := ordinary u
  let P := patch z
  have hs : reps S (support u z) (support u z) n ⊆
      reps S C C n ∪ ((reps S P O n ∪ reps S O P n) ∪ reps S P P n) := by
    intro w hw
    obtain ⟨e, hx, hy⟩ := mem_reps.mp hw
    simp only [mem_union, mem_reps]
    rcases mem_support.mp hx with hx | hx <;> rcases mem_support.mp hy with hy | hy
    · exact Or.inl ⟨e, (mem_filter.mp hx).1, (mem_filter.mp hy).1⟩
    · exact Or.inr (Or.inl (Or.inr ⟨e, hx, hy⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨e, hx, hy⟩))
    · exact Or.inr (Or.inr ⟨e, hx, hy⟩)
  have hl := patch_ordinary_card good h n
  have hr : (reps S O P n).card ≤ 4 := (rep_swap_card O P n h).le.trans hl
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hl hr)) (patch_patch_card good h hn))) _))

theorem support_nonzero_lower (hinj : Function.Injective u)
    (z : Fin m × Fin m → F) (h : ℕ) (hn : n ≠ 0) :
    (reps (residues m h) (complete u) (complete u) n).card ≤
      (reps (residues m h) (support u z) (support u z) n).card + 2 := by
  apply (delete_origins hinj hn h).trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro w hw
  obtain ⟨e, hx, hy⟩ := mem_reps.mp hw
  exact mem_reps.mpr ⟨e, mem_support.mpr (Or.inl hx), mem_support.mpr (Or.inl hy)⟩

theorem support_zero_mem (good : Patch.Good (fun i ↦ (u i)⁻¹) z) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (q : Fin m × Fin m) (x : F × F) :
    (q, x) ∈ reps (residues m h) (support u z) (support u z) 0 ↔
      q ∈ residues m h ∧ q.1 ≠ q.2 ∧ x = (0, Patch.value z q) := by
  rw [mem_reps]
  constructor
  · rintro ⟨hq, hx, hy⟩
    change x ∈ support u z q.1 at hx
    change 0 - x ∈ support u z q.2 at hy
    rcases mem_support.mp hx with hx | hx <;> rcases mem_support.mp hy with hy | hy
    · obtain ⟨ex, nx⟩ := mem_ordinary.mp hx
      have ey := (mem_ordinary.mp hy).1
      have he : x.1 ^ 2 / u q.1 + (0 - x.1) ^ 2 / u q.2 = 0 := by
        rw [← ex]
        change 0 - x.2 = (0 - x.1) ^ 2 / u q.2 at ey
        rw [← ey, zero_sub, add_neg_cancel]
      have hd := (parabola_discriminant (hu _) (hu _) (hH q.1 q.2) rfl 0 0 x.1).mp he
      have hh := div_ne_zero (mul_ne_zero (hH q.1 q.2) nx) (hu q.1)
      simp only [sub_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sq_eq_zero_iff] at hd
      exact (hh hd).elim
    · have he : 0 - x.1 = 0 := patch_fst hy
      exact ((mem_ordinary.mp hx).2 (sub_eq_zero.mp he).symm).elim
    · have he : 0 - x.1 ≠ 0 := (mem_ordinary.mp hy).2
      exact (he (by rw [patch_fst hx, sub_zero])).elim
    · obtain ⟨j, hj, e⟩ := mem_patch.mp hx
      obtain ⟨l, _, e'⟩ := mem_patch.mp hy
      rw [← e] at e'
      have ep : 0 - Patch.value z (q.1, j) = Patch.value z (q.2, l) :=
        congrArg Prod.snd e'.symm
      have hs := (good.zero_iff (q.1, j) (q.2, l) hj.symm).mp
        ((add_comm _ _).trans (sub_eq_iff_eq_add.mp ep).symm)
      have ej : j = q.2 := (congrArg Prod.fst hs).symm
      subst j
      exact ⟨hq, hj.symm, e.symm⟩
  · rintro ⟨hq, hne, rfl⟩
    refine ⟨hq, mem_support.mpr (Or.inr (mem_patch.mpr ⟨q.2, hne.symm, rfl⟩)),
      mem_support.mpr (Or.inr (mem_patch.mpr ⟨q.1, hne, ?_⟩))⟩
    change (0, Patch.value z q.swap) = 0 - ((0 : F), Patch.value z q)
    rw [Patch.value_swap z q hne, zero_sub]
    exact Prod.ext (neg_zero.symm) rfl

theorem support_zero_card (good : Patch.Good (fun i ↦ (u i)⁻¹) z) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (h : ℕ) :
    (reps (residues m h) (support u z) (support u z) 0).card =
      ((residues m h).filter fun q ↦ q.1 ≠ q.2).card := by
  refine card_bij' (fun w _ ↦ w.1) (fun q _ ↦ (q, 0, Patch.value z q)) ?_ ?_ ?_ ?_
  · rintro ⟨q, x⟩ hw
    obtain ⟨hq, hne, _⟩ := (support_zero_mem good hu hH q x).mp hw
    exact mem_filter.mpr ⟨hq, hne⟩
  · intro q hq
    exact (support_zero_mem good hu hH q _).mpr
      ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2, rfl⟩
  · rintro ⟨q, x⟩ hw
    exact Prod.ext rfl ((support_zero_mem good hu hH q x).mp hw).2.2.symm
  · intro q _
    rfl

end Erdos66.Plane
