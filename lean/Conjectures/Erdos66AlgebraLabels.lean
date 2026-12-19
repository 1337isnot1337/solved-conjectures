module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraLabels.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraPlaneFlat

/-!
Section 4.1. A patch label identifies the point. Two ordinary solutions
sharing an index pair may collide only at two opposite normalized roots.
-/

@[expose] public section

open Finset

namespace Erdos66.Plane

variable {m k : ℕ} {F ι : Type*} [Field F] [DecidableEq F]

abbrev Row (m : ℕ) (F : Type*) := (Fin m × Fin m) × (F × F)
abbrev Label (m : ℕ) (F ι : Type*) := Fin m × (F ⊕ ι)

def label (u : Fin m → F) (C : F → ι) (i : Fin m) (x : F × F) : Label m F ι :=
  (i, if x.1 = 0 then .inl x.2 else .inr (C (x.1 / u i)))

def pairLabel (u : Fin m → F) (C : F → ι) (n : F × F) (w : Row m F) :
    Label m F ι × Label m F ι :=
  (label u C w.1.1 w.2, label u C w.1.2 (n - w.2))

variable {u : Fin m → F} {z : Fin m × Fin m → F} {C : F → ι}
    {i j : Fin m} {x y n : F × F} {w v : Row m F}

theorem label_distinct (hne : x ≠ y) (he : label u C i x = label u C j y) :
    x.1 ≠ 0 ∧ y.1 ≠ 0 ∧ C (x.1 / u i) = C (y.1 / u j) := by
  by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
  · simp only [label, hx, hy, ite_true, Prod.mk.injEq, Sum.inl.injEq] at he
    exact (hne (Prod.ext (hx.trans hy.symm) he.2)).elim
  · simp [label, hx, hy] at he
  · simp [label, hx, hy] at he
  · refine ⟨hx, hy, ?_⟩
    simpa only [label, hx, hy, ite_false, Sum.inr.injEq] using (Prod.mk.inj he).2

theorem label_fixes_index (he : pairLabel u C n w = pairLabel u C n v) : w.1 = v.1 :=
  congrArg (fun l ↦ (l.1.1, l.2.1)) he

variable [Fintype F] {S : Finset (Fin m × Fin m)}

theorem label_card [Fintype ι] [DecidableEq ι] (u : Fin m → F) (z : Fin m × Fin m → F)
    (C : F → ι) :
    (univ.biUnion fun i ↦ (support u z i).image (label u C i)).card ≤
      m * (m - 1 + Fintype.card ι) := by
  have hi (i : Fin m) : ((support u z i).image (label u C i)).card ≤
      m - 1 + Fintype.card ι := by
    let P := (univ.erase i).image (fun j ↦ ((i, Sum.inl (Patch.value z (i, j))) : Label m F ι))
    let O := univ.image (fun c : ι ↦ ((i, Sum.inr c) : Label m F ι))
    have hsub : (support u z i).image (label u C i) ⊆ P ∪ O := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      rcases mem_support.mp hx with hx | hx
      · exact mem_union.mpr (Or.inr (mem_image.mpr
          ⟨C (x.1 / u i), mem_univ _, by simp [label, (mem_ordinary.mp hx).2]⟩))
      · obtain ⟨j, hj, rfl⟩ := mem_patch.mp hx
        exact mem_union.mpr (Or.inl (mem_image.mpr
          ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, by simp [label]⟩))
    refine (card_le_card hsub).trans ((card_union_le P O).trans
      (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_)))
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    · rw [card_univ]
  simpa only [card_univ, Fintype.card_fin] using
    card_biUnion_le_card_mul univ (fun i ↦ (support u z i).image (label u C i))
      (m - 1 + Fintype.card ι) (fun i _ ↦ hi i)

theorem collision_ordinary (hw : w ∈ reps S (support u z) (support u z) n)
    (hne : w ≠ v) (he : pairLabel u C n w = pairLabel u C n v) :
    w.2 ∈ ordinary u w.1.1 ∧ n - w.2 ∈ ordinary u w.1.2 := by
  have hxy : w.2 ≠ v.2 := fun h ↦ hne (Prod.ext (label_fixes_index he) h)
  have hyx : n - w.2 ≠ n - v.2 := fun h ↦ hxy (sub_right_inj.mp h)
  have hx := (label_distinct hxy (Prod.mk.inj he).1).1
  have hy := (label_distinct hyx (Prod.mk.inj he).2).1
  obtain ⟨_, hx', hy'⟩ := mem_reps.mp hw
  exact ⟨(mem_support.mp hx').resolve_right (fun hp ↦ hx (patch_fst hp)),
    (mem_support.mp hy').resolve_right (fun hp ↦ hy (patch_fst hp))⟩

private theorem ordinary_equation (hx : w.2 ∈ ordinary u w.1.1)
    (hy : n - w.2 ∈ ordinary u w.1.2) :
    w.2.1 ^ 2 / u w.1.1 + (n.1 - w.2.1) ^ 2 / u w.1.2 = n.2 := by
  have e : n.2 - w.2.2 = (n.1 - w.2.1) ^ 2 / u w.1.2 := (mem_ordinary.mp hy).1
  rw [← (mem_ordinary.mp hx).1, ← e, add_sub_cancel]

theorem fixed_index_two (hF : ringChar F ≠ 2) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (q : Fin m × Fin m) (n : F × F)
    (s : Finset (Row m F)) (hs : ∀ w ∈ s, w.1 = q ∧
      w.2 ∈ ordinary u w.1.1 ∧ n - w.2 ∈ ordinary u w.1.2) : s.card ≤ 2 := by
  have hc := parabola_card_le_two hF (hu _) (hu _) (hH q.1 q.2) rfl n.1 n.2
  refine le_trans ?_ hc
  apply card_le_card_of_injOn (fun w ↦ w.2.1)
  · intro w hw
    obtain ⟨e, hx, hy⟩ := hs w hw
    rw [← e]
    exact mem_filter.mpr ⟨mem_univ _, ordinary_equation hx hy⟩
  · intro w hw v hv h
    obtain ⟨ew, hx, _⟩ := hs w hw
    obtain ⟨ev, hy, _⟩ := hs v hv
    have e := ew.trans ev.symm
    refine Prod.ext e (Prod.ext h ?_)
    change w.2.1 = v.2.1 at h
    rw [(mem_ordinary.mp hx).1, (mem_ordinary.mp hy).1, e, h]

variable [DecidableEq ι]

/-- Maximum weight of a planar ordered label pair. -/
theorem label_weight (hF : ringChar F ≠ 2) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (S : Finset (Fin m × Fin m))
    (z : Fin m × Fin m → F) (C : F → ι) (n : F × F) (L : Label m F ι × Label m F ι) :
    ((reps S (support u z) (support u z) n).filter fun w ↦ pairLabel u C n w = L).card ≤ 2 := by
  let T := (reps S (support u z) (support u z) n).filter fun w ↦ pairLabel u C n w = L
  by_cases hc : T.card ≤ 1
  · exact hc.trans (by decide)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (lt_of_not_ge hc)
  apply fixed_index_two hF hu hH (L.1.1, L.2.1) n
  intro w hw
  obtain ⟨hr, he⟩ := mem_filter.mp hw
  refine ⟨congrArg (fun l ↦ (l.1.1, l.2.1)) he, ?_⟩
  by_cases hwa : w = a
  · exact collision_ordinary hr (fun e ↦ hab (hwa.symm.trans e))
      (he.trans (mem_filter.mp hb).2.symm)
  · exact collision_ordinary hr hwa (he.trans (mem_filter.mp ha).2.symm)

noncomputable def repeated (S : Finset (Fin m × Fin m)) (u : Fin m → F)
    (z : Fin m × Fin m → F) (C : F → ι) (n : F × F) : Finset (Row m F) :=
  let R := reps S (support u z) (support u z) n
  R.filter fun w ↦ ∃ v ∈ R, w ≠ v ∧ pairLabel u C n w = pairLabel u C n v

theorem mem_repeated : w ∈ repeated S u z C n ↔
    w ∈ reps S (support u z) (support u z) n ∧
      ∃ v ∈ reps S (support u z) (support u z) n,
        w ≠ v ∧ pairLabel u C n w = pairLabel u C n v := mem_filter

theorem repeated_card_le_twice (hF : ringChar F ≠ 2) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (S : Finset (Fin m × Fin m))
    (z : Fin m × Fin m → F) (C : F → ι) (n : F × F) :
    (repeated S u z C n).card ≤ ((repeated S u z C n).image Prod.fst).card * 2 := by
  let T := repeated S u z C n
  calc
    _ = ∑ q ∈ T.image Prod.fst, (T.filter fun w ↦ w.1 = q).card :=
      card_eq_sum_card_image Prod.fst T
    _ ≤ ∑ _ ∈ T.image Prod.fst, 2 := by
      refine sum_le_sum fun q _ ↦ fixed_index_two hF hu hH q n _ ?_
      intro w hw
      obtain ⟨hw, he⟩ := mem_filter.mp hw
      obtain ⟨hr, v, _, hne, hc⟩ := mem_repeated.mp hw
      exact ⟨he, collision_ordinary hr hne hc⟩
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- All radii at a fixed integer index sum have squares proportional to v/u.
The proportionality factor is allowed to depend on the target. -/
def Separated (u : Fin m → F) (C : F → ι) (k : ℕ) : Prop :=
  ∀ (j : ℕ) (T : Finset (Fin m × Fin m)), T ⊆ indexPairs m j →
    ∀ (d t : F) (r : Fin m × Fin m → F),
      (∀ q ∈ T, r q ≠ 0 ∧ (r q) ^ 2 = (u q.2 / u q.1) * d) →
      (∀ q ∈ T, C (t + r q) = C (t - r q)) → T.card < k

private theorem repeated_radius {H : F} (hu : ∀ i, u i ≠ 0) (hH : H ≠ 0)
    (hw : w ∈ repeated S u z C n) (hs : u w.1.1 + u w.1.2 = H) :
    ∃ r : F, (r ≠ 0 ∧ r ^ 2 = (u w.1.2 / u w.1.1) * ((H * n.2 - n.1 ^ 2) / H ^ 2)) ∧
      C (n.1 / H + r) = C (n.1 / H - r) := by
  obtain ⟨hr, v, hv, hne, he⟩ := mem_repeated.mp hw
  have hq := label_fixes_index he
  have hxy : w.2 ≠ v.2 := fun e ↦ hne (Prod.ext hq e)
  have hc := (label_distinct hxy (Prod.mk.inj he).1).2.2
  obtain ⟨hwx, hwy⟩ := collision_ordinary hr hne he
  obtain ⟨hvx, hvy⟩ := collision_ordinary hv hne.symm he.symm
  rw [← hq] at hvx hvy hc
  have hneq : w.2.1 ≠ v.2.1 := by
    intro e
    exact hxy (Prod.ext e (by rw [(mem_ordinary.mp hwx).1, (mem_ordinary.mp hvx).1, e]))
  have ey : v.2.1 ^ 2 / u w.1.1 + (n.1 - v.2.1) ^ 2 / u w.1.2 = n.2 := by
    rw [← (mem_ordinary.mp hvx).1, ← show n.2 - v.2.2 =
      (n.1 - v.2.1) ^ 2 / u w.1.2 from (mem_ordinary.mp hvy).1, add_sub_cancel]
  obtain ⟨hneg, hn⟩ := parabola_pair_symmetric (hu _) (hu _) hH hs hneq
    (ordinary_equation hwx hwy) ey
  refine ⟨w.2.1 / u w.1.1 - n.1 / H, ⟨hn, ?_⟩, ?_⟩
  · rw [← mul_div_assoc]
    exact (parabola_normalized_square (hu _) (hu _) hH hs _ _ _).mp
      (ordinary_equation hwx hwy)
  · have hright : n.1 / H - (w.2.1 / u w.1.1 - n.1 / H) = v.2.1 / u w.1.1 := by
      rw [sub_eq_add_neg, ← hneg]
      ring
    rw [hright, add_sub_cancel]
    exact hc

private theorem repeated_index_lt {t₀ : F} (sep : Separated u C k)
    (hs : ∀ i, u i = t₀ + i.val) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (j : ℕ)
    (T : Finset (Fin m × Fin m)) (hT : T ⊆ indexPairs m j)
    (hrep : T ⊆ (repeated S u z C n).image Prod.fst) : T.card < k := by
  let H := t₀ + t₀ + j
  have hr (q : Fin m × Fin m) (hq : q ∈ T) :
      ∃ r : F, (r ≠ 0 ∧ r ^ 2 = (u q.2 / u q.1) * ((H * n.2 - n.1 ^ 2) / H ^ 2)) ∧
        C (n.1 / H + r) = C (n.1 / H - r) := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (hrep hq)
    have e : u w.1.1 + u w.1.2 = H := slope_sum hs (hT hq)
    exact repeated_radius hu (e ▸ hH w.1.1 w.1.2) hw e
  choose! r hr₁ hr₂ using hr
  exact sep j T hT ((H * n.2 - n.1 ^ 2) / H ^ 2) (n.1 / H) r hr₁ hr₂

/-- A collision forces a nonzero discriminant, so all colliding slope pairs
with the same integer index sum already belong to one quadratic sign class.
This yields the factor four, sufficient for the manuscript's factor eight. -/
theorem repeated_mass {t₀ : F} (sep : Separated u C k)
    (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0)
    (z : Fin m × Fin m → F) (h : ℕ) (n : F × F) :
    (repeated (residues m h) u z C n).card ≤ 4 * (k - 1) := by
  let T := (repeated (residues m h) u z C n).image Prod.fst
  have hT : T ⊆ (T ∩ indexPairs m h) ∪ (T ∩ indexPairs m (h + m)) := by
    intro q hq
    obtain ⟨w, hw, e⟩ := mem_image.mp hq
    have hm := (mem_reps.mp (mem_repeated.mp hw).1).1
    rw [e] at hm
    exact mem_union.mpr ((mem_union.mp hm).imp
      (fun a ↦ mem_inter.mpr ⟨hq, a⟩) (fun b ↦ mem_inter.mpr ⟨hq, b⟩))
  have h₁ := repeated_index_lt sep hs hu hH h (T ∩ indexPairs m h)
    inter_subset_right (inter_subset_left (s₁ := T))
  have h₂ := repeated_index_lt sep hs hu hH (h + m) (T ∩ indexPairs m (h + m))
    inter_subset_right (inter_subset_left (s₁ := T))
  have hc := (card_le_card hT).trans (card_union_le _ _)
  apply (repeated_card_le_twice hF hu hH _ _ _ _).trans
  change T.card * 2 ≤ 4 * (k - 1)
  omega

end Erdos66.Plane
