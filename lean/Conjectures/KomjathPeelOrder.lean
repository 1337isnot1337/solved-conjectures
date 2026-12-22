import Conjectures.KomjathPeelClosure

/-!
Proof of the certificate criterion by cardinal induction. Each edge first
appears in a small hull. A finite witness in the union of earlier hulls
would force the edge itself to have appeared earlier.
-/

namespace KomjathPeel
open Set Cardinal
universe u
variable {X : Type u} {F : Set (Set X)}

private theorem countable_case (ha : Almost F) (h : F.Countable) : Nonempty (Ordering F) := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.mp h
  refine ⟨⟨fun A B => f A < f B, InvImage.wf f wellFounded_lt, ?_, ?_⟩⟩
  · intro A hA B hB hn
    exact lt_or_gt_of_ne fun e => hn (hf hA hB e)
  intro A hA
  let G := {B ∈ F | f B < f A}
  have hG : G.Finite := Set.Finite.of_injOn (t := Iio (f A)) (fun _ hB => hB.2)
    (hf.mono fun _ hB => hB.1) (Set.finite_Iio _)
  have hfin := hG.biUnion (t := fun B => A ∩ B) (fun B hB =>
    ha A hA B hB.1 (fun e => (ne_of_lt hB.2) (congrArg f e.symm)))
  refine hfin.subset ?_
  rintro x ⟨hx, B, hb, hr, hxb⟩
  exact mem_biUnion ⟨hb, hr⟩ ⟨hx, hxb⟩

variable {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]

private theorem concatenate (d : Set X → ι)
    (q : ∀ i : ι, Ordering {A ∈ F | d A = i})
    (h : ∀ A ∈ F, (A ∩ before F (fun B A => d B < d A) A).Finite) :
    Nonempty (Ordering F) := by
  let r := fun A B => d A < d B ∨ (d A = d B ∧ (q (d B)).r A B)
  refine ⟨⟨r, ?_, ?_, ?_⟩⟩
  · apply WellFounded.wellFounded_iff_has_min.mpr
    intro S hs
    obtain ⟨B, hb, hm⟩ := (InvImage.wf d wellFounded_lt).has_min S hs
    obtain ⟨A, ⟨ha, he⟩, hA⟩ :=
      (q (d B)).wf.has_min {A ∈ S | d A = d B} ⟨B, hb, rfl⟩
    refine ⟨A, ha, ?_⟩
    intro C hc hr
    rcases hr with hl | ⟨hca, hr⟩
    · exact hm C hc (hl.trans_eq he)
    · rw [he] at hr
      exact hA C ⟨hc, hca.trans he⟩ hr
  · intro A ha B hb hn
    rcases lt_trichotomy (d A) (d B) with hl | he | hl
    · exact Or.inl (Or.inl hl)
    · rcases (q (d B)).cmp A ⟨ha, he⟩ B ⟨hb, rfl⟩ hn with hl | hl
      · exact Or.inl (Or.inr ⟨he, hl⟩)
      · exact Or.inr (Or.inr ⟨he.symm, by rwa [he]⟩)
    · exact Or.inr (Or.inl hl)
  · intro A ha
    apply ((h A ha).union ((q (d A)).overlap A ⟨ha, rfl⟩)).subset
    rintro x ⟨hx, B, hb, hr, hxb⟩
    rcases hr with hl | ⟨he, hl⟩
    · exact Or.inl ⟨hx, B, hb, hl, hxb⟩
    · exact Or.inr ⟨hx, B, ⟨hb, he⟩, hl, hxb⟩

private theorem split (c : Certificates F) [Nonempty ι]
    (S : ι → Set (Set X)) (hm : Monotone S) (hc : ∀ A ∈ F, ∃ i, A ∈ S i)
    (hs : ∀ i, #(hull c (S i)) < #F)
    (ih : ∀ G ⊆ F, #G < #F → Nonempty (Ordering G)) : Nonempty (Ordering F) := by
  classical
  let I := fun A => {i | A ∉ F ∨ A ∈ hull c (S i)}
  have hn : ∀ A, (I A).Nonempty := by
    intro A
    by_cases ha : A ∈ F
    · obtain ⟨i, hi⟩ := hc A ha
      exact ⟨i, Or.inr (seed c hi)⟩
    exact ⟨Classical.arbitrary ι, Or.inl ha⟩
  let d := fun A => wellFounded_lt.min (I A) (hn A)
  have hd : ∀ A ∈ F, A ∈ hull c (S (d A)) := by
    intro A ha
    exact (wellFounded_lt.min_mem (I A) (hn A)).resolve_left (not_not.mpr ha)
  have layer (i : ι) : Nonempty (Ordering {A ∈ F | d A = i}) := by
    apply ih _ (fun _ ha => ha.1)
    apply lt_of_le_of_lt _ (hs i)
    exact mk_le_mk_of_subset fun A ha => ha.2 ▸ hd A ha.1
  apply concatenate d (fun i => (layer i).some)
  intro A ha
  by_contra hInf
  obtain ⟨t, ht, hf, hw⟩ := c.witness A ha _ inter_subset_left hInf
  obtain ⟨_, _, B, _, hb, _⟩ := Set.Infinite.nonempty hInf
  have : Nonempty (Iio (d A)) := ⟨⟨d B, hb⟩⟩
  obtain ⟨i, hi⟩ := bound (g := fun i : Iio (d A) => ⋃₀ hull c (S i))
    (fun _ _ h => sUnion_mono (hull_mono c (hm h))) hf (by
      intro x hx
      obtain ⟨C, hcF, hl, hxc⟩ := (ht hx).2
      exact ⟨⟨d C, hl⟩, C, hd C hcF, hxc⟩)
  exact (wellFounded_lt.not_lt_min (I A) (x := i.val) (Or.inr (closed c hi hf ha hw))) i.2

/-- The certificate criterion on any ground set, with no regularity assumption. -/
theorem ordered (ha : Almost F) (hc : ∀ A ∈ F, A.Countable) (c : Certificates F) :
    Nonempty (Ordering F) := by
  classical
  suffices ∀ κ : Cardinal.{u}, ∀ G ⊆ F, #G = κ → Nonempty (Ordering G) from
    this _ F Subset.rfl rfl
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro G hg hG
    have ha' : Almost G := fun A hA B hB => ha A (hg hA) B (hg hB)
    rcases le_or_gt κ ℵ₀ with hκ | hκ
    · exact countable_case ha' <| le_aleph0_iff_set_countable.mp (hG.le.trans hκ)
    let c' : Certificates G := ⟨c.D, c.small, fun A hA => c.witness A (hg hA)⟩
    let e := Classical.choice (Cardinal.eq.mp ((mk_ord_toType κ).trans hG.symm))
    have : Nonempty κ.ord.ToType := by
      apply Cardinal.mk_ne_zero_iff.mp
      rw [mk_ord_toType]
      exact ne_of_gt (aleph0_pos.trans hκ)
    let f := fun i => (e i).val
    refine split c' (fun i => f '' Iic i) (fun _ _ h => image_mono (Iic_subset_Iic.mpr h))
      ?_ ?_ (fun T ht h => ih #T (h.trans_eq hG) T (ht.trans hg) rfl)
    · intro A ha
      obtain ⟨i, hi⟩ := e.surjective ⟨A, ha⟩
      exact ⟨i, i, Set.mem_Iic.mpr le_rfl, congrArg Subtype.val hi⟩
    intro i
    let ν := max ℵ₀ #(Iio i)
    have hν : ℵ₀ ≤ ν := le_max_left _ _
    have hl : #(Iio i) < κ := by
      have h := mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType])
      rwa [mk_ord_toType] at h
    refine lt_of_le_of_lt (hull_small c' (fun A hA => hc A (hg hA)) ν hν ?_ ?_)
      ((max_lt hκ hl).trans_eq hG.symm)
    · rintro _ ⟨j, _, rfl⟩
      exact (e j).property
    · apply mk_image_le.trans
      rw [← Set.Iio_insert]
      exact mk_insert_le.trans <| (add_le_add (le_max_right _ _) (one_le_aleph0.trans hν)).trans
        (add_eq_self hν).le

end KomjathPeel
