import Conjectures.TutteGrowth.Sums

/-!
# Independence of separate parts

If `E` does not connect `v` and `u`, then the sums over the part around `v` and over the rest
factor, so `pP * pD = pV * pU`.
-/

set_option linter.unusedSectionVars false

namespace TutteGrowth

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {s : Setoid V} {E F F₁ F₂ E₁ E₂ : Finset (Sym2 V)}
  {v u x y : V} {w c : ℝ} {ζ : V → ℝ}

/-- Edges on the other side do not change the classes on this side. -/
theorem join_union_iff {A : Finset V} (hs : ∀ x y, s x y → x ∈ A → y ∈ A)
    (h₁ : ∀ x y, s(x, y) ∈ F₁ → x ∈ A) (h₂ : ∀ x y, s(x, y) ∈ F₂ → x ∉ A) (hx : x ∈ A) :
    join s (F₁ ∪ F₂) x y ↔ join s F₁ x y := by
  refine ⟨fun h => ?_, fun h => join_mono_right Finset.subset_union_left h⟩
  let r : Setoid V := ⟨fun a b => (a ∈ A ∧ b ∈ A ∧ join s F₁ a b) ∨ (a ∉ A ∧ b ∉ A), by
    refine ⟨fun a => ?_, ?_, ?_⟩
    · by_cases ha : a ∈ A
      · exact .inl ⟨ha, ha, (join s F₁).refl' a⟩
      · exact .inr ⟨ha, ha⟩
    · rintro a b (⟨ha, hb, h⟩ | ⟨ha, hb⟩)
      · exact .inl ⟨hb, ha, (join s F₁).symm' h⟩
      · exact .inr ⟨hb, ha⟩
    · rintro a b d (⟨ha, hb, h⟩ | ⟨ha, hb⟩) (⟨hb', hd, h'⟩ | ⟨hb', hd⟩)
      · exact .inl ⟨ha, hd, (join s F₁).trans' h h'⟩
      · exact absurd hb hb'
      · exact absurd hb' hb
      · exact .inr ⟨ha, hd⟩⟩
  have hr : join s (F₁ ∪ F₂) ≤ r := by
    refine join_le.2 ⟨fun a b hab => ?_, fun a b hab => ?_⟩
    · by_cases ha : a ∈ A
      · exact .inl ⟨ha, hs a b hab ha, le_join hab⟩
      · exact .inr ⟨ha, fun hb => ha (hs b a (s.symm' hab) hb)⟩
    · rcases Finset.mem_union.1 hab with hab | hab
      · exact .inl ⟨h₁ a b hab, h₁ b a (Sym2.eq_swap ▸ hab), join_edge hab⟩
      · exact .inr ⟨h₂ a b hab, h₂ b a (Sym2.eq_swap ▸ hab)⟩
  rcases hr h with ⟨-, -, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd hx h

theorem sum_powerset_union {M : Type*} [AddCommMonoid M] (hd : Disjoint E₁ E₂)
    (φ : Finset (Sym2 V) → M) :
    ∑ F ∈ (E₁ ∪ E₂).powerset, φ F = ∑ F₁ ∈ E₁.powerset, ∑ F₂ ∈ E₂.powerset, φ (F₁ ∪ F₂) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun F => (F ∩ E₁, F ∩ E₂)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro F _
    simp [Finset.inter_subset_right]
  · intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    exact Finset.mem_powerset.2 (Finset.union_subset_union (Finset.mem_powerset.1 h₁)
      (Finset.mem_powerset.1 h₂))
  · intro F hF
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 (Finset.mem_powerset.1 hF)]
  · intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powerset] at h₁ h₂
    ext1
    · simp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 h₁,
        Finset.disjoint_iff_inter_eq_empty.1 (hd.symm.mono_left h₂), Finset.union_empty]
    · simp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 h₂,
        Finset.disjoint_iff_inter_eq_empty.1 (hd.mono_left h₁), Finset.empty_union]
  · intro F hF
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 (Finset.mem_powerset.1 hF)]

open scoped Classical in
/-- The product of the factors of the classes that meet `A`, except that of `v`. -/
noncomputable def part (c : ℝ) (ζ : V → ℝ) (r : Setoid V) (A : Finset V) (v : V) : ℝ :=
  ∏ X ∈ (A.image (cls r)).erase (cls r v), fac c ζ X

theorem part_congr {r r' : Setoid V} {A : Finset V} (hv : v ∈ A)
    (h : ∀ x ∈ A, cls r x = cls r' x) : part c ζ r A v = part c ζ r' A v := by
  classical
  rw [part, part, h v hv, Finset.image_congr (g := cls r')]
  exact fun x hx => h x hx

theorem rest₂_eq_part {r : Setoid V} {A : Finset V} (hv : v ∈ A) (hu : u ∉ A)
    (h : ∀ x y, r x y → x ∈ A → y ∈ A) : rest₂ c ζ r v u = part c ζ r A v * part c ζ r Aᶜ u := by
  classical
  rw [part, part, ← Finset.prod_union]
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext X
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_compl, mem_classes]
    constructor
    · rintro ⟨hu', hv', x, rfl⟩
      by_cases hx : x ∈ A
      · exact .inl ⟨hv', x, hx, rfl⟩
      · exact .inr ⟨hu', x, hx, rfl⟩
    · rintro (⟨hv', x, hx, rfl⟩ | ⟨hu', x, hx, rfl⟩)
      · exact ⟨fun he => hu (h x u (cls_eq_iff.1 he) hx), hv', x, rfl⟩
      · exact ⟨hu', fun he => hx (h v x (r.symm' (cls_eq_iff.1 he)) hv), x, rfl⟩
  · rw [Finset.disjoint_left]
    intro X hX hX'
    obtain ⟨-, hX⟩ := Finset.mem_erase.1 hX
    obtain ⟨-, hX'⟩ := Finset.mem_erase.1 hX'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hX'
    exact Finset.mem_compl.1 hy (h x y (r.symm' (cls_eq_iff.1 he)) hx)

theorem cs_split {A : Finset V} (hd : Disjoint E₁ E₂) (hs : ∀ x y, s x y → x ∈ A → y ∈ A)
    (h₁ : ∀ x y, s(x, y) ∈ E₁ → x ∈ A) (h₂ : ∀ x y, s(x, y) ∈ E₂ → x ∉ A)
    (a b : Setoid V → ℝ) {g : Setoid V → ℝ}
    (ha : ∀ r r' : Setoid V, (∀ x ∈ A, cls r x = cls r' x) → a r = a r')
    (hb : ∀ r r' : Setoid V, (∀ x ∈ Aᶜ, cls r x = cls r' x) → b r = b r')
    (hg : ∀ F ⊆ E₁ ∪ E₂, g (join s F) = a (join s F) * b (join s F)) :
    cs w s (E₁ ∪ E₂) g = cs w s E₁ a * cs w s E₂ b := by
  rw [cs, sum_powerset_union hd, cs, cs, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun F₁ hF₁ => Finset.sum_congr rfl fun F₂ hF₂ => ?_
  rw [Finset.mem_powerset] at hF₁ hF₂
  rw [Finset.card_union_of_disjoint (hd.mono hF₁ hF₂), pow_add,
    hg _ (Finset.union_subset_union hF₁ hF₂), ha (join s (F₁ ∪ F₂)) (join s F₁),
    hb (join s (F₁ ∪ F₂)) (join s F₂)]
  · ring
  · intro x hx
    ext y
    rw [mem_cls, mem_cls, Finset.union_comm]
    refine join_union_iff (A := Aᶜ) ?_ ?_ ?_ hx
    · intro x y hxy hx
      exact Finset.mem_compl.2 fun hy => Finset.mem_compl.1 hx (hs y x (s.symm' hxy) hy)
    · exact fun x y h => Finset.mem_compl.2 (h₂ x y (hF₂ h))
    · exact fun x y h hx => Finset.mem_compl.1 hx (h₁ x y (hF₁ h))
  · intro x hx
    ext y
    rw [mem_cls, mem_cls]
    exact join_union_iff hs (fun x y h => h₁ x y (hF₁ h)) (fun x y h => h₂ x y (hF₂ h)) hx

/-- The classes of `v` and of `u` can be prescribed separately. -/
theorem exists_common (h : ¬ join s E v u) (hF₁ : F₁ ⊆ E) (hF₂ : F₂ ⊆ E) :
    ∃ F ⊆ E, cls (join s F) v = cls (join s F₁) v ∧ cls (join s F) u = cls (join s F₂) u := by
  classical
  set A := cls (join s E) v with hA
  have hv : v ∈ A := self_mem_cls
  have hu : u ∉ A := fun hu => h (mem_cls.1 hu)
  have hcl : ∀ F ⊆ E, ∀ x y, join s F x y → x ∈ A → y ∈ A := fun F hF x y hxy hx =>
    mem_cls.2 ((join s E).trans' (mem_cls.1 hx) (join_mono_right hF hxy))
  have hs : ∀ x y, s x y → x ∈ A → y ∈ A := fun x y hxy =>
    hcl ∅ (Finset.empty_subset _) x y (le_join hxy)
  have hs' : ∀ x y, s x y → x ∈ Aᶜ → y ∈ Aᶜ := fun x y hxy hx =>
    Finset.mem_compl.2 fun hy => Finset.mem_compl.1 hx (hs y x (s.symm' hxy) hy)
  let P : Sym2 V → Prop := fun e => ∀ x ∈ e, x ∈ A
  have h₁ : ∀ F ⊆ E, ∀ x y, s(x, y) ∈ F.filter P → x ∈ A := fun F _ x y hxy =>
    (Finset.mem_filter.1 hxy).2 x (Sym2.mem_mk_left _ _)
  have h₂ : ∀ F ⊆ E, ∀ x y, s(x, y) ∈ F.filter (fun e => ¬ P e) → x ∉ A := by
    intro F hF x y hxy hx
    obtain ⟨hE', hn⟩ := Finset.mem_filter.1 hxy
    refine hn fun z hz => ?_
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hx
    · exact hcl F hF _ _ (join_edge hE') hx
  have k₁ : ∀ F ⊆ E, ∀ F' ⊆ E, cls (join s (F.filter P ∪ F'.filter fun e => ¬ P e)) v =
      cls (join s (F.filter P)) v := by
    intro F hF F' hF'
    ext y
    rw [mem_cls, mem_cls]
    exact join_union_iff hs (h₁ F hF) (h₂ F' hF') hv
  have k₂ : ∀ F ⊆ E, ∀ F' ⊆ E, cls (join s (F.filter P ∪ F'.filter fun e => ¬ P e)) u =
      cls (join s (F'.filter fun e => ¬ P e)) u := by
    intro F hF F' hF'
    ext y
    rw [mem_cls, mem_cls, Finset.union_comm]
    exact join_union_iff hs' (fun x y h => Finset.mem_compl.2 (h₂ F' hF' x y h))
      (fun x y h hx => Finset.mem_compl.1 hx (h₁ F hF x y h)) (Finset.mem_compl.2 hu)
  refine ⟨F₁.filter P ∪ F₂.filter fun e => ¬ P e, Finset.union_subset
    ((Finset.filter_subset _ _).trans hF₁) ((Finset.filter_subset _ _).trans hF₂), ?_, ?_⟩
  · rw [k₁ F₁ hF₁ F₂ hF₂, ← k₁ F₁ hF₁ F₁ hF₁, Finset.filter_union_filter_not_eq]
  · rw [k₂ F₁ hF₁ F₂ hF₂, ← k₂ F₂ hF₂ F₂ hF₂, Finset.filter_union_filter_not_eq]

/-- The two sides of a pair that `E` does not connect are independent. -/
theorem pP_mul_pD (h : ¬ join s E v u) :
    pP w c s E ζ v u * pD w c s E ζ v u = pV w c s E ζ v u * pU w c s E ζ v u := by
  classical
  set A := cls (join s E) v with hA
  have hv : v ∈ A := self_mem_cls
  have hu : u ∉ A := fun hu => h (mem_cls.1 hu)
  have hcl : ∀ F ⊆ E, ∀ x y, join s F x y → x ∈ A → y ∈ A := fun F hF x y hxy hx =>
    mem_cls.2 ((join s E).trans' (mem_cls.1 hx) (join_mono_right hF hxy))
  set E₁ := E.filter fun e => ∀ x ∈ e, x ∈ A
  set E₂ := E.filter fun e => ¬ ∀ x ∈ e, x ∈ A
  have hE : E = E₁ ∪ E₂ := (Finset.filter_union_filter_not_eq _ _).symm
  have hd : Disjoint E₁ E₂ := Finset.disjoint_filter_filter_not _ _ _
  have hs : ∀ x y, s x y → x ∈ A → y ∈ A := fun x y hxy =>
    hcl ∅ (Finset.empty_subset _) x y (le_join hxy)
  have h₁ : ∀ x y, s(x, y) ∈ E₁ → x ∈ A := fun x y hxy =>
    (Finset.mem_filter.1 hxy).2 x (Sym2.mem_mk_left _ _)
  have h₂ : ∀ x y, s(x, y) ∈ E₂ → x ∉ A := by
    intro x y hxy hx
    obtain ⟨hE', hn⟩ := Finset.mem_filter.1 hxy
    refine hn fun z hz => ?_
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hx
    · exact hcl E subset_rfl _ _ (join_edge hE') hx
  have hn : ∀ F ⊆ E₁ ∪ E₂, ¬ join s F v u := fun F hF hc =>
    h (join_mono_right (hE ▸ hF) hc)
  have hr : ∀ F ⊆ E₁ ∪ E₂, rest₂ c ζ (join s F) v u =
      part c ζ (join s F) A v * part c ζ (join s F) Aᶜ u := fun F hF =>
    rest₂_eq_part hv hu (hcl F (hE ▸ hF))
  have ha : ∀ r r' : Setoid V, (∀ x ∈ A, cls r x = cls r' x) →
      part c ζ r A v = part c ζ r' A v := fun r r' H => part_congr hv H
  have hb : ∀ r r' : Setoid V, (∀ x ∈ Aᶜ, cls r x = cls r' x) →
      part c ζ r Aᶜ u = part c ζ r' Aᶜ u := fun r r' H => part_congr (Finset.mem_compl.2 hu) H
  have ha' : ∀ r r' : Setoid V, (∀ x ∈ A, cls r x = cls r' x) →
      mono ζ (cls r v) * part c ζ r A v = mono ζ (cls r' v) * part c ζ r' A v := fun r r' H => by
    rw [ha r r' H, H v hv]
  have hb' : ∀ r r' : Setoid V, (∀ x ∈ Aᶜ, cls r x = cls r' x) →
      mono ζ (cls r u) * part c ζ r Aᶜ u = mono ζ (cls r' u) * part c ζ r' Aᶜ u := fun r r' H => by
    rw [hb r r' H, H u (Finset.mem_compl.2 hu)]
  rw [hE, pP, pD, pV, pU, cs_split hd hs h₁ h₂ _ _ ha hb hr,
    cs_split hd hs h₁ h₂ _ _ ha' hb' fun F hF => by rw [ite_eq_right (hn F hF), hr F hF]; ring,
    cs_split hd hs h₁ h₂ _ _ ha' hb fun F hF => by rw [ite_eq_right (hn F hF), hr F hF]; ring,
    cs_split hd hs h₁ h₂ _ _ ha hb' fun F hF => by rw [ite_eq_right (hn F hF), hr F hF]; ring]
  ring

end TutteGrowth
