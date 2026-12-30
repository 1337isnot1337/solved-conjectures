import Conjectures.OrderedStarCliques.Triples

/-!
# Embedding `F_{P,q+1}` with the help of a model partition
-/

namespace OrderedStarCliques

open Finset FullStarMatching

variable {V : Type*}

/-- Successive choice of vertices that are pairwise related. -/
theorem exists_pick [Nonempty V] {κ : Type*} {R : V → V → Prop} (hR : ∀ x y, R x y → R y x)
    {X : Finset V} {e r : ℕ} (T : κ → Finset V) (s : Finset κ) (hr : s.card ≤ r)
    (hT : ∀ i ∈ s, T i ⊆ X) (he : ∀ i ∈ s, ∀ v ∈ T i, {y ∈ (X : Set V) | ¬ R v y}.ncard ≤ e)
    (hc : ∀ i ∈ s, r * e < (T i).card) :
    ∃ v : κ → V, (∀ i ∈ s, v i ∈ T i) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R (v i) (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary V, by simp, by simp⟩
  | insert k s hk ih =>
    rw [card_insert_of_notMem hk] at hr
    obtain ⟨v, hv, hvR⟩ := ih (by omega) (fun i hi => hT i (mem_insert_of_mem hi))
      (fun i hi => he i (mem_insert_of_mem hi)) (fun i hi => hc i (mem_insert_of_mem hi))
    let Z := s.biUnion fun i => X.filter fun y => ¬ R (v i) y
    have hZ : Z.card ≤ s.card * e := by
      refine card_biUnion_le_card_mul _ _ _ fun i hi => ?_
      have h1 := he i (mem_insert_of_mem hi) (v i) (hv i hi)
      have h2 : {y ∈ (X : Set V) | ¬ R (v i) y} = ((X.filter fun y => ¬ R (v i) y : Finset V) : Set V) := by
        ext y; simp
      rwa [h2, Set.ncard_coe_finset] at h1
    obtain ⟨z, hz, hzZ⟩ : ∃ z ∈ T k, z ∉ Z := by
      refine exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt ?_ (hc k (mem_insert_self _ _)))
      exact hZ.trans (Nat.mul_le_mul_right _ (by omega))
    have hzR : ∀ i ∈ s, R (v i) z := by
      intro i hi
      by_contra hno
      exact hzZ (mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨hT k (mem_insert_self _ _) hz, hno⟩⟩)
    have hne : ∀ i ∈ s, i ≠ k := by rintro i hi rfl; exact hk hi
    refine ⟨Function.update v k z, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · simpa using hz
      · rw [Function.update_of_ne (hne i hi)]; exact hv i hi
    · intro i hi j hj hij
      rcases mem_insert.1 hi with hi | hi <;> rcases mem_insert.1 hj with hj | hj
      · exact absurd (hi.trans hj.symm) hij
      · rw [hi, Function.update_self, Function.update_of_ne (hne j hj)]; exact hR _ _ (hzR j hj)
      · rw [hj, Function.update_self, Function.update_of_ne (hne i hi)]; exact hzR i hi
      · rw [Function.update_of_ne (hne i hi), Function.update_of_ne (hne j hj)]
        exact hvR i hi j hj hij

variable [DecidableEq V] [Fintype V] {H : Finset (Finset V)}

/-- The pair `x y` has exactly the colors of the model with parts `p` and partite colors `I`. -/
def Md (H : Finset (Finset V)) (A I : Finset V) {h : ℕ} (p : V → Fin h) (x y : V) : Prop :=
  x ≠ y ∧ ∀ c ∈ A, (c ∈ tl H x y ↔ (c ∈ I → p x ≠ p y))

theorem Md.symm {A I : Finset V} {h : ℕ} {p : V → Fin h} {x y : V} (hm : Md H A I p x y) :
    Md H A I p y x :=
  ⟨hm.1.symm, fun c hc => by rw [tl_comm, hm.2 c hc]; exact forall_congr' fun _ => ne_comm⟩

omit [Fintype V] in
/-- A clique whose pairs have all the prescribed colors. -/
theorem realize_sub {C : V → V → Finset V} {Γ : Finset V} : ∀ {Q : Finset V},
    (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Γ ⊆ C x y) → Q.card = Γ.card + 1 → Realize C Q Γ := by
  induction Γ using Finset.induction_on with
  | empty =>
    intro Q _ hc
    obtain ⟨x, rfl⟩ := card_eq_one.1 (by simpa using hc)
    exact .single x
  | insert c Γ hcΓ ih =>
    intro Q hfull hc
    rw [card_insert_of_notMem hcΓ] at hc
    obtain ⟨x, hx⟩ : Q.Nonempty := card_pos.1 (by omega)
    rw [← insert_erase hx]
    refine .cons (notMem_erase _ _) hcΓ (fun v hv => ?_) (ih ?_ ?_)
    · exact hfull x hx v (mem_of_mem_erase hv) (ne_of_mem_erase hv).symm (mem_insert_self _ _)
    · exact fun a ha b hb hab => (subset_insert _ _).trans
        (hfull a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab)
    · rw [card_erase_of_mem hx]; omega

/-- Vertices of `Q₁` use complete colors and come first, one vertex from each of several parts
follows. -/
theorem realize_model {A I : Finset V} {h : ℕ} {p : V → Fin h} {Q₀ Q₁ Γ₀ Γ₁ : Finset V}
    (hQ : Disjoint Q₁ Q₀) (hp : Set.InjOn p Q₀)
    (hM : ∀ x ∈ Q₁ ∪ Q₀, ∀ y ∈ Q₁ ∪ Q₀, x ≠ y → Md H A I p x y)
    (h0 : Γ₀ ⊆ A) (h0c : Q₀.card = Γ₀.card + 1) (h1 : Γ₁ ⊆ A \ I) (h1c : Q₁.card = Γ₁.card)
    (hd : Disjoint Γ₁ Γ₀) : Realize (tl H) (Q₁ ∪ Q₀) (Γ₁ ∪ Γ₀) := by
  have base : Realize (tl H) Q₀ Γ₀ := by
    refine realize_sub (fun x hx y hy hxy c hc => ?_) h0c
    exact ((hM x (mem_union_right _ hx) y (mem_union_right _ hy) hxy).2 c (h0 hc)).2
      fun _ h => hxy (hp hx hy h)
  obtain ⟨v₀, -⟩ : Q₀.Nonempty := card_pos.1 (by omega)
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨g, hg, hgΓ⟩ := exists_injOn Q₁ Γ₁ h1c.le
  have h2 : Q₁.image g = Γ₁ :=
    eq_of_subset_of_card_le (image_subset_iff.2 hgΓ) (by rw [card_image_of_injOn hg, h1c])
  rw [← h2]
  refine base.union Q₁ g hg hQ (fun r hr => ?_) (fun r hr v hv hvr => ?_)
  · exact disjoint_left.1 hd (hgΓ r hr)
  · obtain ⟨h3, h4⟩ := mem_sdiff.1 (h1 (hgΓ r hr))
    exact ((hM r (mem_union_left _ hr) v hv hvr.symm).2 _ h3).2 fun h5 => absurd h5 h4

/-- Choice of one vertex in each part and `m` further vertices in the part `j₀`, all consistent
with the model. -/
theorem exists_model_clique {A I X : Finset V} {h : ℕ} {p : V → Fin h} {e m : ℕ}
    (T : Fin h → Finset V) (j₀ : Fin h) (hT : ∀ j, ∀ v ∈ T j, v ∈ X ∧ p v = j)
    (he : ∀ j, ∀ v ∈ T j, {y ∈ (X : Set V) | ¬ Md H A I p v y}.ncard ≤ e)
    (hc : ∀ j, (h + m) * e < (T j).card) :
    ∃ (v : Fin h → V) (Q₁ : Finset V), (∀ j, v j ∈ T j) ∧ Q₁ ⊆ T j₀ ∧ Q₁.card = m ∧
      Disjoint Q₁ (univ.image v) ∧
      ∀ x ∈ Q₁ ∪ univ.image v, ∀ y ∈ Q₁ ∪ univ.image v, x ≠ y → Md H A I p x y := by
  obtain ⟨v₀, -⟩ : (T j₀).Nonempty := card_pos.1 (by have := hc j₀; omega)
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨v, hv, hR⟩ := exists_pick (R := Md H A I p) (fun _ _ => Md.symm) (X := X) (r := h + m)
    (Sum.elim T fun _ : Fin m => T j₀) univ (by simp)
    (by rintro (i | i) - v hv <;> exact (hT _ v hv).1)
    (by rintro (i | i) - v hv <;> exact he _ v hv)
    (by rintro (i | i) - <;> exact hc _)
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    exact (hR i (mem_univ _) j (mem_univ _) hne).1 hij
  refine ⟨v ∘ Sum.inl, univ.image (v ∘ Sum.inr), fun j => hv (.inl j) (mem_univ _), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact hv (.inr i) (mem_univ _)
  · rw [card_image_of_injective _ (hinj.comp Sum.inr_injective)]; simp
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j, -, hj⟩ := mem_image.1 hx'
    exact absurd (hinj hj) (by simp)
  · have hmem : ∀ x ∈ univ.image (v ∘ Sum.inr) ∪ univ.image (v ∘ Sum.inl), ∃ i, v i = x := by
      intro x hx
      rcases mem_union.1 hx with hx | hx <;> obtain ⟨i, -, rfl⟩ := mem_image.1 hx <;> exact ⟨_, rfl⟩
    intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := hmem x hx
    obtain ⟨j, rfl⟩ := hmem y hy
    exact hR i (mem_univ _) j (mem_univ _) (fun h => hxy (h ▸ rfl))

section
variable {q : ℕ} {A I X : Finset V} {h : ℕ} {p : V → Fin h} {e : ℕ}

/-- No vertex has many neighbors in every part in one partite color. -/
theorem no_color_everywhere (hH : IsTripleSystem H) (hF : ¬ ContainsFP (q + 1) H)
    (hAX : Disjoint A X) (hIA : I ⊆ A) (hhI : h ≤ I.card) (hh : 1 ≤ h) (hq : h ≤ q)
    (hJ : q - h ≤ (A \ I).card)
    {x c : V} (hx : x ∈ X) (hc : c ∈ I) (T : Fin h → Finset V)
    (hT : ∀ j, ∀ v ∈ T j, v ∈ X ∧ p v = j ∧ ({c, x, v} : Finset V) ∈ H)
    (he : ∀ j, ∀ v ∈ T j, {y ∈ (X : Set V) | ¬ Md H A I p v y}.ncard ≤ e)
    (hcard : ∀ j, q * e < (T j).card) : False := by
  obtain ⟨v, Q₁, hv, hQ₁, hQ₁c, hdis, hM⟩ := exists_model_clique (m := q - h) T ⟨0, hh⟩
    (fun j w hw => ⟨(hT j w hw).1, (hT j w hw).2.1⟩) he
    (fun j => by rw [Nat.add_sub_cancel' hq]; exact hcard j)
  have hpv : ∀ j, p (v j) = j := fun j => (hT j _ (hv j)).2.1
  have hvinj : Function.Injective v := fun i j hij => by rw [← hpv i, ← hpv j, hij]
  obtain ⟨Γ₀, hΓ₀, hΓ₀c⟩ := exists_subset_card_eq (show h - 1 ≤ (I.erase c).card by
    rw [card_erase_of_mem hc]; omega)
  obtain ⟨Γ₁, hΓ₁, hΓ₁c⟩ := exists_subset_card_eq hJ
  have hall : ∀ w ∈ Q₁ ∪ univ.image v, ∃ j, w ∈ T j := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · exact ⟨_, hQ₁ hw⟩
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hw; exact ⟨j, hv j⟩
  have hR := realize_model (H := H) hdis
    (by intro a ha b hb hab
        obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 ha)
        obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
        rw [hpv, hpv] at hab; rw [hab]) hM
    (hΓ₀.trans ((erase_subset _ _).trans hIA))
    (by rw [card_image_of_injective _ hvinj, card_univ, Fintype.card_fin]; omega) hΓ₁
    (by omega)
    (disjoint_of_subset_left hΓ₁ (disjoint_of_subset_right (hΓ₀.trans (erase_subset _ _))
      sdiff_disjoint))
  have hxn : x ∉ Q₁ ∪ univ.image v := by
    intro hx'
    obtain ⟨j, hj⟩ := hall x hx'
    have := hH _ (hT j x hj).2.2
    rw [pair_eq_singleton] at this
    exact absurd this (by have := card_le_two (a := c) (b := x); omega)
  have hcn : c ∉ Γ₁ ∪ Γ₀ := by
    rw [mem_union, not_or]
    exact ⟨fun h => (mem_sdiff.1 (hΓ₁ h)).2 hc, fun h => (notMem_erase c I) (hΓ₀ h)⟩
  have hR' := Realize.cons hxn hcn (fun w hw => mem_tl.2 (by
    obtain ⟨j, hj⟩ := hall w hw; exact (hT j w hj).2.2)) hR
  refine hF (containsFP_of_realize hR' ?_ ?_)
  · refine hAX.symm.mono ?_ ?_
    · exact insert_subset hx fun w hw => by obtain ⟨j, hj⟩ := hall w hw; exact (hT j w hj).1
    · exact insert_subset (hIA hc) (union_subset (hΓ₁.trans sdiff_subset)
        (hΓ₀.trans ((erase_subset _ _).trans hIA)))
  · rw [hR'.card_eq, card_insert_of_notMem hcn, card_union_of_disjoint
      (disjoint_of_subset_left hΓ₁ (disjoint_of_subset_right (hΓ₀.trans (erase_subset _ _))
      sdiff_disjoint)), hΓ₀c, hΓ₁c]
    omega

/-- A triple with two partite colors `a, b` and a vertex `x` that has color `b` to many vertices of
every part but one. -/
theorem no_two_partite (hH : IsTripleSystem H) (hF : ¬ ContainsFP (q + 1) H)
    (hAX : Disjoint A X) (hIA : I ⊆ A) (hhI : h ≤ I.card) (hh : 2 ≤ h) (hq : h ≤ q)
    (hJ : q - h ≤ (A \ I).card)
    {x a b : V} (hx : x ∈ X) (ha : a ∈ I) (hb : b ∈ I) (habx : ({a, b, x} : Finset V) ∈ H)
    (d : Fin h) (T : Fin h → Finset V) (hT : ∀ j, ∀ v ∈ T j, v ∈ X ∧ p v = j)
    (hTd : x ∉ T d) (hTx : ∀ j, j ≠ d → ∀ v ∈ T j, ({b, x, v} : Finset V) ∈ H)
    (he : ∀ j, ∀ v ∈ T j, {y ∈ (X : Set V) | ¬ Md H A I p v y}.ncard ≤ e)
    (hcard : ∀ j, q * e < (T j).card) : False := by
  have hab : a ≠ b := by
    rintro rfl
    have := hH _ habx
    rw [insert_eq_of_mem (mem_insert_self _ _)] at this
    exact absurd this (by have := card_le_two (a := a) (b := x); omega)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin h, j₀ ≠ d := by
    have : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.2 hh
    exact exists_ne d
  obtain ⟨v, Q₁, hv, hQ₁, hQ₁c, hdis, hM⟩ := exists_model_clique (m := q - h) T j₀ hT he
    (fun j => by rw [Nat.add_sub_cancel' hq]; exact hcard j)
  have hpv : ∀ j, p (v j) = j := fun j => (hT j _ (hv j)).2
  have hvinj : Function.Injective v := fun i j hij => by rw [← hpv i, ← hpv j, hij]
  set y := v d with hy
  set Q₀ := (univ.erase d).image v with hQ₀
  have hsub : Q₁ ∪ Q₀ ⊆ Q₁ ∪ univ.image v :=
    union_subset_union_right (image_subset_image (erase_subset _ _))
  have hyn : y ∈ Q₁ ∪ univ.image v := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  obtain ⟨Γ₀, hΓ₀, hΓ₀c⟩ := exists_subset_card_eq (show h - 2 ≤ ((I.erase a).erase b).card by
    rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hb⟩), card_erase_of_mem ha]; omega)
  have hΓ₀I : Γ₀ ⊆ I := hΓ₀.trans ((erase_subset _ _).trans (erase_subset _ _))
  obtain ⟨Γ₁, hΓ₁, hΓ₁c⟩ := exists_subset_card_eq hJ
  have hΓd : Disjoint Γ₁ Γ₀ :=
    disjoint_of_subset_left hΓ₁ (disjoint_of_subset_right hΓ₀I sdiff_disjoint)
  have hall : ∀ w ∈ Q₁ ∪ Q₀, ∃ j, j ≠ d ∧ w ∈ T j := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · exact ⟨_, hj₀, hQ₁ hw⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hw; exact ⟨j, ne_of_mem_erase hj, hv j⟩
  have hR := realize_model (H := H) (p := p)
    (disjoint_of_subset_right (image_subset_image (erase_subset d univ)) hdis)
    (by intro r hr s hs hrs
        obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hr)
        obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hs)
        rw [hpv, hpv] at hrs; rw [hrs])
    (fun r hr s hs => hM r (hsub hr) s (hsub hs))
    (hΓ₀I.trans hIA)
    (by rw [card_image_of_injective _ hvinj, card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fin]; omega) hΓ₁ (by omega) hΓd
  have hXmem : ∀ w ∈ Q₁ ∪ Q₀, w ∈ X := fun w hw => by
    obtain ⟨j, -, hj⟩ := hall w hw; exact (hT j w hj).1
  have hyX : y ∈ X := (hT d _ (hv d)).1
  have hΓA : Γ₁ ∪ Γ₀ ⊆ A := union_subset (hΓ₁.trans sdiff_subset) (hΓ₀I.trans hIA)
  have hnA : ∀ w ∈ X, w ∉ A := fun w hw hA => disjoint_left.1 hAX hA hw
  -- the star at `a` in color `y`
  have hR1 : Realize (tl H) (insert a (Q₁ ∪ Q₀)) (insert y (Γ₁ ∪ Γ₀)) := by
    refine .cons (fun h => hnA _ (hXmem a h) (hIA ha)) (fun h => hnA y hyX (hΓA h))
      (fun w hw => mem_tl.2 ?_) hR
    obtain ⟨j, hj, hw'⟩ := hall w hw
    have hyw : p y ≠ p w := by rw [hy, hpv, (hT j w hw').2]; exact hj.symm
    have h1 := (hM y hyn w (hsub hw) (fun h => hyw (h ▸ rfl))).2 a (hIA ha)
    have h2 := mem_tl.1 (h1.2 fun _ => hyw)
    rwa [insert_comm] at h2
  have hxy : x ≠ y := fun h => hTd (h ▸ hv d)
  have hxn : x ∉ insert a (Q₁ ∪ Q₀) := by
    rw [mem_insert, not_or]
    refine ⟨fun h => hnA x hx (h ▸ hIA ha), fun hx' => ?_⟩
    obtain ⟨j, hj, hj'⟩ := hall x hx'
    have := hH _ (hTx j hj x hj')
    rw [pair_eq_singleton] at this
    exact absurd this (by have := card_le_two (a := b) (b := x); omega)
  have hbΓ : b ∉ Γ₁ ∪ Γ₀ := by
    rw [mem_union, not_or]
    exact ⟨fun h => (mem_sdiff.1 (hΓ₁ h)).2 hb, fun h => (notMem_erase b _) (hΓ₀ h)⟩
  have hbn : b ∉ insert y (Γ₁ ∪ Γ₀) := by
    rw [mem_insert, not_or]
    exact ⟨fun h => hnA y hyX (h ▸ hIA hb), hbΓ⟩
  have hR2 := Realize.cons hxn hbn (fun w hw => mem_tl.2 (by
    rcases mem_insert.1 hw with rfl | hw
    · rw [show ({b, x, w} : Finset V) = {w, b, x} by ext z; simp; tauto]; exact habx
    · obtain ⟨j, hj, hj'⟩ := hall w hw; exact hTx j hj w hj')) hR1
  have haΓ : a ∉ Γ₁ ∪ Γ₀ := by
    rw [mem_union, not_or]
    exact ⟨fun h => (mem_sdiff.1 (hΓ₁ h)).2 ha,
      fun h => (notMem_erase a I) (mem_of_mem_erase (hΓ₀ h))⟩
  have hyQ : y ∉ Q₁ ∪ Q₀ := by
    intro h
    obtain ⟨j, hj, hj'⟩ := hall y h
    exact hj (by rw [← (hT j y hj').2, hy, hpv])
  refine hF (containsFP_of_realize hR2 ?_ ?_)
  · have f1 : x ≠ b := fun h => hnA x hx (h ▸ hIA hb)
    have f2 : x ∉ Γ₁ ∪ Γ₀ := fun h => hnA x hx (hΓA h)
    have f3 : b ∉ Q₁ ∪ Q₀ := fun h => hnA b (hXmem b h) (hIA hb)
    have f4 : a ≠ y := fun h => hnA y hyX (h ▸ hIA ha)
    have f5 : Disjoint (Q₁ ∪ Q₀) (Γ₁ ∪ Γ₀) := hAX.symm.mono hXmem hΓA
    rw [disjoint_left]
    intro z hz hz'
    rcases mem_insert.1 hz with rfl | hz
    · rcases mem_insert.1 hz' with h | hz'
      · exact f1 h
      · rcases mem_insert.1 hz' with h | hz'
        · exact hxy h
        · exact f2 hz'
    · rcases mem_insert.1 hz with rfl | hz
      · rcases mem_insert.1 hz' with h | hz'
        · exact hab h
        · rcases mem_insert.1 hz' with h | hz'
          · exact f4 h
          · exact haΓ hz'
      · rcases mem_insert.1 hz' with rfl | hz'
        · exact f3 hz
        · rcases mem_insert.1 hz' with rfl | hz'
          · exact hyQ hz
          · exact disjoint_left.1 f5 hz hz'
  · rw [hR2.card_eq, card_insert_of_notMem hbn, card_insert_of_notMem (fun h => hnA y hyX (hΓA h)),
      card_union_of_disjoint hΓd, hΓ₀c, hΓ₁c]
    omega

/-- Fresh first vertices in complete colors extend an ordered pattern. -/
theorem no_pattern_partite (hF : ¬ ContainsFP (q + 1) H) (hAX : Disjoint A X) (hIA : I ⊆ A)
    (hq : h ≤ q) (hJ : q - h ≤ (A \ I).card)
    (he : ∀ v ∈ X, {y ∈ (X : Set V) | ¬ (v ≠ y ∧ A \ I ⊆ tl H v y)}.ncard ≤ e)
    (hcard : (q + 1) * e < X.card) : ¬ HasOrderedPattern h (lk H I X) := by
  classical
  rintro ⟨w, c, hw, hc, hwc⟩
  let w' : Fin (h + 1) → V := fun i => (w i).1
  let S₀ := univ.image w'
  let Γ₀ := univ.image fun i => (c i).1
  have hw' : Function.Injective w' := Subtype.val_injective.comp hw
  have hR0 : Realize (tl H) S₀ Γ₀ :=
    Realize.of_fun h w' (fun i => (c i).1) hw' (Subtype.val_injective.comp hc)
      fun i j hij => mem_tl.2 (hwc i j hij).2
  have hS₀ : S₀ ⊆ X := by
    intro v hv; obtain ⟨i, -, rfl⟩ := mem_image.1 hv; exact (w i).2
  have hΓ₀ : Γ₀ ⊆ I := by
    intro v hv; obtain ⟨i, -, rfl⟩ := mem_image.1 hv; exact (c i).2
  have hS₀c : S₀.card = h + 1 := by rw [card_image_of_injective _ hw']; simp
  let R : V → V → Prop := fun x y => x ≠ y ∧ A \ I ⊆ tl H x y
  have hRs : ∀ x y, R x y → R y x := fun x y h => ⟨h.1.symm, by rw [tl_comm]; exact h.2⟩
  let T : Finset V := X.filter fun z => ∀ v ∈ S₀, R v z
  have : Nonempty V := ⟨(w 0).1⟩
  have hTc : (q - h) * e < T.card := by
    have h1 : X ⊆ T ∪ S₀.biUnion fun v => X.filter fun y => ¬ R v y := by
      intro z hz
      by_cases h2 : ∀ v ∈ S₀, R v z
      · exact mem_union_left _ (mem_filter.2 ⟨hz, h2⟩)
      · push Not at h2
        obtain ⟨v, hv, hvz⟩ := h2
        exact mem_union_right _ (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨hz, hvz⟩⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : (S₀.biUnion fun v => X.filter fun y => ¬ R v y).card ≤ S₀.card * e := by
      refine card_biUnion_le_card_mul _ _ _ fun v hv => ?_
      have h4 := he v (hS₀ hv)
      have h5 : {y ∈ (X : Set V) | ¬ (v ≠ y ∧ A \ I ⊆ tl H v y)} =
          ((X.filter fun y => ¬ R v y : Finset V) : Set V) := by ext y; simp [R]
      rwa [h5, Set.ncard_coe_finset] at h4
    rw [hS₀c] at h3
    have h6 : (q + 1) * e = (q - h) * e + (h + 1) * e := by rw [← add_mul]; congr 1; omega
    omega
  obtain ⟨v, hv, hvR⟩ := exists_pick hRs (X := X) (e := e) (r := q - h) (fun _ : Fin (q - h) => T)
    univ (by simp) (fun _ _ => filter_subset _ _) (fun _ _ v hv => he v (mem_filter.1 hv).1)
    (fun _ _ => hTc)
  have hvinj : Function.Injective v := by
    intro i j hij; by_contra hne
    exact (hvR i (mem_univ _) j (mem_univ _) hne).1 hij
  let Q := univ.image v
  have hQc : Q.card = q - h := by rw [card_image_of_injective _ hvinj]; simp
  have hQT : Q ⊆ T := by
    intro z hz; obtain ⟨i, -, rfl⟩ := mem_image.1 hz; exact hv i (mem_univ _)
  have hQS : Disjoint Q S₀ := by
    rw [disjoint_left]; intro z hz hz'
    exact ((mem_filter.1 (hQT hz)).2 z hz').1 rfl
  obtain ⟨g, hg, hgJ⟩ := exists_injOn Q (A \ I) (by rw [hQc]; exact hJ)
  have hR := hR0.union Q g hg hQS (fun r hr h1 => (mem_sdiff.1 (hgJ r hr)).2 (hΓ₀ h1))
    (fun r hr z hz hzr => by
      have : R r z := by
        rcases mem_union.1 hz with hz | hz
        · obtain ⟨i, -, rfl⟩ := mem_image.1 hr
          obtain ⟨j, -, rfl⟩ := mem_image.1 hz
          exact hvR i (mem_univ _) j (mem_univ _) (fun h => hzr (h ▸ rfl))
        · exact hRs _ _ ((mem_filter.1 (hQT hr)).2 z hz)
      exact this.2 (hgJ r hr))
  refine hF (containsFP_of_realize hR ?_ ?_)
  · refine hAX.symm.mono (union_subset (hQT.trans (filter_subset _ _)) hS₀)
      (union_subset ?_ (hΓ₀.trans hIA))
    exact image_subset_iff.2 fun r hr => (mem_sdiff.1 (hgJ r hr)).1
  · rw [card_union_of_disjoint hQS, hQc, hS₀c]; omega

end

end OrderedStarCliques
