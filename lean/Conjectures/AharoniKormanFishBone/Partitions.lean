import Conjectures.AharoniKormanFishBone.Cutting

/-!
# Spine partitions

A spine partition of a set `T` is represented by the function `f` that sends every element of `T`
to the index of its class. This file contains gluing, unions, the argument with waves from
Proposition 23, and Lemma 16 of the written proof.
-/

set_option linter.unusedSectionVars false

universe u

namespace AharoniKormanFishBone

open Cardinal Set

variable {P : Type u} [PartialOrder P] {κ : Cardinal.{u}}

/-- `f` is a spine partition of `T`: the indices `f x` are elements of `T` that lie in their own
classes, they form a chain, and different elements of one class are incomparable. -/
structure SpinePartition (T : Set P) (f : P → P) : Prop where
  maps : ∀ x ∈ T, f x ∈ T
  idem : ∀ x ∈ T, f (f x) = f x
  chain : ∀ x ∈ T, ∀ y ∈ T, f x ≤ f y ∨ f y ≤ f x
  anti : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x ≠ y → y ∈ I x

/-- `T` has a spine partition. -/
def HasSpine (T : Set P) : Prop := ∃ f, SpinePartition T f

/-- The index set of a spine partition, which is the spine. -/
def Idx (T : Set P) (f : P → P) : Set P := {c ∈ T | f c = c}

/-- The class with index `c`. -/
def cls (T : Set P) (f : P → P) (c : P) : Set P := {x ∈ T | f x = c}

/-- The indices of the classes that are contained in `X`. -/
def Ins (T : Set P) (f : P → P) (X : Set P) : Set P := {c ∈ Idx T f | cls T f c ⊆ X}

lemma Ins_mono {T : Set P} {f : P → P} {X Y : Set P} (h : X ⊆ Y) : Ins T f X ⊆ Ins T f Y :=
  fun _ hc => ⟨hc.1, hc.2.trans h⟩

namespace SpinePartition

variable {T : Set P} {f : P → P}

lemma dual (h : SpinePartition T f) : @SpinePartition Pᵒᵈ _ T f where
  maps := h.maps
  idem := h.idem
  chain := fun x hx y hy => (h.chain x hx y hy).symm
  anti := fun x hx y hy hxy hne => and_comm.1 (h.anti x hx y hy hxy hne)

lemma idx_mem (h : SpinePartition T f) {x : P} (hx : x ∈ T) : f x ∈ Idx T f :=
  ⟨h.maps x hx, h.idem x hx⟩

lemma idx_chain (h : SpinePartition T f) {c d : P} (hc : c ∈ Idx T f) (hd : d ∈ Idx T f) :
    c ≤ d ∨ d ≤ c := by
  have := h.chain c hc.1 d hd.1
  rwa [hc.2, hd.2] at this

/-- An element is its index or incomparable to it. -/
lemma eq_or_mem_I (h : SpinePartition T f) {x : P} (hx : x ∈ T) : f x = x ∨ f x ∈ I x := by
  by_cases h1 : f x = x
  · exact Or.inl h1
  · exact Or.inr (h.anti x hx _ (h.maps x hx) (h.idem x hx).symm (Ne.symm h1))

/-- The classes are finite, uniformly: a set with at least `κ` elements meets at least `κ`
classes. -/
lemma card_image (hκ : ℵ₀ ≤ κ) [hc : ChainCover P] (h : SpinePartition T f) {X : Set P}
    (hX : X ⊆ T) (hX' : κ ≤ #X) : κ ≤ #(f '' X) := by
  obtain ⟨n, c, hc⟩ := hc.cover
  obtain ⟨i, hi⟩ := exists_colour_large hκ c hX'
  have h1 : InjOn f (X ∩ c ⁻¹' {i}) := fun x hx y hy hxy => by
    by_contra hne
    have h2 := h.anti x (hX hx.1) y (hX hy.1) hxy hne
    rcases hc x y (hx.2.trans hy.2.symm) with h3 | h3
    · exact h2.1 h3
    · exact h2.2 h3
  rw [← mk_image_eq_of_injOn _ _ h1] at hi
  exact hi.trans (mono_card (image_mono inter_subset_left))

lemma card_le_of_image (hκ : ℵ₀ ≤ κ) [ChainCover P] (h : SpinePartition T f) {X : Set P}
    (hX : X ⊆ T) (hX' : #(f '' X) ≤ κ) : #X ≤ κ := by
  by_contra hlt
  have h1 := Order.succ_le_of_lt (not_le.1 hlt)
  have h2 := h.card_image (hκ.trans (Order.le_succ κ)) hX h1
  exact absurd (h2.trans hX') (not_le.2 (Order.lt_succ κ))

/-- Two spine partitions of disjoint sets whose index sets together form a chain. -/
lemma glue {D E : Set P} {f g : P → P} (hf : SpinePartition D f) (hg : SpinePartition E g)
    (hDE : Disjoint D E) (hc : ∀ c ∈ Idx D f, ∀ d ∈ Idx E g, c ≤ d ∨ d ≤ c) :
    ∃ h, SpinePartition (D ∪ E) h ∧ EqOn h f D ∧ EqOn h g E := by
  classical
  let h : P → P := fun x => if x ∈ D then f x else g x
  have h1 : EqOn h f D := fun x hx => ite_eq_left hx
  have h2 : EqOn h g E := fun x hx => ite_eq_right fun h => disjoint_left.1 hDE h hx
  refine ⟨h, ⟨?_, ?_, ?_, ?_⟩, h1, h2⟩
  · rintro x (hx | hx)
    · rw [h1 hx]; exact Or.inl (hf.maps x hx)
    · rw [h2 hx]; exact Or.inr (hg.maps x hx)
  · rintro x (hx | hx)
    · rw [h1 hx, h1 (hf.maps x hx)]; exact hf.idem x hx
    · rw [h2 hx, h2 (hg.maps x hx)]; exact hg.idem x hx
  · rintro x (hx | hx) y (hy | hy)
    · rw [h1 hx, h1 hy]; exact hf.chain x hx y hy
    · rw [h1 hx, h2 hy]; exact hc _ (hf.idx_mem hx) _ (hg.idx_mem hy)
    · rw [h2 hx, h1 hy]; exact (hc _ (hf.idx_mem hy) _ (hg.idx_mem hx)).symm
    · rw [h2 hx, h2 hy]; exact hg.chain x hx y hy
  · rintro x (hx | hx) y (hy | hy)
    · rw [h1 hx, h1 hy]; exact hf.anti x hx y hy
    · rw [h1 hx, h2 hy]
      exact fun h => absurd (h ▸ hg.maps y hy) (disjoint_left.1 hDE (hf.maps x hx))
    · rw [h2 hx, h1 hy]
      exact fun h => absurd (h ▸ hg.maps x hx) (disjoint_left.1 hDE (hf.maps y hy))
    · rw [h2 hx, h2 hy]; exact hg.anti x hx y hy

/-- The union of a directed family of spine partitions that extend each other. -/
lemma union {ι : Type*} {D : ι → Set P} {f : ι → P → P} (h : ∀ i, SpinePartition (D i) (f i))
    (hdir : ∀ i j, ∃ k, D i ⊆ D k ∧ D j ⊆ D k ∧ EqOn (f i) (f k) (D i) ∧
      EqOn (f j) (f k) (D j)) :
    ∃ g, SpinePartition (⋃ i, D i) g ∧ ∀ i, EqOn g (f i) (D i) := by
  classical
  let g : P → P := fun x => if hx : ∃ i, x ∈ D i then f hx.choose x else x
  have hg : ∀ i, EqOn g (f i) (D i) := by
    intro i x hx
    have hex : ∃ i, x ∈ D i := ⟨i, hx⟩
    obtain ⟨k, -, -, h1, h2⟩ := hdir hex.choose i
    have h3 : g x = f hex.choose x := dite_eq_left hex
    rw [h3, h1 hex.choose_spec, h2 hx]
  have key : ∀ x ∈ ⋃ i, D i, ∀ y ∈ ⋃ i, D i, ∃ k, x ∈ D k ∧ y ∈ D k := by
    intro x hx y hy
    obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    obtain ⟨j, hy⟩ := mem_iUnion.1 hy
    obtain ⟨k, h1, h2, -⟩ := hdir i j
    exact ⟨k, h1 hx, h2 hy⟩
  refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, hg⟩
  · intro x hx
    obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    rw [hg i hx]; exact mem_iUnion.2 ⟨i, (h i).maps x hx⟩
  · intro x hx
    obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    rw [hg i hx, hg i ((h i).maps x hx)]; exact (h i).idem x hx
  · intro x hx y hy
    obtain ⟨k, hx, hy⟩ := key x hx y hy
    rw [hg k hx, hg k hy]; exact (h k).chain x hx y hy
  · intro x hx y hy
    obtain ⟨k, hx, hy⟩ := key x hx y hy
    rw [hg k hx, hg k hy]; exact (h k).anti x hx y hy

end SpinePartition

lemma hasSpine_dual {T : Set P} : @HasSpine Pᵒᵈ _ T ↔ @HasSpine P _ T :=
  ⟨fun ⟨f, hf⟩ => ⟨f, SpinePartition.dual (P := Pᵒᵈ) hf⟩, fun ⟨f, hf⟩ => ⟨f, hf.dual⟩⟩

/-! ### Waves -/

/-- A wave in `Q`: a nonempty chain of indices with disjoint antichains in `Q` that contain all
elements of `Q` incomparable to some index. -/
def HasWave (Q : Set P) : Prop := ∃ (D : Set P) (f : P → P), D ⊆ Q ∧ D.Nonempty ∧
  SpinePartition D f ∧ ∀ x ∈ Q, (∃ c ∈ Idx D f, x ∈ I c) → x ∈ D

/-- If every nonempty subset of `T` has a wave, then `T` has a spine. -/
theorem hasSpine_of_waves {T : Set P} (h : ∀ Q ⊆ T, Q.Nonempty → HasWave Q) : HasSpine T := by
  let A : Type u := {p : Set P × (P → P) // p.1 ⊆ T ∧ SpinePartition p.1 p.2 ∧
    ∀ x ∈ T, (∃ c ∈ Idx p.1 p.2, x ∈ I c) → x ∈ p.1}
  let r : A → A → Prop := fun p q => p.1.1 ⊆ q.1.1 ∧ EqOn p.1.2 q.1.2 p.1.1
  have hrefl : ∀ p, r p p := fun p => ⟨le_rfl, fun x _ => rfl⟩
  obtain ⟨⟨⟨D, f⟩, hDT, hf, hD⟩, hmax⟩ := exists_maximal_of_chains_bounded (r := r) (by
    intro c hc
    obtain ⟨g, hg, hg'⟩ := SpinePartition.union (ι := c) (D := fun p => p.1.1.1)
      (f := fun p => p.1.1.2) (fun p => p.1.2.2.1) (fun p q => by
        by_cases hpq : p.1 = q.1
        · rw [Subtype.ext hpq]
          exact ⟨q, le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩
        · rcases hc p.2 q.2 hpq with h1 | h1
          · exact ⟨q, h1.1, le_rfl, h1.2, fun _ _ => rfl⟩
          · exact ⟨p, le_rfl, h1.1, fun _ _ => rfl, h1.2⟩)
    refine ⟨⟨⟨_, g⟩, iUnion_subset fun p => p.1.2.1, hg, ?_⟩, fun p hp =>
      ⟨subset_iUnion (fun p : c => p.1.1.1) ⟨p, hp⟩, fun x hx => (hg' ⟨p, hp⟩ hx).symm⟩⟩
    rintro x hx ⟨d, ⟨hd, hd'⟩, hxd⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 hd
    refine mem_iUnion.2 ⟨p, p.1.2.2.2 x hx ⟨d, ⟨hp, ?_⟩, hxd⟩⟩
    rw [← hg' p hp]; exact hd')
    (fun h1 h2 => ⟨h1.1.trans h2.1, fun x hx => (h1.2 hx).trans (h2.2 (h1.1 hx))⟩)
  by_cases hT : (T \ D).Nonempty
  · exfalso
    obtain ⟨E, g, hE, ⟨y, hy⟩, hg, hE'⟩ := h (T \ D) sdiff_subset hT
    have hdisj : Disjoint D E := disjoint_left.2 fun x hx hx' => (hE hx').2 hx
    have hcomp : ∀ c ∈ Idx D f, ∀ x ∈ T, x ∉ D → c ≤ x ∨ x ≤ c := fun c hc x hx hx' => by
      by_contra hcon
      push Not at hcon
      exact hx' (hD x hx ⟨c, hc, hcon⟩)
    obtain ⟨k, hk, hk1, hk2⟩ := hf.glue hg hdisj fun c hc d hd =>
      hcomp c hc d (hE hd.1).1 (hE hd.1).2
    have := hmax ⟨⟨D ∪ E, k⟩, union_subset hDT fun x hx => (hE hx).1, hk, by
      rintro x hx ⟨c, ⟨hc | hc, hc'⟩, hxc⟩
      · exact Or.inl (hD x hx ⟨c, ⟨hc, (hk1 hc).symm.trans hc'⟩, hxc⟩)
      · by_cases hxD : x ∈ D
        · exact Or.inl hxD
        · exact Or.inr (hE' x ⟨hx, hxD⟩ ⟨c, ⟨hc, (hk2 hc).symm.trans hc'⟩, hxc⟩)⟩
      ⟨subset_union_left, fun x hx => (hk1 hx).symm⟩
    exact (hE hy).2 (this.1 (Or.inr hy))
  · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hT
    have : D = T := hDT.antisymm hT
    subst this
    exact ⟨f, hf⟩

/-! ### Choosing different indices -/

/-- Different elements can be chosen from sets `H a`, `a ∈ A i`, if the index set `ι` is finite,
`A i` has at most `ν i` elements, and `H a` has at least `ν i` elements for `a ∈ A i`. -/
lemma exists_injective_choice {ι : Type} [Fintype ι] {A : ι → Type u} {X : Type u}
    (ν : ι → Cardinal.{u}) (hν : ∀ i, ℵ₀ ≤ ν i) (hA : ∀ i, #(A i) ≤ ν i)
    (H : (Σ i, A i) → Set X) (hH : ∀ a, ν a.1 ≤ #(H a)) :
    ∃ g : (Σ i, A i) → X, Function.Injective g ∧ ∀ a, g a ∈ H a := by
  classical
  choose r hr hr' using fun i => Cardinal.exists_ord_eq (A i)
  let o : (Σ i, A i) → Ordinal.{u} := fun a => @Ordinal.typein _ (r a.1) (hr a.1) a.2
  have ho : ∀ a, o a < (ν a.1).ord := fun a =>
    (Ordinal.typein_lt_type (r a.1) a.2).trans_le ((hr' a.1).symm.le.trans
      (ord_le_ord.2 (hA a.1)))
  let ix := Fintype.equivFin ι
  let key : (Σ i, A i) → Ordinal.{u} ×ₗ Fin (Fintype.card ι) := fun a => toLex (o a, ix a.1)
  have hkey : Function.Injective key := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h1 := congrArg (fun p => (ofLex p).2) h
    have h2 := congrArg (fun p => (ofLex p).1) h
    obtain rfl : i = j := ix.injective h1
    exact congrArg _ (Ordinal.typein_injective (r i) h2)
  have hwf : WellFounded fun a b => key a < key b := InvImage.wf key wellFounded_lt
  have hsmall : ∀ a, #{b | key b < key a} < ν a.1 := by
    intro a
    have h1 : {b | key b < key a} ⊆ ⋃ i, (Sigma.mk i) '' {b : A i | o ⟨i, b⟩ ≤ o a} := by
      rintro ⟨i, b⟩ hb
      refine mem_iUnion.2 ⟨i, b, ?_, rfl⟩
      rcases Prod.Lex.lt_iff.1 hb with h | h
      · exact le_of_lt h
      · exact h.1.le
    refine (mk_le_mk_of_subset h1).trans_lt ?_
    have h2 : ∀ i, #((Sigma.mk i) '' {b : A i | o ⟨i, b⟩ ≤ o a} : Set (Σ i, A i)) < ν a.1 := by
      intro i
      refine mk_image_le.trans_lt ?_
      have h3 : lift.{u + 1} #{b : A i | o ⟨i, b⟩ ≤ o a} ≤ #(Iio (Order.succ (o a))) := by
        rw [← lift_id'.{u, u + 1} #(Iio (Order.succ (o a)))]
        refine lift_mk_le_lift_mk_of_injective
          (f := fun b => ⟨o ⟨i, b.1⟩, mem_Iio.2 (Order.lt_succ_of_le b.2)⟩) ?_
        intro b c h
        exact Subtype.ext (Ordinal.typein_injective (r i) (congrArg Subtype.val h))
      rw [mk_Iio_ordinal, lift_le] at h3
      refine h3.trans_lt (lt_ord.1 ?_)
      exact (isSuccLimit_ord (hν a.1)).succ_lt (ho a)
    have h4 : ∀ s : Finset ι, #(⋃ i ∈ s, (Sigma.mk i) '' {b : A i | o ⟨i, b⟩ ≤ o a} :
        Set (Σ i, A i)) < ν a.1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using aleph0_pos.trans_le (hν a.1)
      | insert i s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact (mk_union_le _ _).trans_lt (add_lt_of_lt (hν a.1) (h2 i) ih)
    simpa using h4 Finset.univ
  have hstep : ∀ a, ∀ g : (Σ i, A i) → X, ∃ x ∈ H a, ∀ b, key b < key a → x ≠ g b := by
    intro a g
    by_contra hcon
    push Not at hcon
    have h1 : H a ⊆ g '' {b | key b < key a} := fun x hx => by
      obtain ⟨b, hb, h⟩ := hcon x hx
      exact ⟨b, hb, h.symm⟩
    exact absurd ((hH a).trans ((mk_le_mk_of_subset h1).trans mk_image_le)) (not_le.2 (hsmall a))
  have hne : ∀ a, Nonempty X := fun a => by
    obtain ⟨x, -⟩ : (H a).Nonempty := by
      rw [← nonempty_coe_sort, ← mk_ne_zero_iff]
      exact ((aleph0_pos.trans_le (hν a.1)).trans_le (hH a)).ne'
    exact ⟨x⟩
  let F : ∀ a, (∀ b, key b < key a → X) → X := fun a G =>
    (hstep a fun b => if h : key b < key a then G b h else (hne a).some).choose
  let g : (Σ i, A i) → X := hwf.fix F
  have hg : ∀ a, g a ∈ H a ∧ ∀ b, key b < key a → g a ≠ g b := by
    intro a
    have h1 : g a = F a fun b _ => g b := hwf.fix_eq F a
    have h2 := (hstep a fun b => if h : key b < key a then g b else (hne a).some).choose_spec
    rw [h1]
    refine ⟨h2.1, fun b hb => ?_⟩
    have h3 := h2.2 b hb
    simp only [hb, dite_true] at h3
    exact h3
  refine ⟨g, fun a b hab => ?_, fun a => (hg a).1⟩
  by_contra hne
  rcases lt_or_gt_of_ne (hkey.ne hne) with h | h
  · exact (hg b).2 a h hab.symm
  · exact (hg a).2 b h hab

/-- **Lemma 16.** The elements of the sets `R i` are added one by one to classes of a spine
partition of `T`, so that many classes with an index in `K` are not changed, for all `K` in
given families `𝓗 i`. -/
theorem lemma_16 {ι : Type} [Fintype ι] {T : Set P} {f : P → P} (hf : SpinePartition T f)
    (ν : ι → Cardinal.{u}) (hν : ∀ i, ℵ₀ ≤ ν i) (R : ι → Set P) (hRT : ∀ i, Disjoint (R i) T)
    (hR : ∀ i, #(R i) ≤ ν i) (H : P → Set P)
    (hH : ∀ i, ∀ q ∈ R i, H q ⊆ Ins T f (I q) ∧ ν i ≤ #(H q)) (𝓗 : ι → Set (Set P))
    (h𝓗 : ∀ i, #(𝓗 i) ≤ ν i) (h𝓗' : ∀ i, ∀ K ∈ 𝓗 i, K ⊆ Idx T f ∧ ν i ≤ #K) :
    ∃ f', SpinePartition (T ∪ ⋃ i, R i) f' ∧ EqOn f' f T ∧ (∀ i, ∀ q ∈ R i, f' q ∈ H q) ∧
      ∀ i, ∀ K ∈ 𝓗 i, ν i ≤ #{c ∈ K | cls (T ∪ ⋃ i, R i) f' c = cls T f c} := by
  classical
  let A : ι → Type u := fun i => R i ⊕ (𝓗 i × (ν i).out)
  let G : (Σ i, A i) → Set P := fun a => Sum.elim (fun q => H q.1) (fun p => p.1.1) a.2
  obtain ⟨g, hg, hgG⟩ := exists_injective_choice (A := A) ν hν (fun i => by
    simp only [A, mk_sum, lift_id, mk_prod, mk_out]
    exact add_le_of_le (hν i) (hR i) (mul_le_of_le (hν i) (h𝓗 i) le_rfl)) G (by
    rintro ⟨i, q | p⟩
    · exact (hH i q.1 q.2).2
    · exact (h𝓗' i p.1.1 p.1.2).2)
  -- the new indices
  let f' : P → P := fun x => if x ∈ T then f x else
    if hx : ∃ i, x ∈ R i then g ⟨hx.choose, Sum.inl ⟨x, hx.choose_spec⟩⟩ else x
  have h1 : EqOn f' f T := fun x hx => ite_eq_left hx
  have hdisj : ∀ {x}, x ∈ ⋃ i, R i → x ∉ T := fun hx hxT => by
    obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 (hRT i) hx hxT
  have h2 : ∀ x ∈ ⋃ i, R i, ∃ (i : ι) (hx : x ∈ R i), f' x = g ⟨i, Sum.inl ⟨x, hx⟩⟩ := by
    intro x hx
    have hex := mem_iUnion.1 hx
    exact ⟨hex.choose, hex.choose_spec, (ite_eq_right (hdisj hx)).trans (dite_eq_left hex)⟩
  have h3 : ∀ x ∈ ⋃ i, R i, f' x ∈ H x := fun x hx => by
    obtain ⟨i, hi, h⟩ := h2 x hx
    rw [h]; exact hgG ⟨i, Sum.inl ⟨x, hi⟩⟩
  have h4 : ∀ x ∈ ⋃ i, R i, f' x ∈ Ins T f (I x) := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (hH i x hi).1 (h3 x hx)
  have h5 : ∀ x ∈ T ∪ ⋃ i, R i, f' x ∈ Idx T f := by
    rintro x (hx | hx)
    · rw [h1 hx]; exact hf.idx_mem hx
    · exact (h4 x hx).1
  refine ⟨f', ⟨fun x hx => Or.inl (h5 x hx).1, fun x hx => ?_, fun x hx y hy =>
    hf.idx_chain (h5 x hx) (h5 y hy), ?_⟩, h1, fun i q hq => h3 q (mem_iUnion.2 ⟨i, hq⟩), ?_⟩
  · rw [h1 (h5 x hx).1]; exact (h5 x hx).2
  · rintro x (hx | hx) y (hy | hy) hxy hne
    · rw [h1 hx, h1 hy] at hxy
      exact hf.anti x hx y hy hxy hne
    · rw [h1 hx] at hxy
      exact I_symm ((h4 y hy).2 ⟨hx, hxy⟩)
    · rw [h1 hy] at hxy
      exact (h4 x hx).2 ⟨hy, hxy.symm⟩
    · obtain ⟨i, hi, h6⟩ := h2 x hx
      obtain ⟨j, hj, h7⟩ := h2 y hy
      rw [h6, h7] at hxy
      have h8 := hg hxy
      obtain ⟨rfl, h9⟩ := Sigma.mk.inj_iff.1 h8
      exact absurd (congrArg Subtype.val (Sum.inl.inj (eq_of_heq h9))) hne
  · intro i K hK
    have h6 : range (fun p : (ν i).out => g ⟨i, Sum.inr (⟨K, hK⟩, p)⟩) ⊆
        {c ∈ K | cls (T ∪ ⋃ i, R i) f' c = cls T f c} := by
      rintro _ ⟨p, rfl⟩
      refine ⟨hgG ⟨i, Sum.inr (⟨K, hK⟩, p)⟩, ?_⟩
      ext x
      refine ⟨fun ⟨hx, hx'⟩ => ?_, fun ⟨hx, hx'⟩ => ⟨Or.inl hx, (h1 hx).trans hx'⟩⟩
      rcases hx with hx | hx
      · exact ⟨hx, (h1 hx).symm.trans hx'⟩
      · obtain ⟨j, hj, h7⟩ := h2 x hx
        rw [h7] at hx'
        obtain ⟨rfl, h9⟩ := Sigma.mk.inj_iff.1 (hg hx')
        exact absurd (eq_of_heq h9) (by simp)
    refine le_trans ?_ (mk_le_mk_of_subset h6)
    rw [mk_range_eq _ (fun p q hpq => by
      have h9 := (Sigma.mk.inj_iff.1 (hg hpq)).2
      exact congrArg Prod.snd (Sum.inr.inj (eq_of_heq h9))), mk_out]

end AharoniKormanFishBone
