import Conjectures.AharoniKormanFishBone.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Nat.Nth

/-!
# Admissible sets and cutting at ends

Lemmas 3 to 6 of the written proof.
-/

set_option linter.unusedSectionVars false

universe u

namespace AharoniKormanFishBone

open Cardinal Set

variable {P : Type u} [PartialOrder P] {κ : Cardinal.{u}}

lemma phi_anti {Q S T : Set P} (h : S ⊆ T) : phi κ Q T ⊆ phi κ Q S :=
  fun _ hx => ⟨hx.1, (mono_card (inter_subset_inter_right _ h)).trans_lt hx.2⟩

/-- **Lemma 3.** If every nonempty subset `U` of `Q` has a nonempty subset that is admissible in
`U`, then `Q` has a `κ`-stable set. -/
theorem lemma_3 (hκ : ℵ₀ ≤ κ) {Q : Set P}
    (h : ∀ U ⊆ Q, U.Nonempty → ∃ K, K.Nonempty ∧ Admissible κ U K) : HasStable κ Q := by
  obtain ⟨L, hL⟩ := zorn_subset {K | Admissible κ Q K} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    have h1 : ∀ La ∈ c, ⋃₀ c ⊆ phi κ Q La := by
      rintro La ha x ⟨Lb, hb, hx⟩
      rcases hchain.total ha hb with h2 | h2
      · exact phi_anti h2 ((hc hb).1 hx)
      · exact (hc ha).1 (h2 hx)
    have h2 : ∀ La ∈ c, phi κ Q (⋃₀ c) ⊆ phi κ Q La := fun La ha =>
      phi_anti (subset_sUnion_of_mem ha)
    constructor
    · rintro l ⟨La, ha, hl⟩
      have h3 := (hc ha).2 hl
      exact ⟨h3.1, (mono_card (inter_subset_inter_right _ (h1 La ha))).trans_lt h3.2⟩
    · rintro l ⟨La, ha, hl⟩
      have h3 := (hc ha).2 hl
      exact ⟨h3.1, (mono_card (inter_subset_inter_right _ (h2 La ha))).trans_lt h3.2⟩)
  have hLa : Admissible κ Q L := hL.prop
  have hL1 : phi κ Q (phi κ Q L) = L := by
    refine (hL.le_of_ge ?_ hLa.2).antisymm hLa.2
    exact ⟨phi_anti (phi_anti hLa.1), phi_anti (phi_anti hLa.2)⟩
  by_cases hG : phi κ Q L = L
  · exact ⟨L, hG⟩
  exfalso
  set G := phi κ Q L with hGdef
  have hne : (G \ L).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty]
    exact fun h1 => hG (h1.antisymm hLa.1)
  obtain ⟨K, ⟨k, hk⟩, hK⟩ := h (G \ L) (fun x hx => hx.1.1) hne
  have hKU : K ⊆ G \ L := fun x hx => (hK.1 hx).1
  have hLG : ∀ m ∈ L, #(I m ∩ G : Set P) < κ := fun m hm => (hLa.2 hm).2
  have hM : Admissible κ Q (L ∪ K) := by
    constructor
    · rintro m (hm | hm)
      · refine ⟨(hLa.1 hm).1, (mono_card ?_).trans_lt (hLG m hm)⟩
        rintro x ⟨hx, hx' | hx'⟩
        · exact ⟨hx, hLa.1 hx'⟩
        · exact ⟨hx, (hKU hx').1⟩
      · refine ⟨(hKU hm).1.1, ?_⟩
        rw [inter_union_distrib_left]
        exact union_lt hκ (hKU hm).1.2 (hK.1 hm).2
    · have h3 : phi κ Q (L ∪ K) ⊆ L ∪ phi κ (G \ L) K := by
        intro x hx
        by_cases hxL : x ∈ L
        · exact Or.inl hxL
        · exact Or.inr ⟨⟨phi_anti subset_union_left hx, hxL⟩, (phi_anti subset_union_right hx).2⟩
      rintro m (hm | hm)
      · refine ⟨(hLa.1 hm).1, (mono_card ?_).trans_lt (hLG m hm)⟩
        exact inter_subset_inter_right _ (phi_anti subset_union_left)
      · refine ⟨(hKU hm).1.1, (mono_card (inter_subset_inter_right _ h3)).trans_lt ?_⟩
        rw [inter_union_distrib_left]
        exact union_lt hκ (hKU hm).1.2 (hK.2 hm).2
  exact (hKU hk).2 (hL.le_of_ge hM subset_union_left (Or.inr hk))

/-- One half of Lemma 4: attacking elements that are not in the up-closed set. -/
lemma attack_of_notMem_up (hκ : ℵ₀ ≤ κ) {B K : Set P} (hK : Stable κ B K)
    (hB : ∀ k ∈ B, κ ≤ #(B ∩ Iio k : Set P)) {k u : P} (hk : k ∈ K) (hu : u ∈ I k)
    (huB : ∀ x ∈ B, ¬ x ≤ u) : κ ≤ #(I u ∩ K : Set P) := by
  have h1 : (K ∩ Iio k : Set P) ⊆ I u ∩ K := fun x hx =>
    ⟨⟨fun h => hu.2 (h.trans (le_of_lt hx.2)), huB x (hK.subset hx.1)⟩, hx.1⟩
  refine le_trans ?_ (mono_card h1)
  by_contra hlt
  obtain ⟨v, hv, hvK⟩ : ∃ v ∈ B ∩ Iio k, v ∉ K := by
    by_contra hcon
    push Not at hcon
    exact hlt ((hB k (hK.subset hk)).trans (mono_card fun x hx => ⟨hcon x hx, hx.2⟩))
  have h2 := hK.le hv.1 hvK
  have h3 : (I v ∩ K : Set P) ⊆ (I k ∩ K) ∪ (K ∩ Iio k) := by
    rintro x ⟨hx, hxK⟩
    by_cases h4 : x ∈ I k
    · exact Or.inl ⟨h4, hxK⟩
    · refine Or.inr ⟨hxK, ?_⟩
      have h5 : ¬ k ≤ x := fun h => hx.1 ((le_of_lt hv.2).trans h)
      refine lt_of_le_not_ge ?_ h5
      by_contra h6
      exact h4 ⟨h5, h6⟩
  exact absurd (h2.trans (mono_card h3)) (not_le.2 (union_lt hκ (hK.lt hk) (not_le.1 hlt)))

/-- **Lemma 4.** `B` is the intersection of an up-closed set `B₁` and a down-closed set `B₂` of
`U`. -/
theorem lemma_4 (hκ : ℵ₀ ≤ κ) {U B₁ B₂ K : Set P} (h₁ : B₁ ⊆ U)
    (hup : ∀ x ∈ B₁, ∀ y ∈ U, x ≤ y → y ∈ B₁) (hdn : ∀ x ∈ B₂, ∀ y ∈ U, y ≤ x → y ∈ B₂)
    (hlow : B₁ ≠ U → ∀ k ∈ B₁ ∩ B₂, κ ≤ #(B₁ ∩ B₂ ∩ Iio k : Set P))
    (hhigh : B₂ ≠ U → ∀ k ∈ B₁ ∩ B₂, κ ≤ #(B₁ ∩ B₂ ∩ Ioi k : Set P))
    (hK : Stable κ (B₁ ∩ B₂) K) :
    (∀ u ∈ U \ (B₁ ∩ B₂), (∃ k ∈ K, u ∈ I k) → κ ≤ #(I u ∩ K : Set P)) ∧
      ((B₁ ∩ B₂).Nonempty → K.Nonempty ∧ Admissible κ U K) := by
  have h3 : ∀ u ∈ U \ (B₁ ∩ B₂), (∃ k ∈ K, u ∈ I k) → κ ≤ #(I u ∩ K : Set P) := by
    rintro u ⟨huU, huB⟩ ⟨k, hk, hu⟩
    by_cases h4 : u ∈ B₁
    · have h5 : u ∉ B₂ := fun h => huB ⟨h4, h⟩
      have h6 : B₂ ≠ U := fun h => h5 (h ▸ huU)
      have h7 := attack_of_notMem_up (P := Pᵒᵈ) hκ (stable_dual.2 hK) (hhigh h6) hk
        (u := u) (by rw [I_dual]; exact hu) (fun x hx h => h5 (hdn x hx.2 u huU h))
      rwa [I_dual] at h7
    · have h6 : B₁ ≠ U := fun h => h4 (h ▸ huU)
      exact attack_of_notMem_up hκ hK (hlow h6) hk hu (fun x hx h => h4 (hup x hx.1 u huU h))
  refine ⟨h3, fun ⟨b, hb⟩ => ⟨?_, ?_, ?_⟩⟩
  · by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have := hK.le hb (by simp [hne])
    rw [hne, inter_empty, mk_eq_zero] at this
    exact absurd (aleph0_pos.trans_le (hκ.trans this)) (lt_irrefl _)
  · exact fun k hk => ⟨h₁ (hK.subset hk).1, hK.lt hk⟩
  · refine fun k hk => ⟨h₁ (hK.subset hk).1, (mono_card ?_).trans_lt (hK.lt hk)⟩
    rintro x ⟨hx, hxU, hx'⟩
    refine ⟨hx, ?_⟩
    by_contra hxK
    refine absurd hx' (not_lt.2 ?_)
    by_cases hxB : x ∈ B₁ ∩ B₂
    · exact hK.le hxB hxK
    · exact h3 x ⟨hxU, hxB⟩ ⟨k, hk, hx⟩

/-- A subsequence on which a finite colouring is constant. -/
lemma exists_subseq_colour {n : ℕ} (f : ℕ → Fin n) :
    ∃ (g : ℕ → ℕ) (i : Fin n), StrictMono g ∧ ∀ k, f (g k) = i := by
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber f
  have h2 : (f ⁻¹' {i}).Infinite := infinite_coe_iff.1 hi
  refine ⟨Nat.nth (· ∈ f ⁻¹' {i}), i, Nat.nth_strictMono h2, fun k => ?_⟩
  exact Nat.nth_mem_of_infinite h2 k

/-- The construction in Lemma 5(1): a sequence of `κ`-down-ends with strictly decreasing
up-closures produces a `κ`-up-end that runs through infinitely many of them. -/
theorem exists_uEnd_of_descending [hc : ChainCover P] (hκ : ℵ₀ ≤ κ) {e : ℕ → Set P}
    (he : ∀ n, DEnd κ (e n)) (hU : ∀ n, Up (e (n + 1)) ⊂ Up (e n)) :
    ∃ G, UEnd κ G ∧ (∀ t ∈ G, ∃ n, t ∈ e n ∧ t ∉ Up (e (n + 1))) ∧
      ∀ n, ∃ m ≥ n, (G ∩ e m).Nonempty := by
  obtain ⟨N, c, hc⟩ := hc.cover
  have hanti : ∀ {n m}, n ≤ m → Up (e m) ⊆ Up (e n) := fun {n m} h =>
    antitone_nat_of_succ_le (f := fun n => Up (e n)) (fun n => (hU n).subset) h
  have h1 : ∀ n, ∃ (e' : Set P) (i : Fin N), DEnd κ e' ∧ e' ⊆ e n ∧ (∀ x ∈ e', c x = i) ∧
      ∀ x ∈ e', x ∉ Up (e (n + 1)) := by
    intro n
    obtain ⟨t, ht, ht'⟩ : ∃ t ∈ e n, t ∉ Up (e (n + 1)) := by
      by_contra hcon
      push Not at hcon
      exact (hU n).2 (Up_subset hcon)
    obtain ⟨i, hi, -⟩ := ((he n).tail hκ ht).1.colour hκ c
    exact ⟨_, i, hi, fun x hx => hx.1.1, fun x hx => hx.2, fun x hx h =>
      ht' (Up_closed h hx.1.2)⟩
  choose e' i h2 h3 h4 h5 using h1
  obtain ⟨g, j, hg, hgj⟩ := exists_subseq_colour i
  have hlt : ∀ {k l}, k < l → ∀ x ∈ e' (g k), ∀ y ∈ e' (g l), x < y := by
    intro k l hkl x hx y hy
    refine lt_of_not_le (hc x y ?_) fun h => ?_
    · rw [h4 _ x hx, h4 _ y hy, hgj, hgj]
    · exact h5 _ x hx (hanti (Nat.succ_le_of_lt (hg hkl)) ⟨y, h3 _ hy, h⟩)
  refine ⟨⋃ k, e' (g k), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (h2 (g 0)).1
    exact ⟨x, mem_iUnion.2 ⟨0, hx⟩⟩
  · intro x hx y hy
    obtain ⟨k, hx⟩ := mem_iUnion.1 hx
    obtain ⟨l, hy⟩ := mem_iUnion.1 hy
    exact hc x y (by rw [h4 _ x hx, h4 _ y hy, hgj, hgj])
  · intro x hx
    obtain ⟨k, hx⟩ := mem_iUnion.1 hx
    refine (h2 (g (k + 1))).card_le.trans (mono_card fun y hy => ⟨mem_iUnion.2 ⟨_, hy⟩, ?_⟩)
    exact (hlt k.lt_succ_self x hx y hy).le
  · intro x hx
    obtain ⟨k, hx⟩ := mem_iUnion.1 hx
    exact ⟨_, h3 _ hx, h5 _ x hx⟩
  · intro n
    obtain ⟨x, hx⟩ := (h2 (g n)).1
    exact ⟨g n, hg.id_le n, x, mem_iUnion.2 ⟨n, hx⟩, h3 _ hx⟩

/-- **Lemma 5(1).** In a set without `κ`-up-ends there is no infinite sequence of `κ`-down-ends
with strictly decreasing up-closures. -/
theorem lemma_5_1 [ChainCover P] (hκ : ℵ₀ ≤ κ) {Q : Set P} (hQ : ∀ y ⊆ Q, ¬ UEnd κ y) :
    ¬ ∃ e : ℕ → Set P, (∀ n, e n ⊆ Q ∧ DEnd κ (e n)) ∧ ∀ n, Up (e (n + 1)) ⊂ Up (e n) := by
  rintro ⟨e, he, hU⟩
  obtain ⟨G, hG, hG', -⟩ := exists_uEnd_of_descending hκ (fun n => (he n).2) hU
  exact hQ G (fun t ht => by obtain ⟨n, hn, -⟩ := hG' t ht; exact (he n).1 hn) hG

/-- The well-founded relation behind Lemma 5(1). -/
lemma wellFounded_Up [ChainCover P] (hκ : ℵ₀ ≤ κ) {Q : Set P} (hQ : ∀ y ⊆ Q, ¬ UEnd κ y) :
    WellFounded fun e f : {e : Set P // e ⊆ Q ∧ DEnd κ e} => Up e.1 ⊂ Up f.1 := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  exact ⟨fun ⟨e, he⟩ => lemma_5_1 hκ hQ ⟨fun n => (e n).1, fun n => (e n).2, he⟩⟩

lemma exists_min_Up [ChainCover P] (hκ : ℵ₀ ≤ κ) {Q : Set P} (hQ : ∀ y ⊆ Q, ¬ UEnd κ y)
    {F : Set (Set P)} (hF : ∀ e ∈ F, e ⊆ Q ∧ DEnd κ e) (hne : F.Nonempty) :
    ∃ e ∈ F, ∀ f ∈ F, Up f ⊆ Up e → Up f = Up e := by
  obtain ⟨e0, he0⟩ := hne
  obtain ⟨e, he, hmin⟩ := (wellFounded_Up hκ hQ).has_min {e | e.1 ∈ F}
    ⟨⟨e0, hF e0 he0⟩, he0⟩
  refine ⟨e.1, he, fun f hf hfe => ?_⟩
  by_contra hne
  exact hmin ⟨f, hF f hf⟩ hf (ssubset_of_subset_of_ne hfe hne)

/-- A stable set of the part of `U` above a down-end is admissible in `U`. -/
lemma admissible_of_Up (hκ : ℵ₀ ≤ κ) {U e K : Set P} (he : DEnd κ e) (heU : e ⊆ U)
    (hK : Stable κ (U ∩ Up e) K) : K.Nonempty ∧ Admissible κ U K := by
  have h := lemma_4 hκ (U := U) (B₁ := U ∩ Up e) (B₂ := U) inter_subset_left
    (fun x hx y hy hxy => ⟨hy, Up_closed hx.2 hxy⟩) (fun x hx y hy hxy => hy)
    (fun _ k hk => by
      obtain ⟨t, ht, htk⟩ := hk.1.2
      exact (he.card_Iio hκ ht).trans (mono_card fun x hx =>
        ⟨⟨⟨heU hx.1, subset_Up e hx.1⟩, heU hx.1⟩, lt_of_lt_of_le hx.2 htk⟩))
    (fun h => absurd rfl h) (K := K)
  have h1 : U ∩ Up e ∩ U = U ∩ Up e := inter_eq_left.2 inter_subset_left
  rw [h1] at h
  obtain ⟨t, ht⟩ := he.1
  exact (h hK).2 ⟨t, heU ht, subset_Up e ht⟩

/-- `{x}` is admissible if `x` is incomparable to fewer than `κ` elements. -/
lemma admissible_singleton (hκ : ℵ₀ ≤ κ) {U : Set P} {x : P} (hx : x ∈ U)
    (h : #(I x ∩ U : Set P) < κ) : Admissible κ U {x} := by
  constructor <;> rintro y rfl
  · refine ⟨hx, (mono_card (inter_subset_right)).trans_lt ?_⟩
    rw [mk_singleton]; exact one_lt_aleph0.trans_le hκ
  · exact ⟨hx, (mono_card (inter_subset_inter_right _ fun _ hy => hy.1)).trans_lt h⟩

/-- **Lemma 5(2).** A set without `κ`-up-ends has a `κ`-stable set. -/
theorem lemma_5_2 [ChainCover P] (hκ : ℵ₀ ≤ κ) {Q : Set P} (hQ : ∀ y ⊆ Q, ¬ UEnd κ y) :
    HasStable κ Q := by
  refine lemma_3 hκ fun U hU hne => ?_
  by_cases h1 : ∃ x ∈ U, #(I x ∩ U : Set P) < κ
  · obtain ⟨x, hx, h1⟩ := h1
    exact ⟨{x}, singleton_nonempty x, admissible_singleton hκ hx h1⟩
  push Not at h1
  have hend : ∀ X ⊆ U, κ ≤ #X → ∃ e ⊆ X, DEnd κ e := fun X hX hc => by
    obtain ⟨e, he, h | h⟩ := exists_end hκ hc
    · exact ⟨e, he, h⟩
    · exact absurd h (hQ e ((he.trans hX).trans hU))
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e0, he0, h0⟩ := hend _ inter_subset_right (h1 x hx)
  obtain ⟨e, ⟨heU, he⟩, hmin⟩ := exists_min_Up hκ (Q := U) (fun y hy => hQ y (hy.trans hU))
    (F := {e | e ⊆ U ∧ DEnd κ e}) (fun _ h => h) ⟨e0, he0.trans inter_subset_right, h0⟩
  refine ⟨U ∩ Up e, admissible_of_Up hκ he heU (stable_of le_rfl (fun u hu => ?_) (fun u hu h =>
    absurd hu h))⟩
  by_contra hlt
  obtain ⟨f, hf, hf'⟩ := hend _ (inter_subset_right.trans inter_subset_left) (not_lt.1 hlt)
  have h2 := hmin f ⟨fun x hx => (hf hx).2.1, hf'⟩ (Up_subset fun x hx => (hf hx).2.2)
  obtain ⟨t, ht, htu⟩ := h2 ▸ hu.2
  exact (hf ht).1.2 htu

/-- An element incomparable to a `κ`-end in `T` is attacked by `T`. -/
lemma ParD.attack {f T : Set P} (hf : DEnd κ f) (hfT : f ⊆ T) {x : P}
    (hx : ParD x f) : κ ≤ #(I x ∩ T : Set P) := by
  obtain ⟨t, ht, h⟩ := hx.tail
  exact (hf.2.2 t ht).trans (mono_card fun s hs => ⟨h s hs.1 hs.2, hfT hs.1⟩)

lemma ParU.attack {f T : Set P} (hf : UEnd κ f) (hfT : f ⊆ T) {x : P}
    (hx : ParU x f) : κ ≤ #(I x ∩ T : Set P) := by
  have := ParD.attack (P := Pᵒᵈ) (dEnd_dual.2 hf) hfT (x := x) hx
  rwa [I_dual] at this

/-- **Lemma 6(1)** for down-ends. -/
theorem lemma_6_1_down {Q T f : Set P} (hT : Stable κ Q T) (hf : DEnd κ f)
    (hfT : f ⊆ T) {t : P} (ht : t ∈ T) : ¬ ParD t f := fun h =>
  absurd (hT.lt ht) (not_lt.2 (h.attack hf hfT))

/-- **Lemma 6(1)** for up-ends. -/
theorem lemma_6_1_up {Q T f : Set P} (hT : Stable κ Q T) (hf : UEnd κ f)
    (hfT : f ⊆ T) {t : P} (ht : t ∈ T) : ¬ ParU t f := fun h =>
  absurd (hT.lt ht) (not_lt.2 (h.attack hf hfT))

/-- Restricting a stable set to a part `R` of `Q` that contains all elements of `T` incomparable
to elements of `R`. -/
lemma Stable.restrict {Q T R : Set P} (hT : Stable κ Q T) (hR : R ⊆ Q)
    (h : ∀ v ∈ R, ∀ t ∈ T, t ∈ I v → t ∈ R) : Stable κ R (T ∩ R) := by
  have h1 : ∀ v ∈ R, (I v ∩ (T ∩ R) : Set P) = I v ∩ T := fun v hv => by
    ext t; exact ⟨fun ht => ⟨ht.1, ht.2.1⟩, fun ht => ⟨ht.1, ht.2, h v hv t ht.2 ht.1⟩⟩
  refine stable_of inter_subset_right (fun x hx => ?_) fun x hx hx' => ?_
  · rw [h1 x hx.2]; exact hT.lt hx.1
  · rw [h1 x hx]; exact hT.le (hR hx) fun h2 => hx' ⟨h2, hx⟩

/-- **Lemma 6(2)** for down-ends. -/
theorem lemma_6_2_down {Q T f : Set P} (hT : Stable κ Q T) (hf : DEnd κ f)
    (hfT : f ⊆ T) : Stable κ (Q ∩ Lo f) (T ∩ (Q ∩ Lo f)) := by
  refine hT.restrict inter_subset_left fun v hv t ht htv => ⟨hT.subset ht, ?_⟩
  by_contra h
  have h1 : t ∈ Up f := by
    by_contra h2
    exact lemma_6_1_down hT hf hfT ht ⟨h2, h⟩
  exact htv.1 (Lo_lt_Up hv.2 h1).le

/-- **Lemma 6(2)** for up-ends. -/
theorem lemma_6_2_up {Q T f : Set P} (hT : Stable κ Q T) (hf : UEnd κ f)
    (hfT : f ⊆ T) : Stable κ (Q ∩ Dn f) (T ∩ (Q ∩ Dn f)) := by
  refine hT.restrict inter_subset_left fun v hv t ht htv => ⟨hT.subset ht, ?_⟩
  by_contra h
  have h1 : t ∈ Hi f := by
    by_contra h2
    exact lemma_6_1_up hT hf hfT ht ⟨h, h2⟩
  obtain ⟨s, hs, hvs⟩ := hv.2
  exact htv.1 (hvs.trans (h1 s hs).le)

/-- **Lemma 6(3)**, first claim. -/
theorem lemma_6_3 {Q T f : Set P} (hT : Stable κ Q T) (hf : DEnd κ f)
    (hfT : f ⊆ T) : Stable κ (Q ∩ Up f) (T ∩ (Q ∩ Up f)) := by
  refine hT.restrict inter_subset_left fun v hv t ht htv => ⟨hT.subset ht, ?_⟩
  by_contra h
  have h1 : t ∈ Lo f := by
    by_contra h2
    exact lemma_6_1_down hT hf hfT ht ⟨h, h2⟩
  exact htv.2 (Lo_lt_Up h1 hv.2).le

/-- Gluing a stable set above a down-end that it reaches and a stable set below this end. -/
lemma glue_stable {Q S S₀ f lam : Set P} (hS : Stable κ (Q ∩ Up lam) S)
    (hS₀ : Stable κ (Q ∩ Lo lam) S₀) (hf : DEnd κ f) (hfS : f ⊆ S) (hfl : Up f = Up lam) :
    Stable κ Q (S ∪ S₀) := by
  have h1 : ∀ v ∈ Up lam, (I v ∩ (S ∪ S₀) : Set P) = I v ∩ S := fun v hv => by
    ext t
    refine ⟨fun ht => ⟨ht.1, ht.2.resolve_right fun h => ?_⟩, fun ht => ⟨ht.1, Or.inl ht.2⟩⟩
    exact ht.1.2 (Lo_lt_Up (hS₀.subset h).2 hv).le
  have h2 : ∀ v ∈ Lo lam, (I v ∩ (S ∪ S₀) : Set P) = I v ∩ S₀ := fun v hv => by
    ext t
    refine ⟨fun ht => ⟨ht.1, ht.2.resolve_left fun h => ?_⟩, fun ht => ⟨ht.1, Or.inr ht.2⟩⟩
    exact ht.1.1 (Lo_lt_Up hv (hS.subset h).2).le
  refine stable_of (fun x hx => hx.elim (fun h => (hS.subset h).1) fun h => (hS₀.subset h).1)
    (fun v hv => ?_) (fun v hv hv' => ?_)
  · rcases hv with hv | hv
    · rw [h1 v (hS.subset hv).2]; exact hS.lt hv
    · rw [h2 v (hS₀.subset hv).2]; exact hS₀.lt hv
  · by_cases h3 : v ∈ Up lam
    · rw [h1 v h3]; exact hS.le ⟨hv, h3⟩ fun h => hv' (Or.inl h)
    by_cases h4 : v ∈ Lo lam
    · rw [h2 v h4]; exact hS₀.le ⟨hv, h4⟩ fun h => hv' (Or.inr h)
    · exact ParD.attack hf (hfS.trans subset_union_left)
        (ParD.congr hfl.symm ⟨h3, h4⟩)

/-- **Lemma 6(3)**, second claim. -/
theorem lemma_6_3_glue {Q T S f : Set P} (hT : Stable κ Q T) (hf : DEnd κ f)
    (hfT : f ⊆ T) (hS : Stable κ (Q ∩ Lo f) S) : Stable κ Q (T ∩ (Q ∩ Up f) ∪ S) :=
  glue_stable (lemma_6_3 hT hf hfT) hS hf
    (fun _ hx => ⟨hfT hx, hT.subset (hfT hx), subset_Up f hx⟩) rfl

end AharoniKormanFishBone
