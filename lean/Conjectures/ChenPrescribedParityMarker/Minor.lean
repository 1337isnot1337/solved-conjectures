/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see ChenPrescribedParityMarker/LICENSE.

Ported from integrations/mission-proofs/live/chen-parity-free-exact-one-marker.lean in this
repository (proof by Jaaaayden, written in an automated proving harness).  Changes: split into modules, narrow
imports and a new namespace.
-/
import Conjectures.ChenPrescribedParityMarker.Haven
import Mathlib.Combinatorics.Pigeonhole

/-!
# Rooted clique models in the doubled graph
-/

namespace ChenPrescribedParityMarker

open Classical in
noncomputable def rho {W : Type*} (D : ℕ → Set W) (r : ℕ → W) (J : Finset ℕ) (w : W) : W :=
  if h : ∃ j ∈ J, w ∈ D j then r h.choose else w

lemma rho_mem {W : Type*} {D : ℕ → Set W} {r : ℕ → W} {J : Finset ℕ}
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (D i) (D j)) {w : W} {j : ℕ} (hj : j ∈ J)
    (hw : w ∈ D j) : rho D r J w = r j := by
  have h : ∃ j ∈ J, w ∈ D j := ⟨j, hj, hw⟩
  unfold rho
  rw [dite_eq_left h]
  have := h.choose_spec
  by_contra hne
  have hne' : h.choose ≠ j := fun e => hne (by rw [e])
  exact Set.disjoint_left.mp (hd _ this.1 _ hj hne') this.2 hw

lemma rho_not {W : Type*} {D : ℕ → Set W} {r : ℕ → W} {J : Finset ℕ}
    {w : W} (hw : ∀ j ∈ J, w ∉ D j) : rho D r J w = w := by
  unfold rho
  rw [dite_eq_right]
  rintro ⟨j, hj, h⟩; exact hw j hj h

def Quo {W : Type*} (H : SimpleGraph W) (ρ : W → W) : SimpleGraph W where
  Adj u v := u ≠ v ∧ ∃ a b, ρ a = u ∧ ρ b = v ∧ H.Adj a b
  symm := ⟨by
    rintro u v ⟨h, a, b, h1, h2, h3⟩
    exact ⟨h.symm, b, a, h2, h1, h3.symm⟩⟩
  loopless := ⟨by rintro u ⟨h, _⟩; exact h rfl⟩

lemma quo_conn {W : Type*} {H : SimpleGraph W} {ρ : W → W}
    (hf : ∀ u v, ρ u = ρ v → Relation.ReflTransGen
      (fun a b => H.Adj a b ∧ ρ a = ρ u ∧ ρ b = ρ u) u v)
    {C : Set W} (hC : Conn (Quo H ρ) C) : Conn H (ρ ⁻¹' C) := by
  have hf' : ∀ u v, ρ u ∈ C → ρ u = ρ v → Relation.ReflTransGen
      (fun a b => H.Adj a b ∧ a ∈ ρ ⁻¹' C ∧ b ∈ ρ ⁻¹' C) u v := by
    intro u v hu huv
    have := hf u v huv
    clear huv
    induction this with
    | refl => exact .refl
    | tail _ h ih =>
      exact ih.tail ⟨h.1, by simpa [h.2.1] using hu, by simpa [h.2.2] using hu⟩
  intro u hu v hv
  have p := hC (ρ u) hu (ρ v) hv
  have key : ∀ y, Relation.ReflTransGen (fun a b => (Quo H ρ).Adj a b ∧ a ∈ C ∧ b ∈ C) (ρ u) y →
      ∀ w, ρ w = y → Relation.ReflTransGen
        (fun a b => H.Adj a b ∧ a ∈ ρ ⁻¹' C ∧ b ∈ ρ ⁻¹' C) u w := by
    intro y hy
    induction hy with
    | refl => intro w hw; exact hf' u w hu hw.symm
    | tail _ h ih =>
      intro w hw
      obtain ⟨⟨_, a, b, ha, hb, hab⟩, h1, h2⟩ := h
      have hbC : ρ b ∈ C := by rw [hb]; exact h2
      have haC : ρ a ∈ C := by rw [ha]; exact h1
      exact ((ih a ha).tail ⟨hab, haC, hbC⟩).trans (hf' b w hbC (hb.trans hw.symm))
  exact key _ p v rfl

lemma rooted_step {W : Type*} [Fintype W] (H : SimpleGraph W) (X : Finset W) (D : ℕ → Set W)
    (r : ℕ → W) (J0 : Finset ℕ) (hr : ∀ j ∈ J0, r j ∈ D j) (hc : ∀ j ∈ J0, Conn H (D j))
    (hd : ∀ i ∈ J0, ∀ j ∈ J0, i ≠ j → Disjoint (D i) (D j))
    (ha : ∀ i ∈ J0, ∀ j ∈ J0, i ≠ j → ∃ a ∈ D i, ∃ b ∈ D j, H.Adj a b)
    (hXD : ∀ x ∈ X, ∀ j ∈ J0, x ∉ D j)
    (hreal : ∀ A : Finset W, X ⊆ A → (bd H ∅ Finset.univ A).card < X.card →
      ∀ j ∈ J0, ∃ v ∈ D j, v ∈ A) (s : ℕ) :
    ∀ J ⊆ J0, (s + 1) * (X.card + 1) ≤ J.card →
      (∀ A : Finset W, X ⊆ A →
        X.card ≤ s + (bd (Quo H (rho D r J)) {w | ∃ j ∈ J, w = r j} Finset.univ A).card) →
      ∃ J' ⊆ J0, ∀ A : Finset W, X ⊆ A →
        X.card ≤ (bd (Quo H (rho D r J')) {w | ∃ j ∈ J', w = r j} Finset.univ A).card := by
  classical
  induction s with
  | zero => intro J hJ _ h; exact ⟨J, hJ, by simpa using h⟩
  | succ s ih =>
    intro J hJ hJc hm
    have hexp : (s + 1 + 1) * (X.card + 1) = (s + 1) * (X.card + 1) + (X.card + 1) := by ring
    rw [hexp] at hJc
    have hJc2 : X.card + 1 ≤ J.card := (Nat.le_add_left _ _).trans hJc
    by_cases hstep : ∀ A : Finset W, X ⊆ A →
        X.card ≤ s + (bd (Quo H (rho D r J)) {w | ∃ j ∈ J, w = r j} Finset.univ A).card
    · exact ih J hJ (by omega) hstep
    push Not at hstep
    set b1 := bd (Quo H (rho D r J)) {w | ∃ j ∈ J, w = r j} Finset.univ with hb1
    let F : Finset (Finset W) := Finset.univ.filter
      (fun A => X ⊆ A ∧ s + (b1 A).card < X.card)
    have hF : F.Nonempty := by
      obtain ⟨A, h1, h2⟩ := hstep
      exact ⟨A, by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h2⟩⟩
    obtain ⟨A, hAF, hmax⟩ := Finset.exists_max_image F Finset.card hF
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hAF hmax
    obtain ⟨hXA, hAc⟩ := hAF
    let K := J.filter (fun j => r j ∈ A)
    have rinj : ∀ i ∈ J0, ∀ j ∈ J0, r i = r j → i = j := by
      intro i hi j hj hij
      by_contra hne
      exact Set.disjoint_left.mp (hd i hi j hj hne) (hr i hi) (hij ▸ hr j hj)
    have hK : K.card ≤ (b1 A).card := by
      apply Finset.card_le_card_of_injOn r
      · intro j hj
        have hj := Finset.mem_filter.mp hj
        exact mem_bd.mpr ⟨hj.2, Or.inl ⟨j, hj.1, rfl⟩⟩
      · intro i hi j hj hij
        exact rinj i (hJ (Finset.mem_filter.mp hi).1) j (hJ (Finset.mem_filter.mp hj).1) hij
    have hJ' : J \ K ⊆ J0 := Finset.sdiff_subset.trans hJ
    have hJ'c : (J \ K).card + K.card = J.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    refine ih (J \ K) hJ' (by omega) ?_
    intro B hXB
    by_contra hBc
    push Not at hBc
    set b2 := bd (Quo H (rho D r (J \ K))) {w | ∃ j ∈ J \ K, w = r j} Finset.univ B with hb2
    have dJ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (D i) (D j) :=
      fun i hi j hj => hd i (hJ hi) j (hJ hj)
    have dJ' : ∀ i ∈ J \ K, ∀ j ∈ J \ K, i ≠ j → Disjoint (D i) (D j) :=
      fun i hi j hj => hd i (hJ' hi) j (hJ' hj)
    -- a clean index
    have hJKc : X.card + 1 ≤ (J \ K).card := by
      have h1 : X.card + 1 ≤ (s + 1) * (X.card + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    obtain ⟨i0, hi0, hi0B⟩ : ∃ i ∈ J \ K, r i ∉ B := by
      by_contra hcon
      push Not at hcon
      have : (J \ K).card ≤ b2.card := by
        apply Finset.card_le_card_of_injOn r
        · intro j hj
          exact mem_bd.mpr ⟨hcon j hj, Or.inl ⟨j, hj, rfl⟩⟩
        · intro i hi j hj hij
          exact rinj i (hJ' hi) j (hJ' hj) hij
      omega
    -- vertices of K-sets are ordinary in the second quotient
    have ordK : ∀ j ∈ K, ∀ v ∈ D j, rho D r (J \ K) v = v := by
      intro j hj v hv
      apply rho_not
      intro i hi hvi
      have hi' := Finset.mem_sdiff.mp hi
      have hne : i ≠ j := fun e => hi'.2 (e ▸ hj)
      exact Set.disjoint_left.mp (hd i (hJ' hi) j (hJ (Finset.mem_filter.mp hj).1) hne) hvi hv
    let B' : Finset W := B.filter (fun v => ∀ j ∈ K, v ∉ D j) ∪
      (K.filter (fun j => ∃ v ∈ D j, v ∈ B)).image r
    have memB' : ∀ v, v ∈ B' ↔ (v ∈ B ∧ ∀ j ∈ K, v ∉ D j) ∨
        ∃ j ∈ K, (∃ v ∈ D j, v ∈ B) ∧ r j = v := by
      intro v
      simp only [B', Finset.mem_union, Finset.mem_filter, Finset.mem_image, and_assoc]
    have KJ : ∀ j ∈ K, j ∈ J := fun j hj => (Finset.mem_filter.mp hj).1
    have hXB' : X ⊆ B' := by
      intro x hx
      exact (memB' x).2 (Or.inl ⟨hXB hx, fun j hj => hXD x hx j (hJ (KJ j hj))⟩)
    have hbdB' : b1 B' ⊆ b2.image (rho D r J) := by
      intro a haa
      obtain ⟨haB, haZ⟩ := mem_bd.mp haa
      rw [Finset.mem_image]
      rcases (memB' a).1 haB with ⟨haB1, haK⟩ | ⟨j, hj, ⟨v, hvD, hvB⟩, rfl⟩
      · -- ordinary a
        rcases haZ with ⟨j, hj, rfl⟩ | ⟨b, _, hbB, hab, a', b', ha', hb', hab'⟩
        · have hjK : j ∉ K := fun hjK => haK j hjK (hr j (hJ hj))
          exact ⟨r j, mem_bd.mpr ⟨haB1, Or.inl ⟨j, Finset.mem_sdiff.mpr ⟨hj, hjK⟩, rfl⟩⟩,
            rho_mem dJ hj (hr j (hJ hj))⟩
        · -- a in quotient; rho a = a
          have haa : rho D r J a = a := by
            by_cases h : ∃ j ∈ J, a' ∈ D j
            · obtain ⟨j, hj, h⟩ := h
              have : a = r j := by rw [← ha']; exact rho_mem dJ hj h
              rw [this]; exact rho_mem dJ hj (hr j (hJ hj))
            · push Not at h
              have : a = a' := by rw [← ha']; exact rho_not h
              rw [this]; exact rho_not h
          -- first quotient image of a' in second quotient is a
          have ha2 : rho D r (J \ K) a' = a := by
            by_cases h : ∃ j ∈ J, a' ∈ D j
            · obtain ⟨j, hj, h⟩ := h
              have e : a = r j := by rw [← ha']; exact rho_mem dJ hj h
              have hjK : j ∉ K := fun hjK => haK j hjK (e ▸ hr j (hJ hj))
              rw [e]; exact rho_mem dJ' (Finset.mem_sdiff.mpr ⟨hj, hjK⟩) h
            · push Not at h
              have : a = a' := by rw [← ha']; exact rho_not h
              rw [this]; exact rho_not (fun j hj => h j (Finset.mem_sdiff.mp hj).1)
          refine ⟨a, mem_bd.mpr ⟨haB1, Or.inr ⟨rho D r (J \ K) b', Finset.mem_univ _, ?_, ?_⟩⟩, haa⟩
          · intro hbad
            apply hbB
            rw [memB']
            by_cases h : ∃ j ∈ J, b' ∈ D j
            · obtain ⟨j, hj, h⟩ := h
              have e : b = r j := by rw [← hb']; exact rho_mem dJ hj h
              by_cases hjK : j ∈ K
              · right
                rw [ordK j hjK b' h] at hbad
                exact ⟨j, hjK, ⟨b', h, hbad⟩, e.symm⟩
              · left
                rw [rho_mem dJ' (Finset.mem_sdiff.mpr ⟨hj, hjK⟩) h] at hbad
                rw [e]
                refine ⟨hbad, fun i hi hri => ?_⟩
                have hne : j ≠ i := fun e => hjK (e ▸ hi)
                exact Set.disjoint_left.mp (dJ j hj i (KJ i hi) hne) (hr j (hJ hj)) hri
            · push Not at h
              have e : b = b' := by rw [← hb']; exact rho_not h
              rw [rho_not (fun j hj => h j (Finset.mem_sdiff.mp hj).1)] at hbad
              left; rw [e]
              exact ⟨hbad, fun i hi => h i (KJ i hi)⟩
          · refine ⟨?_, a', b', ha2, rfl, hab'⟩
            intro e
            -- a = rho2 b' ; then rho1 b' = rho1 a = a, contradiction
            apply hab
            rw [← hb']
            by_cases h : ∃ j ∈ J, b' ∈ D j
            · obtain ⟨j, hj, h⟩ := h
              by_cases hjK : j ∈ K
              · rw [ordK j hjK b' h] at e
                exact absurd (e ▸ h) (haK j hjK)
              · rw [rho_mem dJ' (Finset.mem_sdiff.mpr ⟨hj, hjK⟩) h] at e
                rw [e, rho_mem dJ hj h]
            · push Not at h
              rw [rho_not (fun j hj => h j (Finset.mem_sdiff.mp hj).1)] at e
              rw [e, rho_not h]
      · -- contracted representative
        have hjJ := KJ j hj
        suffices hs : ∃ w ∈ D j, w ∈ b2 by
          obtain ⟨w, hw, hwb⟩ := hs
          exact ⟨w, hwb, rho_mem dJ hjJ hw⟩
        by_contra hcon
        push Not at hcon
        have hstay : ∀ w ∈ D j, w ∈ B → ∀ c, H.Adj w c → rho D r (J \ K) c ∈ B := by
          intro w hw hwB c hwc
          by_contra hcB
          apply hcon w hw
          refine mem_bd.mpr ⟨hwB, Or.inr ⟨_, Finset.mem_univ _, hcB, ?_, w, c, ordK j hj w hw, rfl, hwc⟩⟩
          intro e; exact hcB (e ▸ hwB)
        have hsub : D j ⊆ (B : Set W) := by
          refine conn_sub (hc j (hJ hjJ)) _ hvD hvB ?_
          intro w hw hwB c hcD hwc
          have := hstay w hw hwB c hwc
          rwa [ordK j hj c hcD] at this
        have hne : j ≠ i0 := fun e => (Finset.mem_sdiff.mp hi0).2 (e ▸ hj)
        obtain ⟨p, hp, q, hq, hpq⟩ := ha j (hJ hjJ) i0 (hJ' hi0) hne
        have := hstay p hp (hsub hp) q hpq
        rw [rho_mem dJ' hi0 hq] at this
        exact hi0B this
    have hB'c : (b1 B').card ≤ b2.card :=
      (Finset.card_le_card hbdB').trans Finset.card_image_le
    have hsm := bd_submod (Quo H (rho D r J)) {w | ∃ j ∈ J, w = r j} Finset.univ A B'
    have hlow := hm (A ∩ B') (Finset.subset_inter hXA hXB')
    rw [← hb1] at hsm
    have hB'A : B' ⊆ A := by
      have h1 := hmax (A ∪ B') ⟨hXA.trans Finset.subset_union_left, by omega⟩
      have h2 : A = A ∪ B' := Finset.eq_of_subset_of_card_le Finset.subset_union_left h1
      rw [h2]; exact Finset.subset_union_right
    have hclean : ∀ j ∈ J \ K, r j ∉ B := by
      intro j hj hjB
      have hj' := Finset.mem_sdiff.mp hj
      apply hj'.2
      refine Finset.mem_filter.mpr ⟨hj'.1, hB'A ((memB' _).2 (Or.inl ⟨hjB, fun i hi hri => ?_⟩))⟩
      have hne : j ≠ i := fun e => hj'.2 (e ▸ hi)
      exact Set.disjoint_left.mp (dJ j hj'.1 i (KJ i hi) hne) (hr j (hJ hj'.1)) hri
    let B2 := B.filter (fun v => ∀ j ∈ J \ K, v ∉ D j)
    have hXB2 : X ⊆ B2 := fun x hx =>
      Finset.mem_filter.mpr ⟨hXB hx, fun j hj => hXD x hx j (hJ' hj)⟩
    have hB2 : bd H ∅ Finset.univ B2 ⊆ b2 := by
      intro a haa
      obtain ⟨h1, h2⟩ := mem_bd.mp haa
      obtain ⟨haB, haD⟩ := Finset.mem_filter.mp h1
      rcases h2 with h2 | ⟨b, _, hb, hab⟩
      · exact absurd h2 (Set.notMem_empty _)
      have hbB : rho D r (J \ K) b ∉ B := by
        by_cases h : ∃ j ∈ J \ K, b ∈ D j
        · obtain ⟨j, hj, h⟩ := h
          rw [rho_mem dJ' hj h]; exact hclean j hj
        · push Not at h
          rw [rho_not h]
          exact fun hbB => hb (Finset.mem_filter.mpr ⟨hbB, h⟩)
      refine mem_bd.mpr ⟨haB, Or.inr ⟨_, Finset.mem_univ _, hbB, ?_, a, b, rho_not haD, rfl, hab⟩⟩
      intro e; exact hbB (e ▸ haB)
    have hB2c := Finset.card_le_card hB2
    obtain ⟨v, hv, hvB⟩ := hreal B2 hXB2 (by omega) i0 (hJ' hi0)
    exact (Finset.mem_filter.mp hvB).2 i0 hi0 hv

lemma rooted {W : Type*} [Fintype W] (H : SimpleGraph W) (X : Finset W) (D : ℕ → Set W)
    (J0 : Finset ℕ) (hne : ∀ j ∈ J0, (D j).Nonempty) (hc : ∀ j ∈ J0, Conn H (D j))
    (hd : ∀ i ∈ J0, ∀ j ∈ J0, i ≠ j → Disjoint (D i) (D j))
    (ha : ∀ i ∈ J0, ∀ j ∈ J0, i ≠ j → ∃ a ∈ D i, ∃ b ∈ D j, H.Adj a b)
    (hXD : ∀ x ∈ X, ∀ j ∈ J0, x ∉ D j)
    (hreal : ∀ A : Finset W, X ⊆ A → (bd H ∅ Finset.univ A).card < X.card →
      ∀ j ∈ J0, ∃ v ∈ D j, v ∈ A) (hcard : (X.card + 1) * (X.card + 1) ≤ J0.card) :
    ∃ C : W → Set W, (∀ x ∈ X, x ∈ C x ∧ Conn H (C x) ∧ ∃ j ∈ J0, D j ⊆ C x) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (C x) (C y) := by
  classical
  have hex : ∀ j, ∃ w : W, j ∈ J0 → w ∈ D j := by
    intro j
    by_cases hj : j ∈ J0
    · obtain ⟨w, hw⟩ := hne j hj; exact ⟨w, fun _ => hw⟩
    · have : J0.Nonempty := Finset.card_pos.mp (by nlinarith)
      obtain ⟨i, hi⟩ := this
      obtain ⟨w, _⟩ := hne i hi
      exact ⟨w, fun h => absurd h hj⟩
  choose r hr using hex
  obtain ⟨J, hJ, hm⟩ := rooted_step H X D r J0 hr hc hd ha hXD hreal X.card J0 subset_rfl hcard
    (fun A _ => by omega)
  obtain ⟨C, hC, hCd⟩ := menger _ _ X hm
  have dJ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (D i) (D j) :=
    fun i hi j hj => hd i (hJ hi) j (hJ hj)
  refine ⟨fun x => rho D r J ⁻¹' C x, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2, z, ⟨j, hj, rfl⟩, hz⟩ := hC x hx
    refine ⟨?_, quo_conn ?_ h2, j, hJ hj, ?_⟩
    · show rho D r J x ∈ C x
      rw [rho_not (fun j hj => hXD x hx j (hJ hj))]; exact h1
    · intro u v huv
      by_cases hu : ∃ j ∈ J, u ∈ D j
      · obtain ⟨j, hj, hu⟩ := hu
        have e1 := rho_mem (r := r) dJ hj hu
        have hv : v ∈ D j := by
          by_cases hv : ∃ i ∈ J, v ∈ D i
          · obtain ⟨i, hi, hv⟩ := hv
            have e2 := rho_mem (r := r) dJ hi hv
            by_cases hij : i = j
            · exact hij ▸ hv
            · exact absurd (e2 ▸ hr i (hJ hi)) (fun h => by
                have : r i ∈ D j := by rw [← e2, ← huv, e1]; exact hr j (hJ hj)
                exact Set.disjoint_left.mp (dJ i hi j hj hij) (hr i (hJ hi)) this)
          · push Not at hv
            rw [e1, rho_not hv] at huv
            rw [← huv]; exact hr j (hJ hj)
        have p := hc j (hJ hj) u hu v hv
        clear huv hv
        induction p with
        | refl => exact .refl
        | tail _ h ih =>
          exact ih.tail ⟨h.1, by rw [e1, rho_mem dJ hj h.2.1], by rw [e1, rho_mem dJ hj h.2.2]⟩
      · push Not at hu
        by_cases hv : ∃ i ∈ J, v ∈ D i
        · obtain ⟨i, hi, hv⟩ := hv
          rw [rho_not hu, rho_mem dJ hi hv] at huv
          exact absurd (huv ▸ hr i (hJ hi)) (hu i hi)
        · push Not at hv
          rw [rho_not hu, rho_not hv] at huv
          rw [huv]
    · intro w hw
      show rho D r J w ∈ C x
      rw [rho_mem dJ hj hw]; exact hz
  · intro x hx y hy hxy
    exact Disjoint.preimage _ (hCd x hx y hy hxy)

lemma transversal (m L : ℕ) : ∃ K : ℕ, ∀ (ι α V : Type) (E : Finset ι), E.card ≤ L →
    ∀ (F : ι → α → Set V) (T : ι → Finset α), (∀ e ∈ E, K ≤ (T e).card) →
    (∃ f : ι → Option α, (∀ e ∈ E, ∃ a ∈ T e, f e = some a) ∧ ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' →
      ∀ a b, f e = some a → f e' = some b → Disjoint (F e a) (F e' b)) ∨
    ∃ e ∈ E, ∃ e' ∈ E, e ≠ e' ∧ ∃ T1 ⊆ T e, ∃ T2 ⊆ T e', T1.card = m ∧ T2.card = m ∧
      ∀ a ∈ T1, ∀ b ∈ T2, ¬ Disjoint (F e a) (F e' b) := by
  classical
  induction L with
  | zero =>
    refine ⟨0, fun ι α V E hE F T _ => Or.inl ⟨fun _ => none, ?_, ?_⟩⟩ <;>
    · have : E = ∅ := Finset.card_eq_zero.mp (by omega)
      subst this; simp
  | succ L ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨L * m + m * K + m + 1, fun ι α V E hE F T hT => ?_⟩
    by_cases hE0 : E = ∅
    · subst hE0; exact Or.inl ⟨fun _ => none, by simp, by simp⟩
    obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
    have hEc := Finset.card_erase_add_one he0
    let N : α → ι → Finset α := fun q f => (T f).filter (fun b => Disjoint (F e0 q) (F f b))
    by_cases hq : ∃ q ∈ T e0, ∀ f ∈ E.erase e0, K ≤ (N q f).card
    · obtain ⟨q, hq, hqN⟩ := hq
      rcases hK ι α V (E.erase e0) (by omega) F (N q) hqN with ⟨f, hf, hfd⟩ | hbad
      · left
        refine ⟨fun e => if e = e0 then some q else f e, ?_, ?_⟩
        · intro e he
          by_cases h : e = e0
          · subst h; exact ⟨q, hq, by simp⟩
          · obtain ⟨a, ha, hfa⟩ := hf e (Finset.mem_erase.mpr ⟨h, he⟩)
            exact ⟨a, (Finset.mem_filter.mp ha).1, by simp [h, hfa]⟩
        · have key : ∀ e ∈ E, e ≠ e0 → ∀ b, f e = some b → Disjoint (F e0 q) (F e b) := by
            intro e he h b hb
            obtain ⟨a, ha, hfa⟩ := hf e (Finset.mem_erase.mpr ⟨h, he⟩)
            rw [hfa] at hb
            cases hb
            exact (Finset.mem_filter.mp ha).2
          intro e he e' he' hne a b hea heb
          by_cases h : e = e0
          · have h' : e' ≠ e0 := fun h' => hne (h.trans h'.symm)
            simp only [ite_eq_left h, Option.some.injEq] at hea
            simp only [ite_eq_right h'] at heb
            rw [h, ← hea]; exact key e' he' h' b heb
          · simp only [ite_eq_right h] at hea
            by_cases h' : e' = e0
            · simp only [ite_eq_left h', Option.some.injEq] at heb
              rw [h', ← heb]; exact (key e he h a hea).symm
            · simp only [ite_eq_right h'] at heb
              exact hfd e (Finset.mem_erase.mpr ⟨h, he⟩) e' (Finset.mem_erase.mpr ⟨h', he'⟩) hne
                a b hea heb
      · right
        obtain ⟨e, he, e', he', hne, T1, hT1, T2, hT2, h⟩ := hbad
        exact ⟨e, Finset.mem_of_mem_erase he, e', Finset.mem_of_mem_erase he', hne, T1,
          hT1.trans (Finset.filter_subset _ _), T2, hT2.trans (Finset.filter_subset _ _), h⟩
    · right
      push Not at hq
      have hex : ∀ q, ∃ f, q ∈ T e0 → f ∈ E.erase e0 ∧ (N q f).card < K := by
        intro q
        by_cases h : q ∈ T e0
        · obtain ⟨f, hf⟩ := hq q h; exact ⟨f, fun _ => hf⟩
        · exact ⟨e0, fun h' => absurd h' h⟩
      choose g hg using hex
      have h0 := hT e0 he0
      have hlt : (E.erase e0).card * m < (T e0).card := by
        have : (E.erase e0).card * m ≤ L * m := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨f, hf, hfc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (fun q hq => (hg q hq).1) hlt
      obtain ⟨T1, hT1, hT1c⟩ := Finset.exists_subset_card_eq hfc.le
      have hT1' : ∀ q ∈ T1, q ∈ T e0 ∧ g q = f := fun q hq => Finset.mem_filter.mp (hT1 hq)
      have hb : (T1.biUnion (fun q => N q f)).card ≤ m * K := by
        rw [← hT1c]
        apply Finset.card_biUnion_le_card_mul
        intro q hq
        obtain ⟨h1, h2⟩ := hT1' q hq
        have := (hg q h1).2
        rw [h2] at this; exact this.le
      have hfT := hT f (Finset.mem_of_mem_erase hf)
      have hsd := Finset.le_card_sdiff (T1.biUnion (fun q => N q f)) (T f)
      obtain ⟨T2, hT2, hT2c⟩ := Finset.exists_subset_card_eq
        (show m ≤ (T f \ T1.biUnion (fun q => N q f)).card by omega)
      refine ⟨e0, he0, f, Finset.mem_of_mem_erase hf, (Finset.ne_of_mem_erase hf).symm, T1,
        fun q hq => (hT1' q hq).1, T2, hT2.trans Finset.sdiff_subset, hT1c, hT2c, ?_⟩
      intro a ha b hb' hdis
      have h1 := Finset.mem_sdiff.mp (hT2 hb')
      exact h1.2 (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨h1.1, hdis⟩⟩)

def Hg {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj p q := G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
  symm := ⟨by
    rintro p q (h | ⟨h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by
    rintro p (h | ⟨_, h⟩)
    · exact G.loopless.irrefl _ h
    · exact h rfl⟩

def lay {V : Type*} (S : Set V) (b : Bool) : Set (V × Bool) := {p | p.1 ∈ S ∧ p.2 = b}

lemma lay_conn {V : Type*} {G : SimpleGraph V} {S : Set V} (hS : Conn G S) (b : Bool) :
    Conn (Hg G) (lay S b) := by
  rintro ⟨u, bu⟩ ⟨hu, hbu⟩ ⟨v, bv⟩ ⟨hv, hbv⟩
  simp only at hu hv hbu hbv
  subst hbu; subst hbv
  have p := hS u hu v hv
  clear hv
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨Or.inl h.1, ⟨h.2.1, rfl⟩, ⟨h.2.2, rfl⟩⟩

lemma lay_twin {V : Type*} {G : SimpleGraph V} {S T : Set V} (hS : Conn G S) (hT : Conn G T)
    {c : V} (h1 : c ∈ S) (h2 : c ∈ T) : Conn (Hg G) (lay S false ∪ lay T true) :=
  conn_union_adj (a := (c, false)) (b := (c, true)) (lay_conn hS _) (lay_conn hT _)
    ⟨h1, rfl⟩ ⟨h2, rfl⟩ (Or.inr ⟨rfl, by simp⟩)

lemma enum {α : Type*} (T : Finset α) (M : ℕ) (hM : 1 ≤ M) (hT : T.card = M) :
    ∃ a : ℕ → α, (∀ i < M, a i ∈ T) ∧ ∀ i < M, ∀ j < M, a i = a j → i = j := by
  obtain ⟨a0, _⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  let e := T.equivFinOfCardEq hT
  refine ⟨fun i => if h : i < M then (e.symm ⟨i, h⟩ : α) else a0, ?_, ?_⟩
  · intro i hi; simp only [dite_eq_left hi]; exact (e.symm ⟨i, hi⟩).2
  · intro i hi j hj h
    simp only [dite_eq_left hi, dite_eq_left hj] at h
    have := e.symm.injective (Subtype.ext h)
    simpa using this

lemma model (M q : ℕ) (hM : 1 ≤ M) : ∃ θ0 : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (θ : ℕ)
    (h : Haven G θ), θ0 ≤ θ → ∃ D : ℕ → Set (V × Bool),
      (∀ i < M, Conn (Hg G) (D i)) ∧
      (∀ i < M, ∀ j < M, i ≠ j → Disjoint (D i) (D j)) ∧
      (∀ i < M, ∀ j < M, i ≠ j → ∃ a ∈ D i, ∃ b ∈ D j, (Hg G).Adj a b) ∧
      (∀ i < M, (D i).Nonempty) ∧
      ∀ S : Finset V, S.card < q →
        ∀ T : Finset ℕ, (∀ i ∈ T, i < M ∧ ¬ ∃ v ∈ h.β S, (v, false) ∈ D i) → T.card ≤ S.card := by
  classical
  obtain ⟨K, hK⟩ := transversal M (M * M)
  refine ⟨2 * (M * (K + q + 1)) + 2 * (K + q + 1), fun V _ G θ h hθ => ?_⟩
  set k := K + q + 1 with hk
  obtain ⟨P0, hP0, hP0d⟩ := big_sets h k M (by omega) (by omega) (h.conn ∅ (by simp))
  let P : ℕ → Set V := fun i => {v | v ∈ P0 i}
  have hP : ∀ i < M, Conn G (P i) ∧ ∀ S : Finset V, S.card < k → ∃ v ∈ P i, v ∈ h.β S :=
    fun i hi => ⟨list_conn _ (hP0 i hi).1.2, (hP0 i hi).2⟩
  have hPd : ∀ i < M, ∀ j < M, i ≠ j → Disjoint (P i) (P j) := fun i hi j hj hij =>
    Set.disjoint_left.mpr fun _ hv hv' => hP0d i hi j hj hij hv hv'
  have hA : ∀ i, ∃ A : Finset V, i < M → (∀ a ∈ A, a ∈ P i) ∧ A.card = k ∧ Ind h A := by
    intro i
    by_cases hi : i < M
    · obtain ⟨A, hA⟩ := ext_ind h k (P i) (by omega) (hP i hi).2 k le_rfl
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose A hA using hA
  have hC : ∀ e : ℕ × ℕ, ∃ C : V → Set V, e.1 < M → e.2 < M →
      (∀ x ∈ A e.1, x ∈ C x ∧ Conn G (C x) ∧ (∃ z ∈ P e.2, z ∈ C x)) ∧
      ∀ x ∈ A e.1, ∀ y ∈ A e.1, x ≠ y → Disjoint (C x) (C y) := by
    intro e
    by_cases h1 : e.1 < M
    · by_cases h2 : e.2 < M
      · obtain ⟨C, hC⟩ := linkage h k (A e.1) (hA _ h1).2.2 (hA _ h1).2.1 (P e.2) (by omega)
          (hP _ h2).2
        exact ⟨C, fun _ _ => hC⟩
      · exact ⟨fun _ => ∅, fun _ h => absurd h h2⟩
    · exact ⟨fun _ => ∅, fun h => absurd h h1⟩
  choose C hC using hC
  let E : Finset (ℕ × ℕ) := (Finset.range M ×ˢ Finset.range M).filter (fun e => e.1 < e.2)
  have memE : ∀ e, e ∈ E ↔ (e.1 < M ∧ e.2 < M) ∧ e.1 < e.2 := by
    intro e; simp [E]
  have hEc : E.card ≤ M * M := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  rcases hK (ℕ × ℕ) V V E hEc C (fun e => A e.1) (fun e he => by
      rw [(hA _ ((memE e).1 he).1.1).2.1]; omega) with ⟨f, hf, hfd⟩ | hdense
  · -- sparse
    let R : ℕ × ℕ → Set V := fun e => {v | ∃ a, f e = some a ∧ v ∈ C e a}
    have hR : ∀ e ∈ E, Conn G (R e) ∧ (∃ v ∈ P e.1, v ∈ R e) ∧ (∃ v ∈ P e.2, v ∈ R e) := by
      intro e he
      obtain ⟨a, haA, hfa⟩ := hf e he
      obtain ⟨⟨h1, h2⟩, _⟩ := (memE e).1 he
      obtain ⟨c1, c2, z, hz, hzC⟩ := (hC e h1 h2).1 a haA
      have : R e = C e a := by
        ext v; simp [R, hfa]
      rw [this]
      exact ⟨c2, ⟨a, (hA _ h1).1 a haA, c1⟩, ⟨z, hz, hzC⟩⟩
    have hRd : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → Disjoint (R e) (R e') := by
      intro e he e' he' hne
      rw [Set.disjoint_left]
      rintro v ⟨a, ha, hv⟩ ⟨b, hb, hv'⟩
      exact Set.disjoint_left.mp (hfd e he e' he' hne a b ha hb) hv hv'
    let D : ℕ → Set (V × Bool) := fun i => lay (P i) false ∪ ⋃ j ∈ {j | (i, j) ∈ E}, lay (R (i, j)) true
    have memD : ∀ i p, p ∈ D i ↔ (p.1 ∈ P i ∧ p.2 = false) ∨
        ∃ j, (i, j) ∈ E ∧ p.1 ∈ R (i, j) ∧ p.2 = true := by
      intro i p
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · exact Or.inl ⟨h1, h2⟩
        · simp only [Set.mem_iUnion] at h1
          obtain ⟨j, hj, h1, h2⟩ := h1
          exact Or.inr ⟨j, hj, h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩)
        · exact Or.inl ⟨h1, h2⟩
        · refine Or.inr ?_
          simp only [Set.mem_iUnion]
          exact ⟨j, hj, h1, h2⟩
    have hPne : ∀ i < M, (P i).Nonempty := by
      intro i hi
      obtain ⟨v, hv, _⟩ := (hP i hi).2 ∅ (by rw [Finset.card_empty]; omega)
      exact ⟨v, hv⟩
    have hadj : ∀ i < M, ∀ j < M, i < j → ∃ a ∈ D i, ∃ b ∈ D j, (Hg G).Adj a b := by
      intro i hi j hj hij
      have he : (i, j) ∈ E := (memE _).2 ⟨⟨hi, hj⟩, hij⟩
      obtain ⟨_, _, v, hv, hvR⟩ := hR _ he
      exact ⟨(v, true), (memD _ _).2 (Or.inr ⟨j, he, hvR, rfl⟩), (v, false),
        (memD _ _).2 (Or.inl ⟨hv, rfl⟩), Or.inr ⟨rfl, by simp⟩⟩
    refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      apply conn_biUnion
      · obtain ⟨v, hv⟩ := hPne i hi
        exact ⟨(v, false), hv, rfl⟩
      · intro j hj
        obtain ⟨h1, ⟨v, hv, hvR⟩, _⟩ := hR _ hj
        exact lay_twin (hP i hi).1 h1 hv hvR
      · exact lay_conn (hP i hi).1 _
    · intro i hi j hj hij
      rw [Set.disjoint_left]
      intro p hp hp'
      rcases (memD i p).1 hp with ⟨h1, h2⟩ | ⟨a, ha, h1, h2⟩
      · rcases (memD j p).1 hp' with ⟨h3, h4⟩ | ⟨b, hb, h3, h4⟩
        · exact Set.disjoint_left.mp (hPd i hi j hj hij) h1 h3
        · rw [h2] at h4; cases h4
      · rcases (memD j p).1 hp' with ⟨h3, h4⟩ | ⟨b, hb, h3, h4⟩
        · rw [h2] at h4; cases h4
        · exact Set.disjoint_left.mp (hRd _ ha _ hb (fun e => hij (Prod.ext_iff.mp e).1)) h1 h3
    · intro i hi j hj hij
      rcases Nat.lt_or_gt_of_ne hij with h1 | h1
      · exact hadj i hi j hj h1
      · obtain ⟨a, ha, b, hb, hab⟩ := hadj j hj i hi h1
        exact ⟨b, hb, a, ha, hab.symm⟩
    · intro i hi
      obtain ⟨v, hv⟩ := hPne i hi
      exact ⟨(v, false), (memD _ _).2 (Or.inl ⟨hv, rfl⟩)⟩
    · intro S hS T hT
      have hTe : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨hi, hcon⟩ := hT i hi
        obtain ⟨v, hv, hvS⟩ := (hP i hi).2 S (by omega)
        exact hcon ⟨v, hvS, (memD _ _).2 (Or.inl ⟨hv, rfl⟩)⟩
      rw [hTe]; simp
  · -- dense
    obtain ⟨e, he, e', he', _, T1, hT1, T2, hT2, hc1, hc2, hmeet⟩ := hdense
    obtain ⟨a, ha, hai⟩ := enum T1 M hM hc1
    obtain ⟨b, hb, hbi⟩ := enum T2 M hM hc2
    have he := ((memE e).1 he).1
    have he' := ((memE e').1 he').1
    have Ca := hC e he.1 he.2
    have Cb := hC e' he'.1 he'.2
    have hm : ∀ i < M, ∀ j < M, ∃ v, v ∈ C e (a i) ∧ v ∈ C e' (b j) := by
      intro i hi j hj
      exact Set.not_disjoint_iff.mp (hmeet _ (ha i hi) _ (hb j hj))
    refine ⟨fun i => lay (C e (a i)) false ∪ lay (C e' (b i)) true, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨v, h1, h2⟩ := hm i hi i hi
      exact lay_twin (Ca.1 _ (hT1 (ha i hi))).2.1 (Cb.1 _ (hT2 (hb i hi))).2.1 h1 h2
    · intro i hi j hj hij
      rw [Set.disjoint_left]
      rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact Set.disjoint_left.mp (Ca.2 _ (hT1 (ha i hi)) _ (hT1 (ha j hj))
          (fun h => hij (hai i hi j hj h))) h1 h3
      · rw [h2] at h4; cases h4
      · rw [h2] at h4; cases h4
      · exact Set.disjoint_left.mp (Cb.2 _ (hT2 (hb i hi)) _ (hT2 (hb j hj))
          (fun h => hij (hbi i hi j hj h))) h1 h3
    · intro i hi j hj hij
      obtain ⟨v, h1, h2⟩ := hm i hi j hj
      exact ⟨(v, false), Or.inl ⟨h1, rfl⟩, (v, true), Or.inr ⟨h2, rfl⟩, Or.inr ⟨rfl, by simp⟩⟩
    · intro i hi
      obtain ⟨v, h1, h2⟩ := hm i hi i hi
      exact ⟨(v, false), Or.inl ⟨h1, rfl⟩⟩
    · intro S hS T hT
      refine le_trans ?_ ((hA e.1 he.1).2.2 S)
      apply Finset.card_le_card_of_injOn a
      · intro i hi
        obtain ⟨hi, hn⟩ := hT i hi
        refine mem_beh.mpr ⟨hT1 (ha i hi), fun hbad => hn ⟨a i, hbad, Or.inl ⟨?_, rfl⟩⟩⟩
        exact (Ca.1 _ (hT1 (ha i hi))).1
      · intro i hi j hj hij
        exact hai i (hT i hi).1 j (hT j hj).1 hij

lemma card_hit {W α : Type*} (X : Finset W) (D : α → Set W) (T : Finset α)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (D i) (D j)) (h : ∀ j ∈ T, ∃ x ∈ X, x ∈ D j) :
    T.card ≤ X.card := by
  classical
  by_cases hT : T = ∅
  · subst hT; simp
  obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  obtain ⟨w, _⟩ := h j0 hj0
  have : Nonempty W := ⟨w⟩
  choose! f hf using h
  apply Finset.card_le_card_of_injOn f (fun j hj => (hf j hj).1)
  intro i hi j hj hij
  by_contra hne
  exact Set.disjoint_left.mp (hd i hi j hj hne) (hf i hi).2 (hij ▸ (hf j hj).2)

end ChenPrescribedParityMarker
