/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see ChenPrescribedParityMarker/LICENSE.

Ported from integrations/mission-proofs/live/chen-parity-free-exact-one-marker.lean in this
repository (proof by Jaaaayden, written in an automated proving harness).  Changes: split into modules, narrow
imports and a new namespace.
-/
import Conjectures.ChenPrescribedParityMarker.Conn

/-!
# Havens, independent sets and linkages

A haven of order `θ` chooses a component of `G - S` for every set `S` of at most `θ` vertices.
-/

namespace ChenPrescribedParityMarker

structure Haven {V : Type*} (G : SimpleGraph V) (θ : ℕ) where
  β : Finset V → Set V
  conn : ∀ S : Finset V, S.card ≤ θ → Conn G (β S)
  ne : ∀ S : Finset V, S.card ≤ θ → (β S).Nonempty
  disj : ∀ S : Finset V, S.card ≤ θ → ∀ v ∈ S, v ∉ β S
  closed : ∀ S : Finset V, S.card ≤ θ → ∀ a ∈ β S, ∀ b, b ∉ S → G.Adj a b → b ∈ β S
  anti : ∀ S S' : Finset V, S ⊆ S' → S'.card ≤ θ → β S' ⊆ β S

lemma haven_eq {V : Type*} {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (B : Set V)
    (hB : Conn G B) (I : Finset V) (hI : I.card ≤ θ) (hIB : ∀ v, v ∈ I ↔ v ∉ B ∧ ∃ b ∈ B, G.Adj b v)
    {c : V} (hc : c ∈ B) (hc' : c ∈ h.β I) : h.β I = B := by
  apply Set.Subset.antisymm
  · refine conn_sub (h.conn I hI) B hc' hc ?_
    intro a _ ha b hb hab
    by_contra hbB
    exact h.disj I hI b ((hIB b).2 ⟨hbB, a, ha, hab⟩) hb
  · refine conn_sub hB _ hc hc' ?_
    intro a _ ha b hb hab
    exact h.closed I hI a ha b (fun hbI => ((hIB b).1 hbI).1 hb) hab

lemma haven_submod {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ)
    (S1 S2 : Finset V) (hs : S1.card + S2.card ≤ θ) :
    ∃ U I : Finset V, U.card + I.card ≤ S1.card + S2.card ∧ h.β U ⊆ h.β S1 ∧ h.β U ⊆ h.β S2 ∧
      h.β I = h.β S1 ∪ h.β S2 := by
  classical
  have hc12 : (S1 ∪ S2).card ≤ θ := (Finset.card_union_le _ _).trans hs
  have a1 := h.anti S1 (S1 ∪ S2) Finset.subset_union_left hc12
  have a2 := h.anti S2 (S1 ∪ S2) Finset.subset_union_right hc12
  obtain ⟨c, hc⟩ := h.ne _ hc12
  let U := Finset.univ.filter (fun v => v ∉ h.β (S1 ∪ S2) ∧ ∃ b ∈ h.β (S1 ∪ S2), G.Adj b v)
  let I := Finset.univ.filter (fun v => v ∉ h.β S1 ∪ h.β S2 ∧ ∃ b ∈ h.β S1 ∪ h.β S2, G.Adj b v)
  have hUs : U ⊆ S1 ∪ S2 := by
    intro v hv
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨h1, b, hb, hbv⟩ := hv
    by_contra hv
    exact h1 (h.closed _ hc12 b hb v hv hbv)
  have hs1 : S1.card ≤ θ := by omega
  have hs2 : S2.card ≤ θ := by omega
  have hIs : I ⊆ S1 ∪ S2 := by
    intro v hv
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union, not_or] at hv
    obtain ⟨⟨h1, h2⟩, b, hb | hb, hbv⟩ := hv
    · by_contra hv
      exact h1 (h.closed _ hs1 b hb v (fun h => hv (Finset.mem_union_left _ h)) hbv)
    · by_contra hv
      exact h2 (h.closed _ hs2 b hb v (fun h => hv (Finset.mem_union_right _ h)) hbv)
  have hUI : U ∩ I ⊆ S1 ∩ S2 := by
    intro v hv
    simp only [U, I, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union,
      not_or] at hv
    obtain ⟨⟨_, b, hb, hbv⟩, ⟨h1, h2⟩, _⟩ := hv
    rw [Finset.mem_inter]
    constructor
    · by_contra hv; exact h1 (h.closed _ hs1 b (a1 hb) v hv hbv)
    · by_contra hv; exact h2 (h.closed _ hs2 b (a2 hb) v hv hbv)
  have hUeq : h.β U = h.β (S1 ∪ S2) := by
    refine haven_eq h _ (h.conn _ hc12) U ((Finset.card_le_card hUs).trans hc12) ?_ hc
      (h.anti U _ hUs hc12 hc)
    intro v; simp [U]
  have hIeq : h.β I = h.β S1 ∪ h.β S2 := by
    refine haven_eq h _ (conn_union (h.conn _ hs1) (h.conn _ hs2) (a1 hc) (a2 hc)) I
      ((Finset.card_le_card hIs).trans hc12) ?_ (Or.inl (a1 hc)) (h.anti I _ hIs hc12 hc)
    intro v; simp [I]
  refine ⟨U, I, ?_, hUeq ▸ a1, hUeq ▸ a2, hIeq⟩
  rw [← Finset.card_union_add_card_inter U I, ← Finset.card_union_add_card_inter S1 S2]
  exact Nat.add_le_add (Finset.card_le_card (Finset.union_subset hUs hIs)) (Finset.card_le_card hUI)

open Classical in
noncomputable def beh {V : Type*} {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (A S : Finset V) :
    Finset V := A.filter (fun a => a ∉ h.β S)

lemma mem_beh {V : Type*} {G : SimpleGraph V} {θ : ℕ} {h : Haven G θ} {A S : Finset V} {a : V} :
    a ∈ beh h A S ↔ a ∈ A ∧ a ∉ h.β S := by
  classical
  unfold beh; rw [Finset.mem_filter]

def Ind {V : Type*} {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (A : Finset V) : Prop :=
  ∀ S : Finset V, (beh h A S).card ≤ S.card

lemma ext_ind {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (k : ℕ)
    (P : Set V) (hk : 2 * k ≤ θ) (hbig : ∀ S : Finset V, S.card < k → ∃ p ∈ P, p ∈ h.β S) :
    ∀ j, j ≤ k → ∃ A : Finset V, (∀ a ∈ A, a ∈ P) ∧ A.card = j ∧ Ind h A := by
  classical
  intro j
  induction j with
  | zero => intro _; exact ⟨∅, by simp, by simp, fun S => by simp [beh]⟩
  | succ j ih =>
    intro hj
    obtain ⟨A, hAP, hAc, hA⟩ := ih (by omega)
    by_contra hcon
    push Not at hcon
    have hbA : ∀ S, (beh h A S).card ≤ j := fun S => by
      rw [← hAc]; exact Finset.card_le_card (fun v hv => (mem_beh.mp hv).1)
    have tight : ∀ p ∈ P, ∃ S : Finset V, S.card ≤ (beh h A S).card ∧ p ∉ h.β S := by
      intro p hp
      by_cases hpA : p ∈ A
      · refine ⟨A, Finset.card_le_card ?_, h.disj A (by omega) p hpA⟩
        intro v hv
        exact mem_beh.mpr ⟨hv, h.disj A (by omega) v hv⟩
      have h1 := hcon (insert p A) (by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hp
        · exact hAP a ha) (by rw [Finset.card_insert_of_notMem hpA, hAc])
      unfold Ind at h1
      push Not at h1
      obtain ⟨S, hS⟩ := h1
      have h2 : beh h (insert p A) S ⊆ insert p (beh h A S) := by
        intro v; simp only [mem_beh, Finset.mem_insert]; tauto
      have h3 := Finset.card_le_card h2
      have h4 := Finset.card_insert_le p (beh h A S)
      refine ⟨S, by omega, fun hpS => ?_⟩
      have h5 : beh h (insert p A) S ⊆ beh h A S := by
        intro v; simp only [mem_beh, Finset.mem_insert]
        rintro ⟨rfl | h6, h7⟩
        · exact absurd hpS h7
        · exact ⟨h6, h7⟩
      have h6 := Finset.card_le_card h5
      have h7 := hA S
      omega
    let F : Finset (Finset V) := Finset.univ.filter (fun S => S.card ≤ (beh h A S).card)
    have hF : F.Nonempty := ⟨∅, by simp [F]⟩
    obtain ⟨S, hSF, hmin⟩ := Finset.exists_min_image F (fun S => (h.β S).ncard) hF
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hSF hmin
    have hSj := hbA S
    obtain ⟨p, hp, hpS⟩ := hbig S (by omega)
    obtain ⟨T, hT, hpT⟩ := tight p hp
    have hTj := hbA T
    obtain ⟨U, I, hUI, hU1, hU2, hIe⟩ := haven_submod h S T (by omega)
    have e1 : beh h A I = beh h A S ∩ beh h A T := by
      ext v; simp only [mem_beh, Finset.mem_inter, hIe, Set.mem_union]; tauto
    have e2 : beh h A S ∪ beh h A T ⊆ beh h A U := by
      intro v; simp only [mem_beh, Finset.mem_union]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, fun h => h2 (hU1 h)⟩
      · exact ⟨h1, fun h => h2 (hU2 h)⟩
    have h1 := hA I
    rw [e1] at h1
    have h2 := Finset.card_le_card e2
    have h3 := Finset.card_union_add_card_inter (beh h A S) (beh h A T)
    have h4 := hmin U (by omega)
    have h5 : h.β U = h.β S := Set.eq_of_subset_of_ncard_le hU1 h4 (Set.toFinite _)
    exact hpT (hU2 (h5 ▸ hpS))

lemma linkage {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (k : ℕ)
    (A : Finset V) (hA : Ind h A) (hAk : A.card = k) (P : Set V) (hk : k ≤ θ)
    (hbig : ∀ S : Finset V, S.card < k → ∃ p ∈ P, p ∈ h.β S) :
    ∃ C : V → Set V, (∀ x ∈ A, x ∈ C x ∧ Conn G (C x) ∧ (∃ z ∈ P, z ∈ C x)) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (C x) (C y) := by
  apply menger
  intro T hT
  by_contra hlt
  push Not at hlt
  set S := bd G P Finset.univ T with hS
  have hSθ : S.card ≤ θ := by omega
  have h1 := hA S
  obtain ⟨a, haA, ha⟩ : ∃ a ∈ A, a ∈ h.β S := by
    by_contra hcon
    push Not at hcon
    have : A ⊆ beh h A S := fun a ha => mem_beh.mpr ⟨ha, hcon a ha⟩
    have := Finset.card_le_card this
    omega
  have h2 : h.β S ⊆ (T : Set V) := by
    refine conn_sub (h.conn S hSθ) _ ha (hT haA) ?_
    intro c hc hcT b _ hcb
    by_contra hbT
    exact h.disj S hSθ c (mem_bd.mpr ⟨hcT, Or.inr ⟨b, Finset.mem_univ _, hbT, hcb⟩⟩) hc
  obtain ⟨p, hp, hpS⟩ := hbig S (by omega)
  exact h.disj S hSθ p (mem_bd.mpr ⟨h2 hpS, Or.inl hp⟩) hpS

lemma grow {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (K : ℕ)
    (hK : 2 * K ≤ θ) (n : ℕ) : ∀ (C : Set V) (l : List V) (u : V), C.ncard ≤ n → Conn G C → u ∈ C →
      (u :: l).Nodup → List.IsChain G.Adj (u :: l) → (∀ v ∈ l, v ∉ C) →
      (∀ S : Finset V, S.card ≤ K → (∃ v ∈ l, v ∈ h.β S) ∨ h.β S ⊆ C) →
      ∃ l' : List V, l'.Nodup ∧ List.IsChain G.Adj l' ∧
        ∀ S : Finset V, S.card ≤ K → ∃ v ∈ l', v ∈ h.β S := by
  classical
  induction n with
  | zero =>
    intro C l u hC _ hu
    have : C = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    simp [this] at hu
  | succ n ih =>
    intro C l u hC hCc hu hnd hch hlC hS
    by_cases hall : ∀ S : Finset V, S.card ≤ K → ∃ v ∈ u :: l, v ∈ h.β S
    · exact ⟨u :: l, hnd, hch, hall⟩
    push Not at hall
    obtain ⟨S0, hS0, hun⟩ := hall
    have sub : ∀ S : Finset V, S.card ≤ K → (∃ v ∈ u :: l, v ∈ h.β S) ∨ h.β S ⊆ C \ {u} := by
      intro S hSc
      by_cases huS : u ∈ h.β S
      · exact Or.inl ⟨u, by simp, huS⟩
      rcases hS S hSc with ⟨v, hv, hvS⟩ | h1
      · exact Or.inl ⟨v, by simp [hv], hvS⟩
      · right
        intro v hv
        refine ⟨h1 hv, fun e => huS ?_⟩
        rw [Set.mem_singleton_iff] at e
        exact e ▸ hv
    have h0 : h.β S0 ⊆ C \ {u} := by
      rcases sub S0 hS0 with ⟨v, hv, hvS⟩ | h1
      · exact absurd hvS (hun v hv)
      · exact h1
    obtain ⟨c, hc⟩ := h.ne S0 (by omega)
    have hcR := h0 hc
    have hC'R : Comp G (C \ {u}) c ⊆ C \ {u} := comp_sub hcR
    obtain ⟨w, hw, hwu⟩ : ∃ w ∈ Comp G (C \ {u}) c, G.Adj w u := by
      by_contra hcon
      push Not at hcon
      have := conn_sub hCc (Comp G (C \ {u}) c) hcR.1 comp_self (by
        intro a _ ha b hb hab
        have hbu : b ≠ u := fun e => hcon a ha (e ▸ hab)
        exact comp_closed hcR ha ⟨hb, hbu⟩ hab)
      exact (hC'R (this hu)).2 rfl
    have hwR := hC'R hw
    refine ih (Comp G (C \ {u}) c) (u :: l) w ?_ comp_conn hw ?_ ?_ ?_ ?_
    · have h1 : (Comp G (C \ {u}) c).ncard ≤ (C \ {u}).ncard :=
        Set.ncard_le_ncard hC'R (Set.toFinite _)
      have h2 := Set.ncard_sdiff_singleton_add_one hu (Set.toFinite _)
      omega
    · rw [List.nodup_cons]
      refine ⟨?_, hnd⟩
      rw [List.mem_cons]
      rintro (e | e)
      · exact hwR.2 e
      · exact hlC w e hwR.1
    · exact List.isChain_cons_cons.mpr ⟨hwu, hch⟩
    · intro v hv hvC
      have := hC'R hvC
      rcases List.mem_cons.mp hv with e | e
      · exact this.2 e
      · exact hlC v e this.1
    · intro S hSc
      rcases sub S hSc with h1 | h1
      · exact Or.inl h1
      right
      have hcc : (S ∪ S0).card ≤ θ := (Finset.card_union_le _ _).trans (by omega)
      obtain ⟨x, hx⟩ := h.ne _ hcc
      have hx1 := h.anti S _ Finset.subset_union_left hcc hx
      have hx2 := h.anti S0 _ Finset.subset_union_right hcc hx
      exact conn_sub_comp hcR (h.conn S (by omega)) h1 hx1
        (conn_sub_comp hcR (h.conn S0 (by omega)) h0 hc comp_self hx2)

lemma list_conn {V : Type*} {G : SimpleGraph V} (l : List V) (hl : List.IsChain G.Adj l) :
    Conn G {v | v ∈ l} := by
  induction l with
  | nil => intro u hu; simp at hu
  | cons a l ih =>
    cases l with
    | nil => simpa using conn_singleton a
    | cons b l =>
      rw [List.isChain_cons_cons] at hl
      have := conn_union_adj (conn_singleton (G := G) a) (ih hl.2) rfl
        (show b ∈ {v | v ∈ b :: l} by simp) hl.1
      have e : {v | v ∈ a :: b :: l} = {a} ∪ {v | v ∈ b :: l} := by
        ext v; simp
      rw [e]; exact this

lemma prefix_split {V : Type*} (Q : List V → Prop) (l : List V) (hn : ¬ Q []) (hl : Q l) :
    ∃ l1 a r, l = l1 ++ a :: r ∧ Q (l1 ++ [a]) ∧ ¬ Q l1 := by
  induction l using List.reverseRecOn with
  | nil => exact absurd hl hn
  | append_singleton l a ih =>
    by_cases h : Q l
    · obtain ⟨l1, b, r, h1, h2, h3⟩ := ih h
      exact ⟨l1, b, r ++ [a], by simp [h1], h2, h3⟩
    · exact ⟨l, a, [], by simp, hl, h⟩

lemma split {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (k : ℕ)
    (hk : 1 ≤ k) (m : ℕ) : ∀ l : List V, m * k ≤ θ → l.Nodup → List.IsChain G.Adj l →
      (∀ S : Finset V, S.card < m * k → ∃ v ∈ l, v ∈ h.β S) →
      ∃ P : ℕ → List V, (∀ i < m, ((P i).Nodup ∧ List.IsChain G.Adj (P i)) ∧ (∀ v ∈ P i, v ∈ l) ∧
        ∀ S : Finset V, S.card < k → ∃ v ∈ P i, v ∈ h.β S) ∧
        ∀ i < m, ∀ j < m, i ≠ j → (P i).Disjoint (P j) := by
  classical
  induction m with
  | zero => intro l _ _ _ _; exact ⟨fun _ => [], by simp, by simp⟩
  | succ m ih =>
    intro l hmk hnd hch hl
    have e : (m + 1) * k = m * k + k := by ring
    rw [e] at hmk hl
    obtain ⟨l1, a, r, rfl, h2, h3⟩ := prefix_split
      (fun l => ∀ S : Finset V, S.card < k → ∃ v ∈ l, v ∈ h.β S) l
      (fun hh => by obtain ⟨v, hv, _⟩ := hh ∅ (by rw [Finset.card_empty]; omega); simp at hv)
      (fun S hS => hl S (by omega))
    push Not at h3
    obtain ⟨S1, hS1, hS1'⟩ := h3
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    obtain ⟨n1, n2, n3⟩ := hnd'
    rw [List.nodup_cons] at n2
    have hch' : List.IsChain G.Adj ((l1 ++ [a]) ++ r) := by simpa using hch
    obtain ⟨P, hP, hPd⟩ := ih r (by omega) n2.2 (List.IsChain.right_of_append hch') (by
      intro S hS
      have hc : (insert a (S ∪ S1)).card ≤ S.card + S1.card + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
      obtain ⟨v, hv, hvS⟩ := hl (insert a (S ∪ S1)) (by omega)
      have v1 := h.anti S (insert a (S ∪ S1)) (by
        intro x hx; simp [hx]) (by omega) hvS
      have v2 := h.anti S1 (insert a (S ∪ S1)) (by
        intro x hx; simp [hx]) (by omega) hvS
      have v3 : v ≠ a := by
        rintro rfl
        exact h.disj _ (by omega) v (Finset.mem_insert_self _ _) hvS
      refine ⟨v, ?_, v1⟩
      rw [List.mem_append, List.mem_cons] at hv
      rcases hv with hv | hv | hv
      · exact absurd v2 (hS1' v hv)
      · exact absurd hv v3
      · exact hv)
    have hd : ∀ i < m, (l1 ++ [a]).Disjoint (P i) := by
      intro i hi v hv hvP
      have hvr := (hP i hi).2.1 v hvP
      simp only [List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | hv
      · exact n3 v hv v (List.mem_cons_of_mem _ hvr) rfl
      · exact n2.1 (hv ▸ hvr)
    refine ⟨fun i => match i with
      | 0 => l1 ++ [a]
      | i + 1 => P i, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        refine ⟨⟨(hnd.sublist (by simp)), List.IsChain.left_of_append hch'⟩, ?_, h2⟩
        intro v hv
        simp only [List.mem_append, List.mem_singleton] at hv
        simp only [List.mem_append, List.mem_cons]; tauto
      | succ i =>
        obtain ⟨p1, p2, p3⟩ := hP i (by omega)
        exact ⟨p1, fun v hv => by simp [p2 v hv], p3⟩
    · intro i hi j hj hij
      cases i with
      | zero => cases j with
        | zero => exact absurd rfl hij
        | succ j => exact hd j (by omega)
      | succ i => cases j with
        | zero => exact (hd i (by omega)).symm
        | succ j => exact hPd i (by omega) j (by omega) (by omega)

lemma big_sets {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (k m : ℕ)
    (hk : 1 ≤ k) (hm : 2 * (m * k) ≤ θ) (hG : Conn G (h.β ∅)) :
      ∃ P : ℕ → List V, (∀ i < m, ((P i).Nodup ∧ List.IsChain G.Adj (P i)) ∧
        ∀ S : Finset V, S.card < k → ∃ v ∈ P i, v ∈ h.β S) ∧
        ∀ i < m, ∀ j < m, i ≠ j → (P i).Disjoint (P j) := by
  obtain ⟨u, hu⟩ := h.ne ∅ (by simp)
  obtain ⟨l, h1, h2, h3⟩ := grow h (m * k) hm _ (h.β ∅) [] u le_rfl hG hu (by simp) (by simp)
    (by simp) (fun S hS => Or.inr (h.anti ∅ S (by simp) (by omega)))
  obtain ⟨P, hP, hd⟩ := split h k hk m l (by omega) h1 h2 (fun S hS => h3 S (by omega))
  exact ⟨P, fun i hi => ⟨(hP i hi).1, (hP i hi).2.2⟩, hd⟩

end ChenPrescribedParityMarker
