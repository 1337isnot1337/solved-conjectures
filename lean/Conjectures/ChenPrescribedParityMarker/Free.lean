/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see ChenPrescribedParityMarker/LICENSE.

Ported from integrations/mission-proofs/live/chen-parity-free-exact-one-marker.lean in this
repository (proof by Jaaaayden, written in an automated proving harness).  Changes: split into modules, narrow
imports and a new namespace.
-/
import Conjectures.ChenPrescribedParityMarker.Minor

/-!
# The parity-free packing and covering theorem
-/

namespace ChenPrescribedParityMarker

def Pack {V ι : Type} (G : SimpleGraph V) (e : ι × Bool ↪ V) (I : Finset ι) : Prop :=
  ∃ C : ι → Set V, (∀ i ∈ I, Conn G (C i) ∧ e (i, false) ∈ C i ∧ e (i, true) ∈ C i) ∧
    ∀ v, ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, v ∈ C a → v ∈ C b → v ∈ C c → a = b ∨ a = c ∨ b = c

def ends {V ι : Type} (e : ι × Bool ↪ V) (I : Finset ι) : Finset V :=
  (I ×ˢ (Finset.univ : Finset Bool)).map e

lemma mem_ends {V ι : Type} {e : ι × Bool ↪ V} {I : Finset ι} {v : V} :
    v ∈ ends e I ↔ ∃ i ∈ I, ∃ b, e (i, b) = v := by
  unfold ends
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨i, b⟩, h, rfl⟩
    exact ⟨i, (Finset.mem_product.mp h).1, b, rfl⟩
  · rintro ⟨i, hi, b, rfl⟩
    exact ⟨(i, b), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩

lemma card_ends {V ι : Type} (e : ι × Bool ↪ V) (I : Finset ι) : (ends e I).card = 2 * I.card := by
  unfold ends
  rw [Finset.card_map, Finset.card_product]
  simp [mul_comm]

lemma proj_conn {V : Type*} {G : SimpleGraph V} {K : Set (V × Bool)} (hK : Conn (Hg G) K) :
    Conn G (Prod.fst '' K) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have p := hK u hu v hv
  clear hv
  induction p with
  | refl => exact .refl
  | tail _ h ih =>
    rcases h.1 with h1 | ⟨h1, _⟩
    · exact ih.tail ⟨h1, ⟨_, h.2.1, rfl⟩, ⟨_, h.2.2, rfl⟩⟩
    · rw [← h1]; exact ih

lemma bool3 : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide

set_option maxHeartbeats 1000000 in
lemma route_ind (t : ℕ) : ∃ θ0 : ℕ, ∀ (V ι : Type) [Fintype V] (G : SimpleGraph V) (θ : ℕ)
    (h : Haven G θ) (e : ι × Bool ↪ V) (I : Finset ι), θ0 ≤ θ → I.card = t → Ind h (ends e I) →
    Pack G e I := by
  classical
  obtain ⟨θ0, hθ0⟩ := model ((2 * t + 1) * (2 * t + 1) + 2 * t + 4 * t + 1) (2 * t + 1) (by omega)
  set M := (2 * t + 1) * (2 * t + 1) + 2 * t + 4 * t + 1 with hM
  refine ⟨θ0 + 2 * t, fun V ι _ G θ h e I hθ hI hInd => ?_⟩
  obtain ⟨D, Dc, Dd, Da, Dn, Dctl⟩ := hθ0 V G θ h (by omega)
  have hEc : (ends e I).card = 2 * t := by rw [card_ends, hI]
  let ii : V ↪ V × Bool := ⟨fun v => (v, false), fun a b h => (Prod.ext_iff.mp h).1⟩
  let ij : V ↪ V × Bool := ⟨fun v => (v, true), fun a b h => (Prod.ext_iff.mp h).1⟩
  let X := (ends e I).map ii
  have hXc : X.card = 2 * t := by rw [Finset.card_map, hEc]
  have hXm : ∀ v ∈ ends e I, (v, false) ∈ X := fun v hv => Finset.mem_map.mpr ⟨v, hv, rfl⟩
  let J0 := (Finset.range M).filter (fun j => ¬ ∃ x ∈ X, x ∈ D j)
  have memJ : ∀ j ∈ J0, j < M ∧ ∀ x ∈ X, x ∉ D j := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
    exact ⟨Finset.mem_range.mp h1, fun x hx hxD => h2 ⟨x, hx, hxD⟩⟩
  have hJc : (2 * t + 1) * (2 * t + 1) ≤ J0.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range M)
      (fun j => ∃ x ∈ X, x ∈ D j)
    have h2 : ((Finset.range M).filter (fun j => ∃ x ∈ X, x ∈ D j)).card ≤ X.card := by
      apply card_hit X D
      · intro i hi j hj
        exact Dd i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j
          (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      · intro j hj; exact (Finset.mem_filter.mp hj).2
    rw [Finset.card_range] at h1
    have h3 : ((Finset.range M).filter (fun j => ¬ ∃ x ∈ X, x ∈ D j)).card = J0.card := rfl
    omega
  obtain ⟨C, hC, hCd⟩ := rooted (Hg G) X D J0 (fun j hj => Dn j (memJ j hj).1)
    (fun j hj => Dc j (memJ j hj).1) (fun i hi j hj => Dd i (memJ i hi).1 j (memJ j hj).1)
    (fun i hi j hj => Da i (memJ i hi).1 j (memJ j hj).1) (fun x hx j hj => (memJ j hj).2 x hx)
    (by
      intro A hXA hAc j hj
      rw [hXc] at hAc
      set SH := bd (Hg G) ∅ Finset.univ A with hSH
      have nb : ∀ p ∈ A, p ∉ SH → ∀ q, (Hg G).Adj p q → q ∈ A := by
        intro p hp hpS q hpq
        by_contra hq
        exact hpS (mem_bd.mpr ⟨hp, Or.inr ⟨q, Finset.mem_univ _, hq, hpq⟩⟩)
      let S : Finset V := Finset.univ.filter (fun v => (v, false) ∈ SH ∧ (v, true) ∈ SH)
      let Xb := (ends e I).filter (fun v => (v, false) ∈ SH)
      have hsum : Xb.card + S.card ≤ SH.card := by
        have h1 : Disjoint (Xb.map ii) (S.map ij) := by
          rw [Finset.disjoint_left]
          intro p hp hp'
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
          obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hp'
          have := (Prod.ext_iff.mp hb).2
          simp [ii, ij] at this
        rw [← Finset.card_map ii, ← Finset.card_map (s := S) ij, ← Finset.card_union_of_disjoint h1]
        apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
          exact (Finset.mem_filter.mp ha).2
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
          exact (Finset.mem_filter.mp ha).2.2
      have hbeh := hInd S
      obtain ⟨x, hx, hxS, hxβ⟩ : ∃ x ∈ ends e I, (x, false) ∉ SH ∧ x ∈ h.β S := by
        by_contra hcon
        push Not at hcon
        have : ends e I ⊆ Xb ∪ beh h (ends e I) S := by
          intro x hx
          by_cases hxS : (x, false) ∈ SH
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxS⟩)
          · exact Finset.mem_union_right _ (mem_beh.mpr ⟨hx, hcon x hx hxS⟩)
        have h1 := Finset.card_le_card this
        have h2 := Finset.card_union_le Xb (beh h (ends e I) S)
        omega
      have hSθ : S.card ≤ θ := by omega
      have hT : h.β S ⊆ {v | ∀ b, (v, b) ∉ SH → (v, b) ∈ A} := by
        have hxA : (x, false) ∈ A := hXA (hXm x hx)
        refine conn_sub (h.conn S hSθ) _ hxβ ?_ ?_
        · intro b hb
          cases b with
          | false => exact hxA
          | true => exact nb _ hxA hxS _ (Or.inr ⟨rfl, by simp⟩)
        · intro v hv hvT v' _ hvv' b _
          have hvS := h.disj S hSθ v
          have : ∃ b0, (v, b0) ∉ SH := by
            by_contra hcon
            push Not at hcon
            exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon false, hcon true⟩) hv
          obtain ⟨b0, hb0⟩ := this
          exact nb _ (hvT b0 hb0) hb0 _ (Or.inl hvv')
      -- find a clean index
      obtain ⟨i, hiM, hicl, v, hvβ, hvD⟩ : ∃ i < M, (∀ x ∈ SH, x ∉ D i) ∧
          ∃ v ∈ h.β S, (v, false) ∈ D i := by
        by_contra hcon
        push Not at hcon
        let T1 := (Finset.range M).filter (fun i => ∃ x ∈ SH, x ∈ D i)
        let T2 := (Finset.range M).filter (fun i => ¬ ∃ v ∈ h.β S, (v, false) ∈ D i)
        have c1 : T1.card ≤ SH.card := by
          apply card_hit SH D
          · intro i hi j hj
            exact Dd i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j
              (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
          · intro j hj; exact (Finset.mem_filter.mp hj).2
        have c2 : T2.card ≤ S.card := Dctl S (by omega) T2 (fun i hi =>
          ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
        have c3 : Finset.range M ⊆ T1 ∪ T2 := by
          intro i hi
          by_cases hh : ∃ x ∈ SH, x ∈ D i
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hh⟩)
          · push Not at hh
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, ?_⟩)
            rintro ⟨v, hv, hvD⟩
            exact hcon i (Finset.mem_range.mp hi) hh v hv hvD
        have c4 := Finset.card_le_card c3
        have c5 := Finset.card_union_le T1 T2
        rw [Finset.card_range] at c4
        omega
      have hvA : (v, false) ∈ A := hT hvβ false (fun hbad => hicl _ hbad hvD)
      have hDA : D i ⊆ (A : Set (V × Bool)) := by
        refine conn_sub (Dc i hiM) _ hvD hvA ?_
        intro a ha haA b _ hab
        exact nb a haA (fun hbad => hicl a hbad ha) b hab
      by_cases hij : i = j
      · subst hij; exact ⟨_, hvD, hvA⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := Da i hiM j (memJ j hj).1 hij
        exact ⟨b, hb, nb a (hDA ha) (fun hbad => hicl a hbad ha) b hab⟩)
    (by rw [hXc]; exact hJc)
  have hX' : ∀ i ∈ I, ∀ b, (e (i, b), false) ∈ X := fun i hi b =>
    hXm _ (mem_ends.mpr ⟨i, hi, b, rfl⟩)
  have hCu : ∀ i ∈ I, ∀ j ∈ I, ∀ b b', ∀ p, p ∈ C (e (i, b), false) → p ∈ C (e (j, b'), false) →
      i = j := by
    intro i hi j hj b b' p hp hp'
    by_contra hne
    refine Set.disjoint_left.mp (hCd _ (hX' i hi b) _ (hX' j hj b') ?_) hp hp'
    intro h1
    have := e.injective (Prod.ext_iff.mp h1).1
    exact hne (Prod.ext_iff.mp this).1
  refine ⟨fun i => Prod.fst '' (C (e (i, false), false) ∪ C (e (i, true), false)), ?_, ?_⟩
  · intro i hi
    obtain ⟨a1, a2, j, hj, a3⟩ := hC _ (hX' i hi false)
    obtain ⟨b1, b2, j', hj', b3⟩ := hC _ (hX' i hi true)
    refine ⟨proj_conn ?_, ⟨_, Or.inl a1, rfl⟩, ⟨_, Or.inr b1, rfl⟩⟩
    by_cases hjj : j = j'
    · subst hjj
      obtain ⟨p, hp⟩ := Dn j (memJ j hj).1
      exact conn_union a2 b2 (a3 hp) (b3 hp)
    · obtain ⟨a, ha, b, hb, hab⟩ := Da j (memJ j hj).1 j' (memJ j' hj').1 hjj
      exact conn_union_adj a2 b2 (a3 ha) (b3 hb) hab
  · have key : ∀ i, ∀ v ∈ Prod.fst '' (C (e (i, false), false) ∪ C (e (i, true), false)),
        ∃ β b, (v, β) ∈ C (e (i, b), false) := by
      rintro i _ ⟨⟨v, β⟩, hv | hv, rfl⟩
      · exact ⟨β, false, hv⟩
      · exact ⟨β, true, hv⟩
    intro v a ha b hb c hc hva hvb hvc
    obtain ⟨β1, s1, h1⟩ := key a v hva
    obtain ⟨β2, s2, h2⟩ := key b v hvb
    obtain ⟨β3, s3, h3⟩ := key c v hvc
    by_cases h12 : β1 = β2
    · subst h12; exact Or.inl (hCu a ha b hb _ _ _ h1 h2)
    by_cases h13 : β1 = β3
    · subst h13; exact Or.inr (Or.inl (hCu a ha c hc _ _ _ h1 h3))
    have h23 : β2 = β3 := bool3 β1 β2 β3 h12 h13
    subst h23; exact Or.inr (Or.inr (hCu b hb c hc _ _ _ h2 h3))

lemma sunflower_fin {V ι : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (θ : ℕ)
    (h : Haven G θ) (e : ι × Bool ↪ V) (w t : ℕ) (hw : w + 1 ≤ θ) (S0 : Finset V)
    (hS0 : S0.card = w) (hsat : ∀ s ∈ S0, ∃ b ∈ h.β S0, G.Adj b s) (F : Finset (Finset V))
    (hF : ∀ U ∈ F, U.card ≤ w + 1 ∧ h.β U ⊆ h.β S0 ∧ ∃ i, (e (i, false) ∈ h.β S0 ∧ e (i, true) ∈ h.β S0) ∧
      e (i, false) ∉ h.β U ∧ e (i, true) ∉ h.β U)
    (hFd : ∀ U ∈ F, ∀ U' ∈ F, U ≠ U' → h.β U ∪ h.β U' = h.β S0) (hFc : t + w ≤ F.card) :
    ∃ I : Finset ι, I.card = t ∧ Pack G e I := by
  classical
  have hS0θ : S0.card ≤ θ := by omega
  have hbad : (F.filter (fun U => ¬ S0 ⊆ U)).card ≤ S0.card := by
    apply card_hit S0 (fun U : Finset V => {s | s ∈ S0 ∧ s ∉ U})
    · intro U hU U' hU' hne
      have hU := (Finset.mem_filter.mp hU).1
      have hU' := (Finset.mem_filter.mp hU').1
      rw [Set.disjoint_left]
      rintro s ⟨hs, hsU⟩ ⟨_, hsU'⟩
      obtain ⟨b, hb, hbs⟩ := hsat s hs
      have hsn := h.disj S0 hS0θ s hs
      rw [← hFd U hU U' hU' hne] at hb
      rcases hb with hb | hb
      · exact hsn ((hF U hU).2.1 (h.closed U ((hF U hU).1.trans hw) b hb s hsU hbs))
      · exact hsn ((hF U' hU').2.1 (h.closed U' ((hF U' hU').1.trans hw) b hb s hsU' hbs))
    · intro U hU
      have := (Finset.mem_filter.mp hU).2
      rw [Finset.not_subset] at this
      obtain ⟨s, hs, hsU⟩ := this
      exact ⟨s, hs, hs, hsU⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun U => S0 ⊆ U)
  obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq
    (show t ≤ (F.filter (fun U => S0 ⊆ U)).card by omega)
  have hQF : ∀ U ∈ Q, U ∈ F ∧ S0 ⊆ U := fun U hU => Finset.mem_filter.mp (hQ hU)
  by_cases hQ0 : Q = ∅
  · subst hQ0
    refine ⟨∅, by simpa using hQc, fun _ => ∅, by simp, by simp⟩
  obtain ⟨U0, hU0⟩ := Finset.nonempty_iff_ne_empty.mpr hQ0
  obtain ⟨_, _, i0, _⟩ := hF U0 (hQF U0 hU0).1
  have : Nonempty ι := ⟨i0⟩
  have hF' : ∀ U ∈ Q, ∃ i, (e (i, false) ∈ h.β S0 ∧ e (i, true) ∈ h.β S0) ∧
      e (i, false) ∉ h.β U ∧ e (i, true) ∉ h.β U := fun U hU => (hF U (hQF U hU).1).2.2
  choose! g hg using hF'
  let E : Finset V → Set V := fun U => {v | v ∈ h.β S0 ∧ v ∉ h.β U}
  have hEd : ∀ U ∈ Q, ∀ U' ∈ Q, ∀ v, v ∈ E U → v ∈ E U' → U = U' := by
    intro U hU U' hU' v hv hv'
    by_contra hne
    have h1 := hv.1
    rw [← hFd U (hQF U hU).1 U' (hQF U' hU').1 hne] at h1
    rcases h1 with h1 | h1
    · exact hv.2 h1
    · exact hv'.2 h1
  have reach : ∀ U ∈ Q, ∀ z ∈ E U, ∃ c ∈ Comp G (E U) z, c ∈ U \ S0 := by
    intro U hU z hz
    by_contra hcon
    push Not at hcon
    have hUθ : U.card ≤ θ := (hF U (hQF U hU).1).1.trans hw
    have hsub : h.β S0 ⊆ Comp G (E U) z := by
      refine conn_sub (h.conn S0 hS0θ) _ hz.1 comp_self ?_
      intro a ha haC b hb hab
      by_cases hbU : b ∈ h.β U
      · exfalso
        have haE := comp_sub hz haC
        have haU : a ∈ U := by
          by_contra haU
          exact haE.2 (h.closed U hUθ b hbU a haU hab.symm)
        exact hcon a haC (Finset.mem_sdiff.mpr ⟨haU, fun h' => h.disj S0 hS0θ a h' ha⟩)
      · exact comp_closed hz haC ⟨hb, hbU⟩ hab
    obtain ⟨v, hv⟩ := h.ne U hUθ
    exact (comp_sub hz (hsub ((hF U (hQF U hU).1).2.1 hv))).2 hv
  let K : Finset V → Set V := fun U => Comp G (E U) (e (g U, false)) ∪ Comp G (E U) (e (g U, true))
  have hg1 : ∀ U ∈ Q, e (g U, false) ∈ E U := fun U hU => ⟨(hg U hU).1.1, (hg U hU).2.1⟩
  have hg2 : ∀ U ∈ Q, e (g U, true) ∈ E U := fun U hU => ⟨(hg U hU).1.2, (hg U hU).2.2⟩
  have hKE : ∀ U ∈ Q, K U ⊆ E U := fun U hU =>
    Set.union_subset (comp_sub (hg1 U hU)) (comp_sub (hg2 U hU))
  have hKc : ∀ U ∈ Q, Conn G (K U) := by
    intro U hU
    obtain ⟨c, hc, hcU⟩ := reach U hU _ (hg1 U hU)
    obtain ⟨c', hc', hcU'⟩ := reach U hU _ (hg2 U hU)
    have hone : (U \ S0).card ≤ 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (hQF U hU).2
      have h2 := (hF U (hQF U hU).1).1
      omega
    have : c = c' := Finset.card_le_one.mp hone c hcU c' hcU'
    subst this
    exact conn_union comp_conn comp_conn hc hc'
  have ginj : ∀ U ∈ Q, ∀ U' ∈ Q, g U = g U' → U = U' := by
    intro U hU U' hU' hgg
    exact hEd U hU U' hU' _ (hg1 U hU) (hgg ▸ hg1 U' hU')
  have hCe : ∀ U ∈ Q, {v | ∃ U' ∈ Q, g U' = g U ∧ v ∈ K U'} = K U := by
    intro U hU
    ext v
    constructor
    · rintro ⟨U', hU', hgg, hv⟩
      rw [ginj U hU U' hU' hgg.symm]; exact hv
    · intro hv; exact ⟨U, hU, rfl, hv⟩
  refine ⟨Q.image g, ?_, fun i => {v | ∃ U' ∈ Q, g U' = i ∧ v ∈ K U'}, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, hQc]
    intro U hU U' hU' hgg; exact ginj U hU U' hU' hgg
  · intro i hi
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hi
    simp only [hCe U hU]
    exact ⟨hKc U hU, Or.inl comp_self, Or.inr comp_self⟩
  · rintro v a _ b _ c _ ⟨U, hU, rfl, hv⟩ ⟨U', hU', rfl, hv'⟩ _
    left
    rw [hEd U hU U' hU' v (hKE U hU hv) (hKE U' hU' hv')]

set_option maxHeartbeats 1000000 in
lemma sunflower {V ι : Type} [Fintype V] [Fintype ι] (G : SimpleGraph V) (θ t : ℕ)
    (h : Haven G θ) (e : ι × Bool ↪ V) (hθ : 2 * t + (3 * t) * (2 * t + 1) + 4 * t + 4 ≤ θ)
    (hdem : ∀ S : Finset V, S.card ≤ θ → ∃ i, e (i, false) ∈ h.β S ∧ e (i, true) ∈ h.β S)
    (hno : ¬ ∃ I : Finset ι, I.card = t ∧ Ind h (ends e I)) :
    ∃ I : Finset ι, I.card = t ∧ Pack G e I := by
  classical
  have mono : ∀ A B : Finset V, A ⊆ B → Ind h B → Ind h A := by
    intro A B hAB hB S
    refine (Finset.card_le_card ?_).trans (hB S)
    intro v hv
    exact mem_beh.mpr ⟨hAB (mem_beh.mp hv).1, (mem_beh.mp hv).2⟩
  have hends : ∀ I J : Finset ι, I ⊆ J → ends e I ⊆ ends e J := by
    intro I J hIJ v hv
    obtain ⟨i, hi, b, hb⟩ := mem_ends.mp hv
    exact mem_ends.mpr ⟨i, hIJ hi, b, hb⟩
  -- maximal family
  let FI : Finset (Finset ι) := Finset.univ.filter (fun I => Ind h (ends e I))
  obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image FI Finset.card ⟨∅, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S => ?_⟩
    simp [ends, beh]⟩
  have hInd : Ind h (ends e I) := (Finset.mem_filter.mp hIF).2
  have hIt : I.card < t := by
    by_contra hge
    push Not at hge
    obtain ⟨I', hI', hc⟩ := Finset.exists_subset_card_eq hge
    exact hno ⟨I', hc, mono _ _ (hends _ _ hI') hInd⟩
  set W := ends e I with hW
  obtain ⟨w, hw⟩ : ∃ w, w = W.card := ⟨_, rfl⟩
  have hw2 : w = 2 * I.card := by rw [hw, hW, card_ends]
  have hwt : w ≤ 2 * t := by omega
  have hfull : ∀ S : Finset V, (∀ v ∈ W, v ∉ h.β S) → w ≤ S.card := by
    intro S hS
    refine le_trans ?_ (hInd S)
    rw [hw]
    exact Finset.card_le_card (fun v hv => mem_beh.mpr ⟨hv, hS v hv⟩)
  let FS : Finset (Finset V) := Finset.univ.filter (fun S => S.card ≤ w ∧ ∀ v ∈ W, v ∉ h.β S)
  obtain ⟨S1, hS1F, hS1min⟩ := Finset.exists_min_image FS (fun S => (h.β S).ncard) ⟨W, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, fun v hv => h.disj W (by omega) v hv⟩⟩
  obtain ⟨_, hS1c, hS1W⟩ := Finset.mem_filter.mp hS1F
  -- saturate
  let S0 : Finset V := Finset.univ.filter (fun v => v ∉ h.β S1 ∧ ∃ b ∈ h.β S1, G.Adj b v)
  have hS01 : S0 ⊆ S1 := by
    intro v hv
    obtain ⟨_, h1, b, hb, hbv⟩ := Finset.mem_filter.mp hv
    by_contra hvS
    exact h1 (h.closed S1 (by omega) b hb v hvS hbv)
  have hS0c' := Finset.card_le_card hS01
  have hβ : h.β S0 = h.β S1 := by
    obtain ⟨c, hc⟩ := h.ne S1 (by omega)
    refine haven_eq h _ (h.conn S1 (by omega)) S0 (by omega) ?_ hc (h.anti _ _ hS01 (by omega) hc)
    intro v; simp [S0]
  have hS0W : ∀ v ∈ W, v ∉ h.β S0 := by rw [hβ]; exact hS1W
  have hS0c : S0.card = w := le_antisymm (by omega) (hfull S0 hS0W)
  have hsat : ∀ s ∈ S0, ∃ b ∈ h.β S0, G.Adj b s := by
    intro s hs; rw [hβ]; exact (Finset.mem_filter.mp hs).2.2
  have hmin : ∀ S : Finset V, S.card ≤ w → h.β S ⊆ h.β S0 → h.β S = h.β S0 := by
    intro S hSc hSs
    apply Set.eq_of_subset_of_ncard_le hSs _ (Set.toFinite _)
    rw [hβ]
    exact hS1min S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSc, fun v hv hvS =>
      hS0W v hv (hSs hvS)⟩)
  let PU : Finset V → Prop := fun U => U.card ≤ w + 1 ∧ h.β U ⊆ h.β S0 ∧ h.β U ≠ h.β S0
  have live : ∀ i, e (i, false) ∈ h.β S0 → e (i, true) ∈ h.β S0 →
      ∃ U, PU U ∧ e (i, false) ∉ h.β U ∧ e (i, true) ∉ h.β U := by
    intro i hx hy
    have hiI : i ∉ I := fun hi => hS0W _ (mem_ends.mpr ⟨i, hi, false, rfl⟩) hx
    have hnI : ¬ Ind h (ends e (insert i I)) := by
      intro hbad
      have := hImax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
      rw [Finset.card_insert_of_notMem hiI] at this
      omega
    unfold Ind at hnI
    push Not at hnI
    obtain ⟨S', hS'⟩ := hnI
    have memI : ∀ v, v ∈ ends e (insert i I) → v = e (i, false) ∨ v = e (i, true) ∨ v ∈ W := by
      intro v hv
      obtain ⟨j, hj, b, rfl⟩ := mem_ends.mp hv
      rcases Finset.mem_insert.mp hj with rfl | hj
      · cases b <;> simp
      · exact Or.inr (Or.inr (mem_ends.mpr ⟨j, hj, b, rfl⟩))
    have hS'c : S'.card ≤ w + 1 := by
      have h1 : (beh h (ends e (insert i I)) S').card ≤ (ends e (insert i I)).card :=
        Finset.card_le_card (fun v hv => (mem_beh.mp hv).1)
      rw [card_ends, Finset.card_insert_of_notMem hiI] at h1
      omega
    obtain ⟨U, J, hUJ, hU0, hU', hJ⟩ := haven_submod h S0 S' (by omega)
    have hJc : (beh h W S').card ≤ J.card := by
      refine le_trans (Finset.card_le_card ?_) (hInd J)
      intro v hv
      obtain ⟨h1, h2⟩ := mem_beh.mp hv
      refine mem_beh.mpr ⟨h1, ?_⟩
      rw [hJ]
      rintro (h3 | h3)
      · exact hS0W v h1 h3
      · exact h2 h3
    -- helper for one end only
    have one : ∀ z, z ∈ h.β S0 → z ∉ h.β S' →
        (∀ v ∈ beh h (ends e (insert i I)) S', v = z ∨ v ∈ beh h W S') → False := by
      intro z hz hzS hall
      have h1 : (beh h (ends e (insert i I)) S') ⊆ insert z (beh h W S') := by
        intro v hv; exact Finset.mem_insert.mpr (hall v hv)
      have h2 := Finset.card_le_card h1
      have h3 := Finset.card_insert_le z (beh h W S')
      have h4 := hmin U (by omega) hU0
      exact hzS (hU' (h4 ▸ hz))
    by_cases hxS : e (i, false) ∈ h.β S'
    · exfalso
      by_cases hyS : e (i, true) ∈ h.β S'
      · have h1 : (beh h (ends e (insert i I)) S') ⊆ beh h W S' := by
          intro v hv
          obtain ⟨h1, h2⟩ := mem_beh.mp hv
          rcases memI v h1 with rfl | rfl | h3
          · exact absurd hxS h2
          · exact absurd hyS h2
          · exact mem_beh.mpr ⟨h3, h2⟩
        have h2 := Finset.card_le_card h1
        have h3 := hInd S'
        omega
      · refine one _ hy hyS ?_
        intro v hv
        obtain ⟨h1, h2⟩ := mem_beh.mp hv
        rcases memI v h1 with rfl | rfl | h3
        · exact absurd hxS h2
        · exact Or.inl rfl
        · exact Or.inr (mem_beh.mpr ⟨h3, h2⟩)
    · by_cases hyS : e (i, true) ∈ h.β S'
      · exfalso
        refine one _ hx hxS ?_
        intro v hv
        obtain ⟨h1, h2⟩ := mem_beh.mp hv
        rcases memI v h1 with rfl | rfl | h3
        · exact Or.inl rfl
        · exact absurd hyS h2
        · exact Or.inr (mem_beh.mpr ⟨h3, h2⟩)
      · refine ⟨U, ⟨?_, hU0, fun hbad => hxS (hU' (hbad ▸ hx))⟩, fun hb => hxS (hU' hb),
          fun hb => hyS (hU' hb)⟩
        have h1 : (beh h (ends e (insert i I)) S') ⊆
            insert (e (i, false)) (insert (e (i, true)) (beh h W S')) := by
          intro v hv
          obtain ⟨h1, h2⟩ := mem_beh.mp hv
          rcases memI v h1 with rfl | rfl | h3
          · simp
          · simp
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_beh.mpr ⟨h3, h2⟩))
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_insert_le (e (i, false)) (insert (e (i, true)) (beh h W S'))
        have h4 := Finset.card_insert_le (e (i, true)) (beh h W S')
        omega
  let MU : Finset V → Prop := fun U => PU U ∧ ∀ U', PU U' → h.β U' ⊆ h.β U → h.β U' = h.β U
  have minex : ∀ U, PU U → ∃ M, MU M ∧ h.β M ⊆ h.β U := by
    intro U hU
    obtain ⟨M, hM, hMm⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun U' => PU U' ∧ h.β U' ⊆ h.β U)) (fun S => (h.β S).ncard)
      ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU, subset_rfl⟩⟩
    obtain ⟨_, hM1, hM2⟩ := Finset.mem_filter.mp hM
    refine ⟨M, ⟨hM1, fun U' hU' hs => ?_⟩, hM2⟩
    exact Set.eq_of_subset_of_ncard_le hs (hMm U' (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hU', hs.trans hM2⟩)) (Set.toFinite _)
  have cover : ∀ U U', MU U → MU U' → h.β U ≠ h.β U' → h.β U ∪ h.β U' = h.β S0 := by
    intro U U' hU hU' hne
    have c1 := hU.1.1
    have c2 := hU'.1.1
    obtain ⟨A, J, hAJ, hA1, hA2, hJ⟩ := haven_submod h U U' (by omega)
    have hAc : w + 2 ≤ A.card := by
      by_contra hlt
      have hPA : PU A := by
        refine ⟨by omega, hA1.trans hU.1.2.1, fun hbad => hU.1.2.2 ?_⟩
        exact Set.Subset.antisymm hU.1.2.1 (hbad ▸ hA1)
      exact hne ((hU.2 A hPA hA1).symm.trans (hU'.2 A hPA hA2))
    rw [← hJ]
    exact hmin J (by omega) (hJ ▸ Set.union_subset hU.1.2.1 hU'.1.2.1)
  let Good : Finset (Finset V) → Prop := fun F =>
    (∀ U ∈ F, MU U ∧ ∃ i, (e (i, false) ∈ h.β S0 ∧ e (i, true) ∈ h.β S0) ∧
      e (i, false) ∉ h.β U ∧ e (i, true) ∉ h.β U) ∧
    ∀ U ∈ F, ∀ U' ∈ F, U ≠ U' → h.β U ≠ h.β U'
  obtain ⟨F, hFF, hFmax⟩ := Finset.exists_max_image (Finset.univ.filter Good) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Good]⟩⟩
  have hF : Good F := (Finset.mem_filter.mp hFF).2
  by_cases hbig : t + w ≤ F.card
  · exact sunflower_fin G θ h e w t (by omega) S0 hS0c hsat F
      (fun U hU => ⟨(hF.1 U hU).1.1.1, (hF.1 U hU).1.1.2.1, (hF.1 U hU).2⟩)
      (fun U hU U' hU' hne => cover U U' (hF.1 U hU).1 (hF.1 U' hU').1 (hF.2 U hU U' hU' hne)) hbig
  exfalso
  let S := S0 ∪ F.biUnion id
  have hSc : S.card ≤ θ := by
    have h1 : (F.biUnion id).card ≤ F.card * (w + 1) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun U hU => (hF.1 U hU).1.1.1)
    have h2 : F.card * (w + 1) ≤ (3 * t) * (2 * t + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 := Finset.card_union_le S0 (F.biUnion id)
    have h4 : S.card = (S0 ∪ F.biUnion id).card := rfl
    omega
  obtain ⟨i, hx, hy⟩ := hdem S hSc
  have hSS0 := h.anti S0 S Finset.subset_union_left hSc
  obtain ⟨U, hU, hxU, hyU⟩ := live i (hSS0 hx) (hSS0 hy)
  obtain ⟨M, hM, hMU⟩ := minex U hU
  by_cases hex : ∃ M' ∈ F, h.β M' = h.β M
  · obtain ⟨M', hM', hMM⟩ := hex
    have h1 : M' ⊆ S := by
      intro v hv
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨M', hM', hv⟩)
    exact hxU (hMU (hMM ▸ h.anti M' S h1 hSc hx))
  · push Not at hex
    have hMF : M ∉ F := fun hh => hex M hh rfl
    have hgood : Good (insert M F) := by
      constructor
      · intro U1 hU1
        rcases Finset.mem_insert.mp hU1 with rfl | hU1
        · exact ⟨hM, i, ⟨hSS0 hx, hSS0 hy⟩, fun hb => hxU (hMU hb), fun hb => hyU (hMU hb)⟩
        · exact hF.1 U1 hU1
      · intro U1 hU1 U2 hU2 hne
        rcases Finset.mem_insert.mp hU1 with h1 | h1
        · rcases Finset.mem_insert.mp hU2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · rw [h1]; exact (hex U2 h2).symm
        · rcases Finset.mem_insert.mp hU2 with h2 | h2
          · rw [h2]; exact hex U1 h1
          · exact hF.2 U1 h1 U2 h2 hne
    have := hFmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
    rw [Finset.card_insert_of_notMem hMF] at this
    omega

def Restr {V : Type} (G : SimpleGraph V) (R : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ R ∧ b ∈ R
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

lemma restr_conn {V : Type} {G : SimpleGraph V} {R K : Set V} (hK : Conn (Restr G R) K) :
    Conn G K := by
  intro u hu v hv
  have p := hK u hu v hv
  clear hv
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h.1.1, h.2⟩

lemma restr_sub {V : Type} {G : SimpleGraph V} {R K : Set V} (hK : Conn (Restr G R) K)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) : K ⊆ R := by
  have hxR : x ∈ R := by
    rcases Relation.ReflTransGen.cases_head (hK x hx y hy) with h | ⟨c, h, _⟩
    · exact absurd h hxy
    · exact h.1.2.1
  exact conn_sub hK R hx hxR (fun _ _ _ _ _ hab => hab.2.2)

lemma conn_restr {V : Type} {G : SimpleGraph V} {R K : Set V} (hK : Conn G K) (hKR : K ⊆ R) :
    Conn (Restr G R) K := by
  intro u hu v hv
  have p := hK u hu v hv
  clear hv
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨⟨h.1, hKR h.2.1, hKR h.2.2⟩, h.2⟩

lemma add_pack {V ι : Type} {G : SimpleGraph V} {R : Set V} {e : ι × Bool ↪ V} {I : Finset ι}
    (hP : Pack (Restr G R) e I) (j : ι) (K : Set V) (hK : Conn G K) (h1 : e (j, false) ∈ K)
    (h2 : e (j, true) ∈ K) (hd : Disjoint K R) :
    ∃ I' : Finset ι, I'.card = I.card + 1 ∧ Pack G e I' := by
  classical
  obtain ⟨C, hC, hC3⟩ := hP
  have hCR : ∀ i ∈ I, C i ⊆ R := by
    intro i hi
    obtain ⟨c1, c2, c3⟩ := hC i hi
    refine restr_sub c1 c2 c3 (fun h => ?_)
    have := (Prod.ext_iff.mp (e.injective h)).2
    simp at this
  have hjI : j ∉ I := fun hj =>
    Set.disjoint_left.mp hd h1 (hCR j hj (hC j hj).2.1)
  have hne : ∀ i ∈ I, i ≠ j := fun i hi h => hjI (h ▸ hi)
  let C' : ι → Set V := fun i => if i = j then K else C i
  have cj : C' j = K := by simp [C']
  have ci : ∀ i ∈ I, C' i = C i := fun i hi => by simp [C', hne i hi]
  refine ⟨insert j I, Finset.card_insert_of_notMem hjI, C', ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [cj]; exact ⟨hK, h1, h2⟩
    · rw [ci i hi]
      exact ⟨restr_conn (hC i hi).1, (hC i hi).2⟩
  · intro v a ha b hb c hc hva hvb hvc
    by_cases hvK : v ∈ K
    · have key : ∀ i ∈ insert j I, v ∈ C' i → i = j := by
        intro i hi hv
        rcases Finset.mem_insert.mp hi with h | hi
        · exact h
        · rw [ci i hi] at hv
          exact absurd (hCR i hi hv) (Set.disjoint_left.mp hd hvK)
      exact Or.inl ((key a ha hva).trans (key b hb hvb).symm)
    · have key : ∀ i ∈ insert j I, v ∈ C' i → i ∈ I ∧ v ∈ C i := by
        intro i hi hv
        rcases Finset.mem_insert.mp hi with h | hi
        · rw [h, cj] at hv; exact absurd hv hvK
        · rw [ci i hi] at hv; exact ⟨hi, hv⟩
      obtain ⟨a1, a2⟩ := key a ha hva
      obtain ⟨b1, b2⟩ := key b hb hvb
      obtain ⟨c1, c2⟩ := key c hc hvc
      exact hC3 v a a1 b b1 c c1 a2 b2 c2

def Hit {V ι : Type} (G : SimpleGraph V) (e : ι × Bool ↪ V) (S : Finset V) : Prop :=
  ∀ (i : ι) (K : Set V), Conn G K → e (i, false) ∈ K → e (i, true) ∈ K → ∃ v ∈ S, v ∈ K

lemma main_sets (t : ℕ) : ∃ f : ℕ, ∀ (V ι : Type) [Fintype V] [Fintype ι] (G : SimpleGraph V)
    (e : ι × Bool ↪ V), (∃ I : Finset ι, I.card = t ∧ Pack G e I) ∨
      ∃ S : Finset V, S.card ≤ f ∧ Hit G e S := by
  classical
  induction t with
  | zero =>
    refine ⟨0, fun V ι _ _ G e => Or.inl ⟨∅, rfl, fun _ => ∅, by simp, by simp⟩⟩
  | succ t ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨θ0, hθ0⟩ := route_ind (t + 1)
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = θ0 + (2 * (t + 1) + (3 * (t + 1)) * (2 * (t + 1) + 1)
      + 4 * (t + 1) + 4) := ⟨_, rfl⟩
    refine ⟨θ + f + f, fun V ι _ _ G e => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hnp, hnh⟩ := hcon
    have hex : ∀ S : Finset V, ∃ (i : ι) (K : Set V), S.card ≤ θ →
        Conn G K ∧ e (i, false) ∈ K ∧ e (i, true) ∈ K ∧ ∀ v ∈ S, v ∉ K := by
      intro S
      by_cases hS : S.card ≤ θ
      · have := hnh S (by omega)
        unfold Hit at this
        push Not at this
        obtain ⟨i, K, h⟩ := this
        exact ⟨i, K, fun _ => h⟩
      · have := hnh ∅ (by simp)
        unfold Hit at this
        push Not at this
        obtain ⟨i, K, h⟩ := this
        exact ⟨i, K, fun h => absurd h hS⟩
    choose i0 K0 hK0 using hex
    let β : Finset V → Set V := fun S => Comp G {v | v ∉ S} (e (i0 S, false))
    have hstart : ∀ S : Finset V, S.card ≤ θ → e (i0 S, false) ∈ {v | v ∉ S} := by
      intro S hS hbad
      exact (hK0 S hS).2.2.2 _ hbad (hK0 S hS).2.1
    have hKβ : ∀ S : Finset V, S.card ≤ θ → K0 S ⊆ β S := by
      intro S hS
      obtain ⟨k1, k2, k3, k4⟩ := hK0 S hS
      exact conn_sub_comp (hstart S hS) k1 (fun v hv hvS => k4 v hvS hv) k2 comp_self
    have huniq : ∀ S : Finset V, S.card ≤ θ → ∀ (j : ι) (K : Set V), Conn G K → e (j, false) ∈ K →
        e (j, true) ∈ K → (∀ v ∈ S, v ∉ K) → K ⊆ β S := by
      intro S hS j K hK h1 h2 hKS
      have hKS' : K ⊆ {v | v ∉ S} := fun v hv hvS => hKS v hvS hv
      by_contra hnot
      have hdisj : Disjoint K (β S) := by
        rw [Set.disjoint_left]
        intro v hv hvβ
        exact hnot (conn_sub_comp (hstart S hS) hK hKS' hv hvβ)
      rcases hf V ι (Restr G (β S)) e with ⟨I, hI, hP⟩ | ⟨S1, hS1, hh1⟩
      · obtain ⟨I', hI', hP'⟩ := add_pack hP j K hK h1 h2 hdisj
        exact hnp I' (by omega) hP'
      rcases hf V ι (Restr G {v | v ∉ S ∧ v ∉ β S}) e with ⟨I, hI, hP⟩ | ⟨S2, hS2, hh2⟩
      · obtain ⟨I', hI', hP'⟩ := add_pack hP (i0 S) (β S) comp_conn comp_self
          (hKβ S hS (hK0 S hS).2.2.1) (by
            rw [Set.disjoint_left]
            intro v hv hv'; exact hv'.2 hv)
        exact hnp I' (by omega) hP'
      refine hnh (S ∪ S1 ∪ S2) ?_ ?_
      · have c1 := Finset.card_union_le (S ∪ S1) S2
        have c2 := Finset.card_union_le S S1
        omega
      · intro i K' hK' k1 k2
        by_contra hno
        push Not at hno
        have hS' : K' ⊆ {v | v ∉ S} := fun v hv hvS =>
          hno v (Finset.mem_union_left _ (Finset.mem_union_left _ hvS)) hv
        by_cases hm : ∃ v ∈ K', v ∈ β S
        · obtain ⟨v, hv, hvβ⟩ := hm
          have hs := conn_sub_comp (hstart S hS) hK' hS' hv hvβ
          obtain ⟨u, hu, huK⟩ := hh1 i K' (conn_restr hK' hs) k1 k2
          exact hno u (Finset.mem_union_left _ (Finset.mem_union_right _ hu)) huK
        · push Not at hm
          obtain ⟨u, hu, huK⟩ := hh2 i K' (conn_restr hK' (fun v hv => ⟨hS' hv, hm v hv⟩)) k1 k2
          exact hno u (Finset.mem_union_right _ hu) huK
    let H : Haven G θ :=
      { β := β
        conn := fun S _ => comp_conn
        ne := fun S _ => ⟨_, comp_self⟩
        disj := fun S hS v hv hvβ => comp_sub (hstart S hS) hvβ hv
        closed := fun S hS a ha b hb hab => comp_closed (hstart S hS) ha hb hab
        anti := fun S S' hSS hS' => by
          have hS : S.card ≤ θ := (Finset.card_le_card hSS).trans hS'
          exact huniq S hS (i0 S') (β S') comp_conn comp_self (hKβ S' hS' (hK0 S' hS').2.2.1)
            (fun v hv hvβ => comp_sub (hstart S' hS') hvβ (hSS hv)) }
    by_cases hInd : ∃ I : Finset ι, I.card = t + 1 ∧ Ind H (ends e I)
    · obtain ⟨I, hI, hInd⟩ := hInd
      exact hnp I hI (hθ0 V ι G θ H e I (by omega) hI hInd)
    · obtain ⟨I, hI, hP⟩ := sunflower G θ (t + 1) H e (by omega)
        (fun S hS => ⟨i0 S, comp_self, hKβ S hS (hK0 S hS).2.2.1⟩) hInd
      exact hnp I hI hP

lemma conn_path {V : Type*} [DecidableEq V] {G : SimpleGraph V} {K : Set V} (hK : Conn G K) {u v : V}
    (hu : u ∈ K) (hv : v ∈ K) : ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ∈ K := by
  have h : ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ K := by
    have p := hK u hu v hv
    clear hv
    induction p with
    | refl => exact ⟨.nil, by simpa using hu⟩
    | tail _ h ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p.concat h.1, fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_concat] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hp x hx
      · exact h.2.2
  obtain ⟨p, hp⟩ := h
  exact ⟨p.bypass, p.bypass_isPath, fun x hx => hp x (p.support_bypass_subset_support hx)⟩

lemma walk_conn {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    Conn G {x | x ∈ p.support} := by
  induction p with
  | nil => simpa using conn_singleton _
  | @cons a b c h p ih =>
    have := conn_union_adj (conn_singleton (G := G) _) ih rfl p.start_mem_support h
    have e : {x | x ∈ (SimpleGraph.Walk.cons h p).support} = {a} ∪ {x | x ∈ p.support} := by
      ext x; simp only [SimpleGraph.Walk.support_cons, List.mem_cons, Set.mem_ofPred_eq,
        Set.mem_union, Set.mem_singleton_iff]
    rw [e]; exact this

end ChenPrescribedParityMarker
