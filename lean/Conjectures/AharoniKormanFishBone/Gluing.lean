import Conjectures.AharoniKormanFishBone.Good

/-!
# Gluing spine partitions along a sequence of good ends

Section 11 of the written proof: the relation `e ⊲ f`, Lemma 24 and Corollary 25.
-/

set_option linter.unusedSectionVars false

universe u

namespace AharoniKormanFishBone

open Cardinal Set

variable {P : Type u} [PartialOrder P] {κ ν : Cardinal.{u}}
variable {b b' b'' : Bool} {V W e f g T : Set P} {t s x q : P}

/-- The relation `e ⊲ f` for ends of `V`. -/
def Lhd (V : Set P) (b : Bool) (e : Set P) (b' : Bool) (f : Set P) : Prop :=
  ¬ Equi b e b' f ∧ (∃ t ∈ e, tl b e t ⊆ low V b' f) ∧
    ∃ φ, SpinePartition (low V b' f) φ ∧ Room V b e (low V b' f) φ

lemma tl_mono (hs : s ∈ tl b e t) : tl b e s ⊆ tl b e t := by
  cases b
  · exact fun x hx => ⟨hx.1, le_trans hx.2 hs.2⟩
  · exact fun x hx => ⟨hx.1, le_trans hs.2 hx.2⟩

lemma Lhd.low_subset (he : BEnd ℵ₀ b e) (h : Lhd V b e b' f) :
    low V b e ⊆ low V b' f := by
  obtain ⟨t, ht, h1⟩ := h.2.1
  have h2 := he.tail le_rfl ht
  rw [← h2.2.low_eq]
  exact low_mono h2.1.ne h1

/-- If a spine partition has room at `e`, then no index is incomparable to `e`. -/
lemma idx_low_or_high (hσ : ℵ₀ ≤ sig V b e) (hW : W ⊆ V) {ψ : P → P} (hψ : SpinePartition W ψ)
    (hroom : Room V b e W ψ) (hx : x ∈ W) : ψ x ∈ low V b e ∨ ψ x ∈ high V b e := by
  rcases trichotomy (e := e) (b := b) (hW (hψ.maps x hx)) with h | h | ⟨t, ht, -, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨c, hc⟩ : (Ins W ψ (Rg V b e t)).Nonempty := by
      rw [← nonempty_coe_sort, ← mk_ne_zero_iff]
      exact ((aleph0_pos.trans_le hσ).trans_le (hroom t ht)).ne'
    have h1 := h (hc.2 ⟨hc.1.1, hc.1.2⟩)
    rcases hψ.idx_chain (hψ.idx_mem hx) hc.1 with h2 | h2
    · exact absurd h2 h1.1
    · exact absurd h2 h1.2

/-- One step of the construction in Lemma 24. `W` is the next set `V_{k+1}`. Only classes that are
contained in `R(e, t₀)` are enlarged. -/
lemma glue_step [ChainCover P] (hg : Good V b e) (hW : DownIn W V) (heW : e ⊆ W)
    (hcard : #e ≤ sig V b e) {φ ψ : P → P} (hφ : SpinePartition (low V b e) φ)
    (hψ : SpinePartition W ψ) (hroom : Room V b e W ψ) {t₀ : P} (ht₀ : t₀ ∈ e) :
    ∃ φ', SpinePartition W φ' ∧ EqOn φ' φ (low V b e) ∧ Room V b e W φ' ∧
      ∀ c ∈ Idx (low V b e) φ, cls (low V b e) φ c ⊆ Rg V b e t₀ ∨
        cls W φ' c = cls (low V b e) φ c := by
  have hσ := hg.aleph0_le
  set L := low V b e with hL
  have hLW : L ⊆ W := by rw [hL, ← hW.low_eq heW hg.1.ne]; exact low_sub
  -- step (c)
  have hc : ∀ x ∈ W, ψ x ∈ L ∨ ψ x ∈ high V b e := fun x hx => idx_low_or_high hσ hW.1 hψ hroom hx
  let E : Set P := {x ∈ W | ψ x ∈ high V b e}
  have hψE : SpinePartition E ψ :=
    ⟨fun x hx => ⟨hψ.maps x hx.1, by rw [hψ.idem x hx.1]; exact hx.2⟩, fun x hx => hψ.idem x hx.1,
      fun x hx y hy => hψ.chain x hx.1 y hy.1, fun x hx y hy => hψ.anti x hx.1 y hy.1⟩
  have hLE : Disjoint L E := disjoint_left.2 fun x hx hx' => by
    have h1 := low_lt_high hx hx'.2
    rcases hψ.eq_or_mem_I hx'.1 with h2 | h2
    · exact h1.ne h2.symm
    · exact h2.1 h1.le
  obtain ⟨χ, hχ, hχφ, hχψ⟩ := hφ.glue hψE hLE fun c hc d hd => Or.inl
    (low_lt_high hc.1 (hd.2 ▸ hd.1.2)).le
  -- step (d)
  have hroomχ : Room V b e (L ∪ E) χ := by
    cases b
    · refine fun t ht => (hroom t ht).trans (mono_card fun c hc => ?_)
      have h1 : c ∈ Rg V false e t := hc.2 ⟨hc.1.1, hc.1.2⟩
      have hcE : c ∈ E := ⟨hc.1.1, by rw [hc.1.2]; exact ⟨h1.1, h1.2.1⟩⟩
      refine ⟨⟨Or.inr hcE, (hχψ hcE).trans hc.1.2⟩, ?_⟩
      rintro x ⟨hx | hx, hxc⟩
      · rw [hχφ hx] at hxc
        exact absurd hcE (disjoint_left.1 hLE (hxc ▸ hφ.maps x hx))
      · exact hc.2 ⟨hx.1, (hχψ hx).symm.trans hxc⟩
    · exact fun t ht => (hg.room_low hφ t ht).trans (mono_card fun c hc =>
        Ins_of_cls_eq hc (by
          ext x
          constructor
          · rintro ⟨hx | hx, hxc⟩
            · exact ⟨hx, (hχφ hx).symm.trans hxc⟩
            · rw [hχψ hx] at hxc
              exact absurd (hxc ▸ hψE.maps x hx) (disjoint_left.1 hLE hc.1.1)
          · rintro ⟨hx, hxc⟩
            exact ⟨Or.inl hx, (hχφ hx).trans hxc⟩))
  -- step (e)
  let S : Set P := W \ (L ∪ E)
  have hSL : ∀ q ∈ S, ψ q ∈ L := fun q hq =>
    (hc q hq.1).resolve_right fun h => hq.2 (Or.inr ⟨hq.1, h⟩)
  have hScard : #S ≤ sig V b e := by
    refine hψ.card_le_of_image hσ sdiff_subset ((mono_card ?_).trans hg.card_low_le)
    rintro _ ⟨q, hq, rfl⟩
    exact hSL q hq
  have hSpar : ∀ q ∈ S, ∃ t ∈ e, Rg V b e t ⊆ I q ∧ Rg V b e t ⊆ Rg V b e t₀ := by
    intro q hq
    rcases trichotomy (e := e) (b := b) (hW.1 hq.1) with h | h | ⟨t, ht, -, h⟩
    · exact absurd (Or.inl h) hq.2
    · have h1 := low_lt_high (hSL q hq) h
      rcases hψ.eq_or_mem_I hq.1 with h2 | h2
      · exact absurd h2 h1.ne
      · exact absurd h1.le h2.2
    · obtain ⟨r, hr, h1, h2⟩ := hg.1.common ht ht₀
      exact ⟨r, hr, (Rg_mono h1).trans h, Rg_mono h2⟩
  choose! tq htq htq1 htq2 using hSpar
  obtain ⟨φ', h1, h2, h3, h4⟩ := lemma_16_one hχ hσ (R := S) disjoint_sdiff_left hScard
    (fun q => Ins (L ∪ E) χ (Rg V b e (tq q)))
    (fun q hq => ⟨Ins_mono (htq1 q hq), hroomχ _ (htq q hq)⟩)
    ((fun t => Ins (L ∪ E) χ (Rg V b e t)) '' e) (mk_image_le.trans hcard) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨fun x hx => hx.1, hroomχ t ht⟩)
  have hWeq : L ∪ E ∪ S = W := union_sdiff_cancel (union_subset hLW fun x hx => hx.1)
  rw [hWeq] at h1 h4
  refine ⟨φ', h1, fun x hx => (h2 (Or.inl hx)).trans (hχφ hx),
    Room.extend fun t ht => h4 _ ⟨t, ht, rfl⟩, fun c hc => ?_⟩
  by_cases h5 : ∃ q ∈ S, φ' q = c
  · obtain ⟨q, hq, rfl⟩ := h5
    have h6 := h3 q hq
    left
    exact fun x hx => htq2 q hq (h6.2 ⟨Or.inl hx.1, (hχφ hx.1).trans hx.2⟩)
  · right
    ext x
    constructor
    · rintro ⟨hx, hxc⟩
      by_cases hxS : x ∈ S
      · exact absurd ⟨x, hxS, hxc⟩ h5
      · have hx' : x ∈ L ∪ E := by
          by_contra h6
          exact hxS ⟨hx, h6⟩
        rcases hx' with hx' | hx'
        · exact ⟨hx', ((h2 (Or.inl hx')).trans (hχφ hx')).symm.trans hxc⟩
        · rw [h2 (Or.inr hx'), hχψ hx'] at hxc
          exact absurd (hxc ▸ hψE.maps x hx') (disjoint_left.1 hLE hc.1)
    · rintro ⟨hx, hxc⟩
      exact ⟨hLW hx, ((h2 (Or.inl hx)).trans (hχφ hx)).trans hxc⟩

/-- Up-ends with the same `V⁻` are equivalent. -/
lemma Dn_eq_of_low_eq (he : e ⊆ V) (hf : f ⊆ V) (h : low V true e = low V true f) :
    Dn e = Dn f :=
  (Dn_subset fun x hx => (h ▸ (⟨he hx, subset_Dn e hx⟩ : x ∈ low V true e) :
    x ∈ low V true f).2).antisymm (Dn_subset fun x hx =>
      (h ▸ (⟨hf hx, subset_Dn f hx⟩ : x ∈ low V true f) : x ∈ low V true e).2)

/-- An end contained in its own `V⁻` is an up-end. -/
lemma type_of_subset_low (hne : e.Nonempty) (h : e ⊆ low V b e) : b = true := by
  cases b
  · obtain ⟨x, hx⟩ := hne
    exact absurd ((h hx).2 x hx) (lt_irrefl x)
  · rfl

section Sequence

variable {N : ℕ∞} {bs : ℕ → Bool} {l : ℕ → Set P}

lemma low_seq_mono (hgood : ∀ k : ℕ, (k : ℕ∞) ≤ N → Good V (bs k) (l k))
    (hl : ∀ k : ℕ, (k : ℕ∞) < N → Lhd V (bs k) (l k) (bs (k + 1)) (l (k + 1))) {j k : ℕ}
    (hjk : j ≤ k) (hk : (k : ℕ∞) ≤ N) : low V (bs j) (l j) ⊆ low V (bs k) (l k) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    have hk' : (k : ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast k.lt_succ_self) hk
    exact (ih hk'.le).trans ((hl k hk').low_subset (hgood k hk'.le).1)

/-- Step (a) in the proof of Lemma 24, for two ends. -/
lemma disjoint_pair (hgood : ∀ k : ℕ, (k : ℕ∞) ≤ N → Good V (bs k) (l k))
    (hl : ∀ k : ℕ, (k : ℕ∞) < N → Lhd V (bs k) (l k) (bs (k + 1)) (l (k + 1)))
    (hsub : ∀ k : ℕ, (k : ℕ∞) < N → l k ⊆ low V (bs (k + 1)) (l (k + 1))) {j k : ℕ}
    (hjk : j < k) (hk : (k : ℕ∞) < N) {r : P} (hr : r ∈ l j) :
    ∃ s ∈ l k, Disjoint (Rg V (bs k) (l k) s) (Rg V (bs j) (l j) r) := by
  have hj : (j : ℕ∞) < N := lt_trans (by exact_mod_cast hjk) hk
  have hj1 : ((j + 1 : ℕ) : ℕ∞) ≤ N := le_trans (by exact_mod_cast hjk) hk.le
  have hmono := fun {i m : ℕ} (h : i ≤ m) (h' : (m : ℕ∞) ≤ N) => low_seq_mono hgood hl h h'
  have hRk : Rg V (bs j) (l j) r ⊆ low V (bs k) (l k) := by
    refine Subset.trans ?_ (hmono (Nat.succ_le_of_lt hjk) hk.le)
    rw [← downIn_low.Rg_eq (hsub j hj) hr]
    exact Rg_sub
  have hgk := hgood k hk.le
  obtain ⟨s₀, hs₀⟩ := hgk.1.ne
  rcases hbk : bs k with _ | _
  · refine ⟨s₀, hs₀, disjoint_left.2 fun x hx hx' => ?_⟩
    have h1 := hRk hx'
    rw [hbk] at h1
    exact DEnd.Lo_disjoint_Up h1.2 hx.2.1
  · rw [hbk] at hgk hRk
    rcases hbj : bs j with _ | _
    · obtain ⟨s', hs', hrs⟩ : r ∈ Dn (l k) := by
        refine (hRk ?_).2
        rw [hbj]
        exact ⟨(hgood j hj.le).2.1 hr, subset_Up _ hr, le_rfl⟩
      obtain ⟨s, hs, hss⟩ := DEnd.exists_lt (P := Pᵒᵈ) le_rfl (dEnd_dual.2 hgk.1) hs'
      replace hss : s' < s := hss
      refine ⟨s, hs, disjoint_left.2 fun x hx hx' => ?_⟩
      exact not_lt_of_ge (hx.2.2.trans (hx'.2.2.trans hrs)) hss
    · by_cases h1 : ∃ s ∈ l k, s ∉ Dn (l j)
      · obtain ⟨s, hs, hsj⟩ := h1
        exact ⟨s, hs, disjoint_left.2 fun x hx hx' => hsj (Dn_closed hx'.2.1 hx.2.2)⟩
      · exfalso
        push Not at h1
        have h2 : low V (bs k) (l k) ⊆ low V (bs j) (l j) := by
          rw [hbk, hbj]
          exact fun x hx => ⟨hx.1, Dn_subset h1 hx.2⟩
        have h3 : low V (bs (j + 1)) (l (j + 1)) = low V (bs j) (l j) :=
          ((hmono (Nat.succ_le_of_lt hjk) hk.le).trans h2).antisymm (hmono j.le_succ hj1)
        have hb1 : bs (j + 1) = true := by
          rcases (Nat.succ_le_of_lt hjk).eq_or_lt with h4 | h4
          · rw [← Nat.succ_eq_add_one, h4]; exact hbk
          · refine type_of_subset_low (V := V) (hgood (j + 1) hj1).1.ne ?_
            refine (hsub (j + 1) (lt_trans (by exact_mod_cast h4) hk)).trans ?_
            rw [h3]
            exact (hmono (Nat.succ_le_of_lt h4) hk.le).trans h2
        have h5 := (hl j hj).1
        rw [hb1, hbj] at h5 h3
        exact h5 (Dn_eq_of_low_eq (hgood j hj.le).2.1 (hgood (j + 1) hj1).2.1 h3.symm)

/-- **Lemma 24** after passing to suitable tails. -/
lemma lemma_24_aux [ChainCover P] (hgood : ∀ k : ℕ, (k : ℕ∞) ≤ N → Good V (bs k) (l k))
    (hl : ∀ k : ℕ, (k : ℕ∞) < N → Lhd V (bs k) (l k) (bs (k + 1)) (l (k + 1)))
    (hsub : ∀ k : ℕ, (k : ℕ∞) < N → l k ⊆ low V (bs (k + 1)) (l (k + 1)))
    (hcard : ∀ k : ℕ, (k : ℕ∞) < N → #(l k) ≤ sig V (bs k) (l k))
    (h0 : HasSpine (low V (bs 0) (l 0))) :
    ∃ φ, SpinePartition (⋃ k : {k : ℕ // (k : ℕ∞) ≤ N}, low V (bs k) (l k)) φ ∧
      ∀ k : ℕ, (k : ℕ∞) < N →
        Room V (bs k) (l k) (⋃ k : {k : ℕ // (k : ℕ∞) ≤ N}, low V (bs k) (l k)) φ := by
  classical
  have hle : ∀ k : ℕ, (k : ℕ∞) < N → ((k + 1 : ℕ) : ℕ∞) ≤ N := fun k hk => by
    push_cast
    exact Order.add_one_le_of_lt hk
  -- the terms `t k`
  have ht : ∀ k : ℕ, ∃ t, (k : ℕ∞) < N → t ∈ l k ∧ ∀ j < k, ∀ r : P, r ∈ l j →
      (∀ h : (l j).Nonempty, r ∈ tl (bs j) (l j) h.some) →
        Disjoint (Rg V (bs k) (l k) t) (Rg V (bs j) (l j) r) := by
    intro k
    by_cases hk : (k : ℕ∞) < N
    · have h1 : ∀ m ≤ k, ∃ t ∈ l k, ∀ j < m, ∀ h : (l j).Nonempty,
          Disjoint (Rg V (bs k) (l k) t) (Rg V (bs j) (l j) h.some) := by
        intro m
        induction m with
        | zero =>
          obtain ⟨t, ht⟩ := (hgood k hk.le).1.ne
          exact fun _ => ⟨t, ht, by simp⟩
        | succ m ih =>
          intro hm
          obtain ⟨t, ht, h2⟩ := ih (by omega)
          have hne := (hgood m (lt_trans (by exact_mod_cast hm) hk).le).1.ne
          obtain ⟨s, hs, h3⟩ := disjoint_pair hgood hl hsub hm hk hne.some_mem
          obtain ⟨r, hr, h4, h5⟩ := (hgood k hk.le).1.common ht hs
          refine ⟨r, hr, fun j hj h => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact (h2 j hj h).mono_left (Rg_mono h4)
          · exact h3.mono_left (Rg_mono h5)
      obtain ⟨t, ht, h2⟩ := h1 k le_rfl
      exact ⟨t, fun _ => ⟨ht, fun j hj r hr h => (h2 j hj ⟨r, hr⟩).mono_right
        (Rg_mono (h ⟨r, hr⟩))⟩⟩
    · exact ⟨(hgood 0 (by simp)).1.ne.some, fun h => absurd h hk⟩
  choose t' ht'1 using ht
  have ht2 : ∀ k : ℕ, ∃ t, (k : ℕ∞) < N → t ∈ l k ∧ t ∈ tl (bs k) (l k) (t' k) ∧
      ∀ h : (l k).Nonempty, t ∈ tl (bs k) (l k) h.some := by
    intro k
    by_cases hk : (k : ℕ∞) < N
    · have hg := hgood k hk.le
      obtain ⟨r, hr, h1, h2⟩ := hg.1.common (ht'1 k hk).1 hg.1.ne.some_mem
      exact ⟨r, fun _ => ⟨hr, h1, fun _ => h2⟩⟩
    · exact ⟨t' k, fun h => absurd h hk⟩
  choose t ht using ht2
  have hdisj : ∀ {j k : ℕ}, j < k → (k : ℕ∞) < N →
      Disjoint (Rg V (bs k) (l k) (t k)) (Rg V (bs j) (l j) (t j)) := fun {j k} hjk hk => by
    have hj : (j : ℕ∞) < N := lt_trans (by exact_mod_cast hjk) hk
    exact ((ht'1 k hk).2 j hjk (t j) (ht j hj).1 (ht j hj).2.2).mono_left
      (Rg_mono (ht k hk).2.1)
  let Vk : ℕ → Set P := fun k => low V (bs k) (l k)
  -- the recursion
  have hstep : ∀ (k : ℕ) (φ : P → P), ∃ φ', (k : ℕ∞) < N → SpinePartition (Vk k) φ →
      SpinePartition (Vk (k + 1)) φ' ∧ EqOn φ' φ (Vk k) ∧
        Room V (bs k) (l k) (Vk (k + 1)) φ' ∧ ∀ c ∈ Idx (Vk k) φ,
          cls (Vk k) φ c ⊆ Rg V (bs k) (l k) (t k) ∨ cls (Vk (k + 1)) φ' c = cls (Vk k) φ c := by
    intro k φ
    by_cases h : (k : ℕ∞) < N ∧ SpinePartition (Vk k) φ
    · obtain ⟨ψ, hψ, hr⟩ := (hl k h.1).2.2
      obtain ⟨φ', h1⟩ := glue_step (hgood k h.1.le) downIn_low (hsub k h.1) (hcard k h.1) h.2
        hψ hr (ht k h.1).1
      exact ⟨φ', fun _ _ => h1⟩
    · exact ⟨φ, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose nxt hnxt using hstep
  obtain ⟨φ₀, hφ₀⟩ := h0
  let F : ℕ → P → P := fun k => Nat.rec φ₀ (fun k φ => nxt k φ) k
  have hF : ∀ k : ℕ, (k : ℕ∞) ≤ N → SpinePartition (Vk k) (F k) := by
    intro k
    induction k with
    | zero => exact fun _ => hφ₀
    | succ k ih =>
      intro hk
      have hk' : (k : ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast k.lt_succ_self) hk
      exact (hnxt k (F k) hk' (ih hk'.le)).1
  have hF' := fun (k : ℕ) (hk : (k : ℕ∞) < N) => hnxt k (F k) hk (hF k hk.le)
  have hmono := fun {i m : ℕ} (h : i ≤ m) (h' : (m : ℕ∞) ≤ N) => low_seq_mono hgood hl h h'
  have hEq : ∀ {j k : ℕ}, j ≤ k → (k : ℕ∞) ≤ N → EqOn (F j) (F k) (Vk j) := by
    intro j k hjk hk
    induction k, hjk using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ k hjk ih =>
      have hk' : (k : ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast k.lt_succ_self) hk
      exact fun x hx => (ih hk'.le hx).trans ((hF' k hk').2.1 (hmono hjk hk'.le hx)).symm
  -- step (b): some classes do not change any more
  have hfix : ∀ {j k : ℕ}, j + 1 ≤ k → (k : ℕ∞) ≤ N → ∀ c ∈ Idx (Vk (j + 1)) (F (j + 1)),
      cls (Vk (j + 1)) (F (j + 1)) c ⊆ Rg V (bs j) (l j) (t j) →
        cls (Vk k) (F k) c = cls (Vk (j + 1)) (F (j + 1)) c := by
    intro j k hjk hk c hc hcR
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hjk ih =>
      have hk' : (k : ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast k.lt_succ_self) hk
      have h1 := ih hk'.le
      have hcm : c ∈ cls (Vk k) (F k) c := by rw [h1]; exact ⟨hc.1, hc.2⟩
      rcases (hF' k hk').2.2.2 c ⟨hcm.1, hcm.2⟩ with h2 | h2
      · exact absurd (hcR ⟨hc.1, hc.2⟩) (disjoint_left.1 (hdisj (Nat.lt_of_succ_le hjk) hk')
          (h2 hcm))
      · exact h2.trans h1
  obtain ⟨φ, hφ, hφF⟩ := SpinePartition.union (ι := {k : ℕ // (k : ℕ∞) ≤ N})
    (D := fun k => Vk k) (f := fun k => F k) (fun k => hF k k.2) fun i j => by
      rcases le_total i.1 j.1 with h | h
      · exact ⟨j, hmono h j.2, le_rfl, hEq h j.2, fun _ _ => rfl⟩
      · exact ⟨i, le_rfl, hmono h i.2, fun _ _ => rfl, hEq h i.2⟩
  refine ⟨φ, hφ, fun j hj s hs => ?_⟩
  obtain ⟨r, hr, h1, h2⟩ := (hgood j hj.le).1.common hs (ht j hj).1
  refine ((hF' j hj).2.2.1 r hr).trans (mono_card fun c hc => ?_)
  refine Ins_of_cls_eq (φ := F (j + 1)) (T := Vk (j + 1)) ⟨hc.1, hc.2.trans (Rg_mono h1)⟩ ?_
  have hj1 := hle j hj
  ext x
  constructor
  · rintro ⟨hx, hxc⟩
    obtain ⟨k, hx⟩ := mem_iUnion.1 hx
    obtain ⟨m, hm, hjm, hkm⟩ : ∃ m : ℕ, (m : ℕ∞) ≤ N ∧ j + 1 ≤ m ∧ k.1 ≤ m := by
      rcases le_total (j + 1) k.1 with h | h
      · exact ⟨k, k.2, h, le_rfl⟩
      · exact ⟨j + 1, hj1, le_rfl, h⟩
    have hxm : x ∈ Vk m := hmono hkm hm hx
    rw [← hfix hjm hm c hc.1 (hc.2.trans (Rg_mono h2))]
    exact ⟨hxm, (hφF ⟨m, hm⟩ hxm).symm.trans hxc⟩
  · rintro ⟨hx, hxc⟩
    exact ⟨mem_iUnion.2 ⟨⟨j + 1, hj1⟩, hx⟩, (hφF ⟨j + 1, hj1⟩ hx).trans hxc⟩

/-- An end that is equivalent to a good end is good. -/
lemma Good.congr (h : Good V b e) (hef : Equi b e b f) (hf : BEnd ℵ₀ b f) (hfV : f ⊆ V) :
    Good V b f := by
  refine ⟨hf, hfV, ?_⟩
  have h1 := h.2.2
  have h2 := hef.sig_eq (V := V) h.1.ne hf.ne
  cases b
  · simp only at h1 ⊢
    rwa [h2, hef.low_eq] at h1
  · intro t ht
    obtain ⟨s, hs, hts⟩ := (show Dn e = Dn f from hef).symm ▸ subset_Dn f ht
    rw [← h2]
    refine lt_of_le_of_lt (mono_card ?_) (h1 s hs)
    exact fun x hx => ⟨hx.1, (show Dn e = Dn f from hef).symm ▸ hx.2.1,
      fun h => hx.2.2 (hts.trans h)⟩

lemma Lhd.congr_left (h : Lhd V b e b' g) (hef : Equi b e b f) (he : BEnd ℵ₀ b e)
    (hf : BEnd ℵ₀ b f) (hfV : f ⊆ V) : Lhd V b f b' g := by
  refine ⟨fun h1 => h.1 (hef.trans h1), ?_, ?_⟩
  · obtain ⟨t, ht, h1⟩ := h.2.1
    cases b
    · obtain ⟨s, hs, hst⟩ := (show Up e = Up f from hef) ▸ subset_Up e ht
      refine ⟨s, hs, fun x hx => low_closed (h1 (mem_tl_self ht)) (hfV hx.1) (hx.2.trans hst)⟩
    · obtain ⟨s, hs⟩ := hf.1
      refine ⟨s, hs, fun x hx => ?_⟩
      obtain ⟨r, hr, hxr⟩ := (show Dn e = Dn f from hef).symm ▸ subset_Dn f hx.1
      obtain ⟨q, -, hq1, hq2⟩ := BEnd.common (b := true) he ht hr
      exact low_closed (h1 hq1) (hfV hx.1) (hxr.trans hq2.2)
  · obtain ⟨φ, h1, h2⟩ := h.2.2
    exact ⟨φ, h1, h2.congr hef he.ne hf.ne⟩

lemma Lhd.congr_right (h : Lhd V b e b' f) (hfg : Equi b' f b' g) : Lhd V b e b' g := by
  have h1 := hfg.low_eq (V := V)
  refine ⟨fun h2 => h.1 (h2.trans hfg.symm), h1 ▸ h.2.1, h1 ▸ h.2.2⟩

/-- **Lemma 24.** The sequence `l 0, l 1, …` has length `N + 1`, or it is infinite if `N = ⊤`. -/
theorem lemma_24 [ChainCover P] (hgood : ∀ k : ℕ, (k : ℕ∞) ≤ N → Good V (bs k) (l k))
    (hl : ∀ k : ℕ, (k : ℕ∞) < N → Lhd V (bs k) (l k) (bs (k + 1)) (l (k + 1)))
    (h0 : HasSpine (low V (bs 0) (l 0))) :
    ∃ φ, SpinePartition (⋃ k : {k : ℕ // (k : ℕ∞) ≤ N}, low V (bs k) (l k)) φ ∧
      ∀ k : ℕ, (k : ℕ∞) < N →
        Room V (bs k) (l k) (⋃ k : {k : ℕ // (k : ℕ∞) ≤ N}, low V (bs k) (l k)) φ := by
  have hle : ∀ k : ℕ, (k : ℕ∞) < N → ((k + 1 : ℕ) : ℕ∞) ≤ N := fun k hk => by
    push_cast
    exact Order.add_one_le_of_lt hk
  -- pass to tails
  have h1 : ∀ k : ℕ, ∃ l' : Set P, (k : ℕ∞) ≤ N → l' ⊆ l k ∧ BEnd ℵ₀ (bs k) l' ∧
      Equi (bs k) l' (bs k) (l k) ∧ ((k : ℕ∞) < N → l' ⊆ low V (bs (k + 1)) (l (k + 1)) ∧
        #l' ≤ sig V (bs k) (l k)) := by
    intro k
    by_cases hk : (k : ℕ∞) < N
    · have hg := hgood k hk.le
      obtain ⟨t, ht, h2⟩ := (hl k hk).2.1
      obtain ⟨s, hs, h3⟩ := exists_sig_eq (V := V) (b := bs k) hg.1.ne
      obtain ⟨r, hr, h4, h5⟩ := hg.1.common ht hs
      have h6 := hg.1.tail le_rfl hr
      refine ⟨_, fun _ => ⟨tl_sub, h6.1, h6.2, fun _ => ⟨(tl_mono h4).trans h2, ?_⟩⟩⟩
      rw [h3]
      exact mono_card ((tl_sub_Rg hg.2.1).trans (Rg_mono h5))
    · exact ⟨l k, fun hk' => ⟨le_rfl, (hgood k hk').1, Equi.refl _ _, fun h => absurd h hk⟩⟩
  choose l' hl' using h1
  have hlow : ∀ k : ℕ, (k : ℕ∞) ≤ N → low V (bs k) (l' k) = low V (bs k) (l k) :=
    fun k hk => (hl' k hk).2.2.1.low_eq
  have hgood' : ∀ k : ℕ, (k : ℕ∞) ≤ N → Good V (bs k) (l' k) := fun k hk =>
    (hgood k hk).congr (hl' k hk).2.2.1.symm (hl' k hk).2.1 ((hl' k hk).1.trans (hgood k hk).2.1)
  obtain ⟨φ, h2, h3⟩ := lemma_24_aux hgood' (fun k hk => ((hl k hk).congr_left
    (hl' k hk.le).2.2.1.symm (hgood k hk.le).1 (hl' k hk.le).2.1 (hgood' k hk.le).2.1).congr_right
      (hl' (k + 1) (hle k hk)).2.2.1.symm)
    (fun k hk => by rw [hlow _ (hle k hk)]; exact ((hl' k hk.le).2.2.2 hk).1)
    (fun k hk => by
      rw [(hl' k hk.le).2.2.1.sig_eq (hl' k hk.le).2.1.ne (hgood k hk.le).1.ne]
      exact ((hl' k hk.le).2.2.2 hk).2)
    (by rw [hlow 0 (by simp)]; exact h0)
  have h4 : (⋃ k : {k : ℕ // (k : ℕ∞) ≤ N}, low V (bs k) (l' k)) =
      ⋃ k : {k : ℕ // (k : ℕ∞) ≤ N}, low V (bs k) (l k) :=
    iUnion_congr fun k => hlow k k.2
  rw [h4] at h2 h3
  exact ⟨φ, h2, fun k hk => (h3 k hk).congr (hl' k hk.le).2.2.1 (hl' k hk.le).2.1.ne
    (hgood k hk.le).1.ne⟩

end Sequence

/-- **Corollary 25.** -/
theorem corollary_25 [ChainCover P] (he : Good V b e) (hf : Good V b' f) (hg : Good V b'' g)
    (hef : Lhd V b e b' f) (hfg : Lhd V b' f b'' g) (h0 : HasSpine (low V b e)) :
    Lhd V b e b'' g := by
  let bs : ℕ → Bool := fun k => match k with | 0 => b | 1 => b' | _ => b''
  let l : ℕ → Set P := fun k => match k with | 0 => e | 1 => f | _ => g
  have hsub1 := hef.low_subset he.1
  have hsub2 := hfg.low_subset hf.1
  obtain ⟨φ, h1, h2⟩ := lemma_24 (V := V) (N := 2) (bs := bs) (l := l) (fun k _ => by
      match k with
      | 0 => exact he
      | 1 => exact hf
      | _ + 2 => exact hg) (fun k hk => by
      have hk' : k < 2 := by exact_mod_cast hk
      match k with
      | 0 => exact hef
      | 1 => exact hfg) h0
  have h3 : (⋃ k : {k : ℕ // (k : ℕ∞) ≤ 2}, low V (bs k) (l k)) = low V b'' g := by
    refine (iUnion_subset fun k => ?_).antisymm
      (subset_iUnion (fun k : {k : ℕ // (k : ℕ∞) ≤ 2} => low V (bs k) (l k)) ⟨2, le_rfl⟩)
    obtain ⟨k, hk⟩ := k
    match k with
    | 0 => exact hsub1.trans hsub2
    | 1 => exact hsub2
    | _ + 2 => exact le_rfl
  rw [h3] at h1 h2
  obtain ⟨t, ht, h4⟩ := hef.2.1
  refine ⟨fun h5 => ?_, ⟨t, ht, h4.trans hsub2⟩, φ, h1, h2 0 (by norm_num)⟩
  obtain rfl := h5.type_eq
  have h6 : low V b e = low V b g := h5.low_eq
  have h7 : low V b' f = low V b e := (h6 ▸ hsub2).antisymm hsub1
  have hb : b = true := by
    have h8 := he.1.tail le_rfl ht
    refine type_of_subset_low (V := V) h8.1.ne ?_
    rw [h8.2.low_eq, ← h7]; exact h4
  have hb' : b' = true := by
    obtain ⟨s, hs, h8⟩ := hfg.2.1
    have h9 := hf.1.tail le_rfl hs
    refine type_of_subset_low (V := V) h9.1.ne ?_
    rw [h9.2.low_eq, h7, h6]; exact h8
  subst hb hb'
  exact hef.1 (Dn_eq_of_low_eq he.2.1 hf.2.1 h7.symm)

end AharoniKormanFishBone
