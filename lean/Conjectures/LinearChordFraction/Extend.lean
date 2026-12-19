import Conjectures.LinearChordFraction.Claim
import Conjectures.LinearChordFraction.Matching

/-!
# Tools for the construction (Section 3 of PROOF.md)

Disjoint unions of locally sparse graphs, greedy distance colouring, preservation of separation
when pieces are attached at an earlier sibling's sites, and the dependence of the assembled graph
on the attached pieces.
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

/-! ### Disjoint unions -/

lemma ep_sup_le_split (G1 G2 : SimpleGraph ℕ) (V1 V2 W : Finset ℕ)
    (e1 : ∀ x y, G1.Adj x y → x ∈ V1 ∧ y ∈ V1) (e2 : ∀ x y, G2.Adj x y → x ∈ V2 ∧ y ∈ V2) :
    ep (G1 ⊔ G2) W ≤ ep G1 (W ∩ V1) + ep G2 (W ∩ V2) := by
  unfold ep
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_product, SimpleGraph.sup_adj, Finset.mem_union,
    Finset.mem_inter] at hq ⊢
  rcases hq with ⟨⟨h1, h2⟩, h | h⟩
  · exact Or.inl ⟨⟨⟨h1, (e1 _ _ h).1⟩, ⟨h2, (e1 _ _ h).2⟩⟩, h⟩
  · exact Or.inr ⟨⟨⟨h1, (e2 _ _ h).1⟩, ⟨h2, (e2 _ _ h).2⟩⟩, h⟩

lemma ep_empty (G : SimpleGraph ℕ) : ep G ∅ = 0 := by simp [ep]

/-- Local sparsity of a disjoint union. -/
lemma LS_sup {G1 G2 : SimpleGraph ℕ} {a σ : ℝ} (h1 : LS G1 a σ) (h2 : LS G2 a σ)
    (V1 V2 : Finset ℕ) (hd : Disjoint V1 V2)
    (e1 : ∀ x y, G1.Adj x y → x ∈ V1 ∧ y ∈ V1) (e2 : ∀ x y, G2.Adj x y → x ∈ V2 ∧ y ∈ V2)
    (hσ : 0 ≤ σ) : LS (G1 ⊔ G2) a σ := by
  intro W hW hc
  have hs := ep_sup_le_split G1 G2 V1 V2 W e1 e2
  have hsr : (ep (G1 ⊔ G2) W : ℝ) ≤ ep G1 (W ∩ V1) + ep G2 (W ∩ V2) := by exact_mod_cast hs
  have hcard : (W ∩ V1).card + (W ∩ V2).card ≤ W.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hd))]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
      Finset.inter_subset_left)
  have hcr : ((W ∩ V1).card : ℝ) + (W ∩ V2).card ≤ W.card := by exact_mod_cast hcard
  have hW1 : (1 : ℝ) ≤ W.card := by exact_mod_cast Finset.card_pos.mpr hW
  have b1 : ((W ∩ V1).card : ℝ) ≤ a :=
    le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) hc
  have b2 : ((W ∩ V2).card : ℝ) ≤ a :=
    le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) hc
  have p1 : (0 : ℝ) ≤ (W ∩ V1).card := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ (W ∩ V2).card := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hcr hσ
  rcases (W ∩ V1).eq_empty_or_nonempty with z1 | n1 <;>
    rcases (W ∩ V2).eq_empty_or_nonempty with z2 | n2
  · rw [z1, z2, ep_empty, ep_empty, Nat.cast_zero] at hsr
    nlinarith
  · have := h2 _ n2 b2
    rw [z1, ep_empty, Nat.cast_zero] at hsr
    nlinarith
  · have := h1 _ n1 b1
    rw [z2, ep_empty, Nat.cast_zero] at hsr
    nlinarith
  · have := h1 _ n1 b1
    have := h2 _ n2 b2
    nlinarith

/-! ### Greedy distance colouring -/

lemma color_exists (H : SimpleGraph ℕ) (V : Finset ℕ) (D : ℕ) (hD : ∀ v, (nb H V v).card ≤ D)
    (hV : ∀ u v, H.Adj u v → u ∈ V → v ∈ V) (K : ℕ) :
    ∀ S : Finset ℕ, S ⊆ V → ∃ cls : ℕ → Finset ℕ, (∀ k, cls k ⊆ S) ∧
      (∀ k, (D + 1) ^ K ≤ k → cls k = ∅) ∧ (∀ k k', k ≠ k' → Disjoint (cls k) (cls k')) ∧
      (∀ x ∈ S, ∃ k, x ∈ cls k) ∧ (∀ k, Sep H (cls k) K) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => ∅, fun _ => le_rfl, fun _ _ => rfl, fun _ _ _ => Finset.disjoint_empty_left _,
      fun x hx => absurd hx (Finset.notMem_empty x), fun _ => ?_⟩
    intro x hx
    exact absurd hx (Finset.notMem_empty x)
  | @insert x S hxS ih =>
    intro hsub
    have hxV : x ∈ V := hsub (Finset.mem_insert_self x S)
    obtain ⟨cls, hsub', hbig, hdisj, hcov, hsep⟩ := ih ((Finset.subset_insert x S).trans hsub)
    set N := (D + 1) ^ K with hN
    have hNpos : 0 < N := by positivity
    -- conflicts of `x`
    set Cf := S.filter (fun y => WalkLe H x y K) with hCf
    have hCfb : Cf ⊆ (ball H V x K).erase x := by
      intro y hy
      simp only [hCf, Finset.mem_filter] at hy
      refine Finset.mem_erase.mpr ⟨fun h => hxS (h ▸ hy.1), ?_⟩
      exact mem_ball_of_walkLe hxV hV hy.2
    have hCfc : Cf.card < N := by
      have h1 := Finset.card_le_card hCfb
      rw [Finset.card_erase_of_mem (mem_ball_self H V x K)] at h1
      have h2 := card_ball_le H V x D hD K
      have h3 : 0 < (ball H V x K).card := Finset.card_pos.mpr ⟨x, mem_ball_self H V x K⟩
      omega
    -- the index of the class of `y`
    have hidx : ∀ y ∈ S, ∃ k, y ∈ cls k := hcov
    let idx : ℕ → ℕ := fun y => if h : ∃ k, y ∈ cls k then h.choose else 0
    have hidx_spec : ∀ y ∈ S, y ∈ cls (idx y) := by
      intro y hy
      have h := hidx y hy
      simp only [idx, h, ↓reduceDIte]
      exact h.choose_spec
    set U := (Finset.range N).filter (fun k => ∃ y ∈ cls k, WalkLe H x y K) with hU
    have hUsub : U ⊆ Cf.image idx := by
      intro k hk
      simp only [hU, Finset.mem_filter] at hk
      obtain ⟨y, hy, hw⟩ := hk.2
      have hyS := hsub' k hy
      refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, hw⟩, ?_⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj _ _ hne) (hidx_spec y hyS) hy
    have hUc : U.card < N := lt_of_le_of_lt (le_trans (Finset.card_le_card hUsub)
      Finset.card_image_le) hCfc
    have hex : ∃ k0 ∈ Finset.range N, k0 ∉ U := by
      by_contra hcon
      push Not at hcon
      have : Finset.range N ⊆ U := fun k hk => hcon k hk
      have := Finset.card_le_card this
      rw [Finset.card_range] at this
      omega
    obtain ⟨k0, hk0N, hk0U⟩ := hex
    have hk0free : ∀ y ∈ cls k0, ¬ WalkLe H x y K := by
      intro y hy hw
      exact hk0U (Finset.mem_filter.mpr ⟨hk0N, y, hy, hw⟩)
    refine ⟨fun k => if k = k0 then insert x (cls k0) else cls k, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = k0
      · simp only [hk, ↓reduceIte]
        exact Finset.insert_subset_insert x (hsub' k0)
      · simp only [hk, ↓reduceIte]
        exact (hsub' k).trans (Finset.subset_insert x S)
    · intro k hk
      have : k ≠ k0 := by
        intro h; subst h; rw [Finset.mem_range] at hk0N; omega
      simp only [this, ↓reduceIte]
      exact hbig k hk
    · intro k k' hkk'
      have hxn : ∀ j, x ∉ cls j := fun j h => hxS (hsub' j h)
      by_cases hk : k = k0 <;> by_cases hk' : k' = k0
      · exact absurd (hk.trans hk'.symm) hkk'
      · simp only [hk, hk', ↓reduceIte]
        rw [Finset.disjoint_insert_left]
        exact ⟨hxn k', hdisj k0 k' (fun h => hk' h.symm)⟩
      · simp only [hk, hk', ↓reduceIte]
        rw [Finset.disjoint_insert_right]
        exact ⟨hxn k, hdisj k k0 hk⟩
      · simp only [hk, hk', ↓reduceIte]
        exact hdisj k k' hkk'
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨k0, by simp⟩
      · obtain ⟨k, hk⟩ := hcov y hy
        by_cases h : k = k0
        · subst h; exact ⟨k, by simp [hk]⟩
        · exact ⟨k, by simp [h, hk]⟩
    · intro k
      by_cases hk : k = k0
      · simp only [hk, ↓reduceIte]
        intro a ha0 b hb0 hab
        rcases Finset.mem_insert.mp ha0 with rfl | ha <;> rcases Finset.mem_insert.mp hb0 with rfl | hb
        · exact absurd rfl hab
        · exact hk0free b hb
        · exact fun hw => hk0free a ha hw.symm
        · exact hsep k0 a ha b hb hab
      · simp only [hk, ↓reduceIte]
        exact hsep k

/-! ### Separation after attaching at earlier siblings -/

lemma sep_extend {H H' : SimpleGraph ℕ} {Vo T S S' : Finset ℕ} {j K : ℕ}
    (hHV : ∀ u v, H.Adj u v → u ∈ Vo → v ∈ Vo)
    (hnew : ∀ u v, H'.Adj u v → ¬ H.Adj u v → u ∈ Vo → u ∈ T)
    (hTS : T ⊆ S) (hS'S : S' ⊆ S) (hS'T : Disjoint S' T) (hSV : S ⊆ Vo)
    (hsepS : Sep H S j) (hsepS' : Sep H S' K) (hjK : j + 1 ≤ K) : Sep H' S' (j + 1) := by
  intro x hx y hy hxy hw
  obtain ⟨w, k, hwk, hk, h0, hk'⟩ := hw
  by_cases hall : ∀ i < k, H.Adj (w i) (w (i + 1))
  · exact hsepS' x hx y hy hxy ⟨w, k, hall, le_trans hk hjK, h0, hk'⟩
  push Not at hall
  set p := Nat.find hall with hp
  obtain ⟨hpk, hpn⟩ := Nat.find_spec hall
  have hbefore : ∀ i < p, H.Adj (w i) (w (i + 1)) := by
    intro i hi
    have := Nat.find_min hall hi
    push Not at this
    exact this (by omega)
  have hVo : ∀ i ≤ p, w i ∈ Vo := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact hSV (hS'S hx)
    | succ i ih => intro hi; exact hHV _ _ (hbefore i (by omega)) (ih (by omega))
  have hT : w p ∈ T := hnew _ _ (hwk p hpk) hpn (hVo p le_rfl)
  have hne : x ≠ w p := by
    intro h
    exact Finset.disjoint_left.mp hS'T hx (h ▸ hT)
  have hold : WalkLe H x (w p) p := ⟨w, p, hbefore, le_rfl, h0, rfl⟩
  have hpj : j < p := by
    by_contra hcon
    push Not at hcon
    exact hsepS x (hS'S hx) (w p) (hTS hT) hne (hold.mono le_rfl hcon)
  omega

/-! ### Dependence of the assembled graph on the pieces -/

lemma Hg_congr {pc pc' : ℕ → Att} {i : ℕ} (h : ∀ j < i, pc' j = pc j) : Hg pc' i = Hg pc i := by
  ext x y
  simp only [Hg_adj, Hrel]
  constructor
  · rintro ⟨hne, ⟨j, hj, hh⟩ | ⟨j, hj, hh⟩⟩
    · exact ⟨hne, Or.inl ⟨j, hj, h j hj ▸ hh⟩⟩
    · exact ⟨hne, Or.inr ⟨j, hj, h j hj ▸ hh⟩⟩
  · rintro ⟨hne, ⟨j, hj, hh⟩ | ⟨j, hj, hh⟩⟩
    · exact ⟨hne, Or.inl ⟨j, hj, (h j hj).symm ▸ hh⟩⟩
    · exact ⟨hne, Or.inr ⟨j, hj, (h j hj).symm ▸ hh⟩⟩

lemma Vs_congr {Z : Finset ℕ} {pc pc' : ℕ → Att} {i : ℕ} (h : ∀ j < i, pc' j = pc j) :
    Vs Z pc' i = Vs Z pc i := by
  unfold Vs
  congr 1
  apply Finset.biUnion_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

lemma Hg_succ_adj {pc : ℕ → Att} {q x y : ℕ} :
    (Hg pc (q + 1)).Adj x y ↔ (Hg pc q).Adj x y ∨ (pc q).G.Adj x y ∨
      (x ≠ y ∧ ((x ∈ (pc q).B ∧ y = (pc q).f x) ∨ (y ∈ (pc q).B ∧ x = (pc q).f y))) := by
  simp only [Hg_adj, Hrel]
  constructor
  · rintro ⟨hne, ⟨j, hj, hh⟩ | ⟨j, hj, hh⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact Or.inl ⟨hne, Or.inl ⟨j, hj, hh⟩⟩
      · rcases hh with hh | hh
        · exact Or.inr (Or.inl hh)
        · exact Or.inr (Or.inr ⟨hne, Or.inl hh⟩)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact Or.inl ⟨hne, Or.inr ⟨j, hj, hh⟩⟩
      · rcases hh with hh | hh
        · exact Or.inr (Or.inl hh.symm)
        · exact Or.inr (Or.inr ⟨hne, Or.inr hh⟩)
  · rintro (⟨hne, ⟨j, hj, hh⟩ | ⟨j, hj, hh⟩⟩ | hh | ⟨hne, hh | hh⟩)
    · exact ⟨hne, Or.inl ⟨j, by omega, hh⟩⟩
    · exact ⟨hne, Or.inr ⟨j, by omega, hh⟩⟩
    · exact ⟨hh.ne, Or.inl ⟨q, by omega, Or.inl hh⟩⟩
    · exact ⟨hne, Or.inl ⟨q, by omega, Or.inr hh⟩⟩
    · exact ⟨hne, Or.inr ⟨q, by omega, Or.inr hh⟩⟩

lemma Vs_succ (Z : Finset ℕ) (pc : ℕ → Att) (q : ℕ) :
    Vs Z pc (q + 1) = Vs Z pc q ∪ ((pc q).A ∪ (pc q).B) := by
  unfold Vs
  rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm ((pc q).A ∪ (pc q).B),
    Finset.union_assoc]

lemma Vs_mono (Z : Finset ℕ) (pc : ℕ → Att) {i k : ℕ} (h : i ≤ k) : Vs Z pc i ⊆ Vs Z pc k := by
  unfold Vs
  apply Finset.union_subset_union le_rfl
  apply Finset.biUnion_subset_biUnion_of_subset_left
  intro j hj
  simp only [Finset.mem_range] at hj ⊢
  omega

/-- Edges of the assembled graph stay inside its vertex set. -/
lemma Hg_in_Vs {Z : Finset ℕ} {pc : ℕ → Att} {q : ℕ}
    (hG : ∀ i < q, ∀ x y, (pc i).G.Adj x y → x ∈ (pc i).A ∪ (pc i).B ∧ y ∈ (pc i).A ∪ (pc i).B)
    (hf : ∀ i < q, ∀ b ∈ (pc i).B, (pc i).f b ∈ Z) {x y : ℕ} (h : (Hg pc q).Adj x y) :
    x ∈ Vs Z pc q ∧ y ∈ Vs Z pc q := by
  obtain ⟨i, hi, hh⟩ := edge_src h
  have hsub := piece_sub_Vs Z pc hi
  have hZ := Z_sub_Vs Z pc q
  rcases hh with hh | ⟨hb, rfl⟩ | ⟨hb, rfl⟩
  · exact ⟨hsub (hG i hi x y hh).1, hsub (hG i hi x y hh).2⟩
  · exact ⟨hsub (Finset.mem_union_right _ hb), hZ (hf i hi x hb)⟩
  · exact ⟨hZ (hf i hi y hb), hsub (Finset.mem_union_right _ hb)⟩

end

end LinearChordFraction
