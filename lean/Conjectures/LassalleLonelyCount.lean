/-
Adapted from pmaster's Lean proof of the Lassalle refinement (Apache-2.0).
https://github.com/lefttosolve2/open-math-agents/blob/7d1633914c8c93173906c5541d67d887a6c3c6d7/proofs/arxiv-1809.01340.lean
See lean/LICENSE-formalpedia for the Apache 2.0 terms.
Ported to Lean 4.35. Uses the existing catalogue definitions and certificates.
The Bernstein stencil, box coverage and finite-row framework are due to
Cinna Davis, solved-conjectures #466 (MIT).
-/

import Conjectures.LassalleStackCounts
import Conjectures.LassalleRowRecurrence
import Mathlib.Data.Finset.Powerset

-- Module: LonelySubsetCount
namespace LassalleCombBridge

open Classical

private lemma range'_succ_right (s : ℕ) :
    ∀ n : ℕ, List.range' s (n + 1) = List.range' s n ++ [s + n]
  | 0 => by simp
  | n + 1 => by
    rw [List.range', range'_succ_right (s + 1) n, ← List.cons_append,
        show s + 1 + n = s + (n + 1) by omega]
    rfl

theorem lonelyStartSet_zero_zero_card : (lonelyStartSet 0 0).card = 1 := by
  have heq : lonelyStartSet 0 0 = {[1]} := by
    ext π
    simp only [lonelyStartSet, Finset.mem_filter, List.mem_toFinset, perms,
      List.mem_permutations, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, _, _⟩
      have h1 : List.range' 1 (2 * 0 + 1) = [1] := rfl
      rw [h1] at hp
      exact List.perm_singleton.mp hp
    · rintro rfl
      exact ⟨List.Perm.refl [1], rfl, IsLonely.single 1⟩
  rw [heq, Finset.card_singleton]

theorem lonelyStartSet_right_empty (k : ℕ) :
    lonelyStartSet (k + 1) (2 * k + 2) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  simp only [lonelyStartSet, Finset.mem_filter, List.mem_toFinset, perms,
    List.mem_permutations] at hπ
  obtain ⟨hperm, hhead, hlon⟩ := hπ
  cases hlon with
  | single x =>
    have hlen := hperm.length_eq
    simp at hlen
  | @node τ μ m hτ _ hlt _ =>
    have hτ_ne := hτ.ne_nil
    have h2k3_τ : 2 * k + 3 ∈ τ := by
      cases τ with
      | nil => contradiction
      | cons t ts =>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
        subst hhead; exact List.mem_cons_self
    have hlt_m : 2 * k + 3 < m := hlt _ (List.mem_append_left _ h2k3_τ)
    have hm_in : m ∈ List.range' 1 (2 * k + 3) :=
      hperm.subset (List.mem_append_right _ List.mem_cons_self)
    simp only [List.mem_range'_1] at hm_in
    omega

/-- All candidate pairs `(τ, μ)` of lonely words partitioning `1 .. 2k+2` with `τ.head? = some (a + 1)`. -/
noncomputable def allPairsSet (k a : ℕ) : Finset (List ℕ × List ℕ) :=
  ((Finset.range (k + 1)).biUnion fun i =>
    (perms (2 * k + 2)).toFinset.image fun w => (w.take (2 * i + 1), w.drop (2 * i + 1))).filter
  fun pair => pair.1.head? = some (a + 1) ∧ IsLonely pair.1 ∧ IsLonely pair.2

theorem mem_allPairsSet {k a : ℕ} {pair : List ℕ × List ℕ} :
    pair ∈ allPairsSet k a ↔
      (pair.1 ++ pair.2).Perm (List.range' 1 (2 * k + 2)) ∧
      pair.1.head? = some (a + 1) ∧ IsLonely pair.1 ∧ IsLonely pair.2 := by
  rcases pair with ⟨τ, μ⟩
  simp only [allPairsSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image, List.mem_toFinset, perms, List.mem_permutations, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, _, w, hw, ⟨rfl, rfl⟩⟩, hhead, hτ, hμ⟩
    rw [List.take_append_drop]
    exact ⟨hw, hhead, hτ, hμ⟩
  · rintro ⟨hperm, hhead, hτ, hμ⟩
    have hodd1 := hτ.length_odd
    have hodd2 := hμ.length_odd
    have hlen : τ.length + μ.length = 2 * k + 2 := by
      have := hperm.length_eq; simp at this; omega
    let i := τ.length / 2
    have hτ_len : τ.length = 2 * i + 1 := by omega
    refine ⟨⟨i, by omega, τ ++ μ, hperm, ?_, ?_⟩, hhead, hτ, hμ⟩
    · rw [List.take_append_of_le_length (by omega), ← hτ_len, List.take_length]
    · rw [List.drop_append_of_le_length (by omega), ← hτ_len, List.drop_length, List.nil_append]

noncomputable def goodPairsSet (k a : ℕ) : Finset (List ℕ × List ℕ) :=
  (allPairsSet k a).filter fun pair => ∃ x ∈ pair.1, pair.2.headI < x

noncomputable def badPairsSet (k a : ℕ) : Finset (List ℕ × List ℕ) :=
  (allPairsSet k a).filter fun pair => ¬ ∃ x ∈ pair.1, pair.2.headI < x

theorem goodPairs_add_badPairs_card (k a : ℕ) :
    (goodPairsSet k a).card + (badPairsSet k a).card = (allPairsSet k a).card := by
  have hd : Disjoint (goodPairsSet k a) (badPairsSet k a) :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext x
  simp only [Finset.mem_union, goodPairsSet, badPairsSet, Finset.mem_filter]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    by_cases hp : ∃ y ∈ x.1, x.2.headI < y
    · exact Or.inl ⟨hx, hp⟩
    · exact Or.inr ⟨hx, hp⟩

theorem goodPairsSet_card_eq_lonelyStartSet (k a : ℕ) :
    (goodPairsSet k a).card = (lonelyStartSet (k + 1) a).card := by
  refine Finset.card_bij (fun pair _ => pair.1 ++ pair.2 ++ [2 * k + 3]) ?_ ?_ ?_
  · rintro ⟨τ, μ⟩ hp
    simp only [goodPairsSet, Finset.mem_filter, mem_allPairsSet] at hp
    obtain ⟨⟨hperm, hhead, hτ, hμ⟩, hgt⟩ := hp
    simp only [lonelyStartSet, Finset.mem_filter, List.mem_toFinset, perms, List.mem_permutations]
    have hr : List.range' 1 (2 * (k + 1) + 1) = List.range' 1 (2 * k + 2) ++ [2 * k + 3] := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, range'_succ_right 1 (2 * k + 2),
          show 1 + (2 * k + 2) = 2 * k + 3 by omega]
    have hp_full : (τ ++ μ ++ [2 * k + 3]).Perm (List.range' 1 (2 * (k + 1) + 1)) := by
      rw [hr]; exact hperm.append_right [2 * k + 3]
    have hh : (τ ++ μ ++ [2 * k + 3]).head? = some (a + 1) := by
      cases τ with
      | nil => exact absurd rfl hτ.ne_nil
      | cons t ts => exact hhead
    have hlt : ∀ z ∈ τ ++ μ, z < 2 * k + 3 := by
      intro z hz
      have hz' := List.mem_range'_1.mp (hperm.subset hz)
      omega
    exact ⟨hp_full, hh, IsLonely.node hτ hμ hlt hgt⟩
  · rintro ⟨τ₁, μ₁⟩ hp₁ ⟨τ₂, μ₂⟩ hp₂ heq
    dsimp only at heq
    simp only [goodPairsSet, Finset.mem_filter, mem_allPairsSet] at hp₁ hp₂
    have hcat : τ₁ ++ μ₁ = τ₂ ++ μ₂ := List.append_inj_left' heq rfl
    obtain ⟨rfl, rfl⟩ := lonely_split_unique hp₁.1.2.2.1 hp₁.1.2.2.2 hp₁.2 hp₂.1.2.2.1 hp₂.1.2.2.2 hcat
    rfl
  · intro π hπ
    simp only [lonelyStartSet, Finset.mem_filter, List.mem_toFinset, perms,
      List.mem_permutations] at hπ
    obtain ⟨hperm, hhead, hlon⟩ := hπ
    cases hlon with
    | single x =>
      have hlen := hperm.length_eq; simp at hlen
    | @node τ μ m hτ hμ hlt hgt =>
      have hr : List.range' 1 (2 * (k + 1) + 1) = List.range' 1 (2 * k + 2) ++ [2 * k + 3] := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, range'_succ_right 1 (2 * k + 2),
            show 1 + (2 * k + 2) = 2 * k + 3 by omega]
      rw [hr] at hperm
      have hm_eq : m = 2 * k + 3 := by
        have hmax_in : 2 * k + 3 ∈ τ ++ μ ++ [m] :=
          hperm.symm.subset (List.mem_append_right _ List.mem_cons_self)
        have hm_in : m ∈ List.range' 1 (2 * k + 2) ++ [2 * k + 3] :=
          hperm.subset (List.mem_append_right _ List.mem_cons_self)
        rcases List.mem_append.mp hmax_in with h1 | h2
        · have hlt_m := hlt _ h1
          rcases List.mem_append.mp hm_in with hm1 | hm2
          · have := List.mem_range'_1.mp hm1; omega
          · simp only [List.mem_singleton] at hm2; omega
        · simp only [List.mem_singleton] at h2; exact h2.symm
      subst hm_eq
      have hperm_sub : (τ ++ μ).Perm (List.range' 1 (2 * k + 2)) :=
        (List.perm_append_right_iff [2 * k + 3]).mp hperm
      have hh : τ.head? = some (a + 1) := by
        cases τ with
        | nil => exact absurd rfl hτ.ne_nil
        | cons t ts => exact hhead
      refine ⟨(τ, μ), ?_, rfl⟩
      simp only [goodPairsSet, Finset.mem_filter, mem_allPairsSet]
      exact ⟨⟨hperm_sub, hh, hτ, hμ⟩, hgt⟩

theorem allPairsSet_card (k a : ℕ) (ha : a ≤ 2 * k + 1) :
    (allPairsSet k a).card =
      ∑ i ∈ Finset.range (k + 1),
        (∑ p ∈ Finset.range (2 * i + 1),
          a.choose p * (2 * k + 1 - a).choose (2 * i - p) * (lonelyStartSet i p).card) *
        (lonelyAllSet (k - i)).card := by
  classical
  let U := (List.range' 1 (2 * k + 2)).toFinset
  let Low := (List.range' 1 a).toFinset
  let High := (List.range' (a + 2) (2 * k + 1 - a)).toFinset
  let mkSτ (SL SH : Finset ℕ) : Finset ℕ := insert (a + 1) (SL ∪ SH)
  let Dom := (Finset.range (k + 1)).sigma fun i =>
    (Finset.range (2 * i + 1)).sigma fun p =>
    (Low.powersetCard p).sigma fun SL =>
    (High.powersetCard (2 * i - p)).sigma fun SH =>
    (lonelyStartOn (mkSτ SL SH) (a + 1)).sigma fun _ =>
    lonelyAllOn (U \ mkSτ SL SH)
  have hSτ_props : ∀ {i p : ℕ} {SL SH : Finset ℕ},
      i < k + 1 → p < 2 * i + 1 →
      SL ∈ Low.powersetCard p → SH ∈ High.powersetCard (2 * i - p) →
      mkSτ SL SH ⊆ U ∧ (mkSτ SL SH).card = 2 * i + 1 ∧
      (mkSτ SL SH).filter (· < a + 1) = SL ∧
      (mkSτ SL SH).filter (a + 1 < ·) = SH ∧
      (U \ mkSτ SL SH).card = 2 * (k - i) + 1 := by
    intro i p SL SH hi hp hSL hSH
    obtain ⟨hSL_sub, hSL_card⟩ := Finset.mem_powersetCard.mp hSL
    obtain ⟨hSH_sub, hSH_card⟩ := Finset.mem_powersetCard.mp hSH
    have hdisj : Disjoint SL SH := Finset.disjoint_left.mpr fun x hxL hxH => by
      have h1 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSL_sub hxL))
      have h2 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSH_sub hxH))
      omega
    have ha_not : a + 1 ∉ SL ∪ SH := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hxL | hxH
      · have h1 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSL_sub hxL)); omega
      · have h2 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSH_sub hxH)); omega
    have hsub_U : mkSτ SL SH ⊆ U := by
      intro x hx
      simp only [mkSτ, Finset.mem_insert, Finset.mem_union] at hx
      simp only [U, List.mem_toFinset, List.mem_range'_1]
      rcases hx with rfl | hxL | hxH
      · omega
      · have h1 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSL_sub hxL)); omega
      · have h2 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSH_sub hxH)); omega
    have hcard_Sτ : (mkSτ SL SH).card = 2 * i + 1 := by
      dsimp only [mkSτ]
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_union_of_disjoint hdisj,
          hSL_card, hSH_card]
      omega
    have hfL : (mkSτ SL SH).filter (· < a + 1) = SL := by
      ext x
      simp only [mkSτ, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hxL | hxH, hlt⟩
        · omega
        · exact hxL
        · have h2 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSH_sub hxH)); omega
      · intro hxL
        have h1 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSL_sub hxL))
        exact ⟨Or.inr (Or.inl hxL), by omega⟩
    have hfH : (mkSτ SL SH).filter (a + 1 < ·) = SH := by
      ext x
      simp only [mkSτ, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hxL | hxH, hgt⟩
        · omega
        · have h1 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSL_sub hxL)); omega
        · exact hxH
      · intro hxH
        have h2 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSH_sub hxH))
        exact ⟨Or.inr (Or.inr hxH), by omega⟩
    have hcard_U : U.card = 2 * k + 2 := by
      simp [U, List.toFinset_card_of_nodup List.nodup_range']
    have hcard_Sμ : (U \ mkSτ SL SH).card = 2 * (k - i) + 1 := by
      have hu : U \ mkSτ SL SH ∪ mkSτ SL SH = U := Finset.sdiff_union_of_subset hsub_U
      have hcu := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint Finset.sdiff_disjoint, hcard_Sτ, hcard_U] at hcu
      omega
    exact ⟨hsub_U, hcard_Sτ, hfL, hfH, hcard_Sμ⟩
  have hbij : Dom.card = (allPairsSet k a).card := by
    refine Finset.card_bij'
      (fun x _ => (x.2.2.2.2.1, x.2.2.2.2.2))
      (fun pair _ =>
        ⟨pair.1.length / 2, (pair.1.toFinset.filter (· < a + 1)).card,
          pair.1.toFinset.filter (· < a + 1), pair.1.toFinset.filter (a + 1 < ·),
          pair.1, pair.2⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨i, p, SL, SH, τ, μ⟩ hx
      simp only [Dom, Finset.mem_sigma, Finset.mem_range, lonelyStartOn, lonelyAllOn,
        Finset.mem_filter, mem_toList_permutations_iff] at hx
      obtain ⟨hi, hp, hSL, hSH, ⟨⟨hτ_nd, hτ_mem⟩, hτ_head, hτ_lon⟩, ⟨hμ_nd, hμ_mem⟩, hμ_lon⟩ := hx
      obtain ⟨hsub_U, _, _, _, _⟩ := hSτ_props hi hp hSL hSH
      simp only [mem_allPairsSet]
      have hnd_app : (τ ++ μ).Nodup := List.nodup_append.mpr
        ⟨hτ_nd, hμ_nd, fun x hx y hy heq => by
          subst heq
          have hxS := (hτ_mem x).mp hx
          have hyS := Finset.mem_sdiff.mp ((hμ_mem x).mp hy)
          exact hyS.2 hxS⟩
      have hperm_app : (τ ++ μ).Perm (List.range' 1 (2 * k + 2)) := by
        rw [List.perm_ext_iff_of_nodup hnd_app List.nodup_range']
        intro x
        rw [List.mem_append, hτ_mem, hμ_mem, ← List.mem_toFinset (l := List.range' 1 (2 * k + 2))]
        change x ∈ mkSτ SL SH ∨ x ∈ U \ mkSτ SL SH ↔ x ∈ U
        rw [← Finset.mem_union, Finset.union_comm, Finset.sdiff_union_of_subset hsub_U]
      exact ⟨hperm_app, hτ_head, hτ_lon, hμ_lon⟩
    · rintro ⟨τ, μ⟩ hp
      simp only [mem_allPairsSet] at hp
      obtain ⟨hperm, hhead, hτ, hμ⟩ := hp
      have hnd : (τ ++ μ).Nodup := hperm.nodup_iff.mpr List.nodup_range'
      obtain ⟨hτ_nd, hμ_nd, hdisj_list⟩ := List.nodup_append.mp hnd
      have hodd1 := hτ.length_odd
      have hodd2 := hμ.length_odd
      have hlen : τ.length + μ.length = 2 * k + 2 := by
        have := hperm.length_eq; simp at this; omega
      set i := τ.length / 2
      have hτ_len : τ.length = 2 * i + 1 := by omega
      have ha_mem : a + 1 ∈ τ := by
        cases τ with
        | nil => exact absurd rfl hτ.ne_nil
        | cons t ts =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead; exact List.mem_cons_self
      set SL := τ.toFinset.filter (· < a + 1)
      set SH := τ.toFinset.filter (a + 1 < ·)
      have hSτ_eq : mkSτ SL SH = τ.toFinset := by
        ext x
        simp only [mkSτ, SL, SH, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          List.mem_toFinset]
        constructor
        · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
          · exact ha_mem
          · exact hx
          · exact hx
        · intro hx
          rcases lt_trichotomy x (a + 1) with h1 | rfl | h2
          · exact Or.inr (Or.inl ⟨hx, h1⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hx, h2⟩)
      have hSL_sub : SL ⊆ Low := by
        intro x hx
        simp only [SL, Finset.mem_filter, List.mem_toFinset] at hx
        have hxU := List.mem_range'_1.mp (hperm.subset (List.mem_append_left _ hx.1))
        simp only [Low, List.mem_toFinset, List.mem_range'_1]; omega
      have hSH_sub : SH ⊆ High := by
        intro x hx
        simp only [SH, Finset.mem_filter, List.mem_toFinset] at hx
        have hxU := List.mem_range'_1.mp (hperm.subset (List.mem_append_left _ hx.1))
        simp only [High, List.mem_toFinset, List.mem_range'_1]; omega
      have hdisj_LH : Disjoint SL SH := Finset.disjoint_left.mpr fun x hxL hxH => by
        simp only [SL, SH, Finset.mem_filter] at hxL hxH; omega
      have ha_not : a + 1 ∉ SL ∪ SH := by
        simp only [SL, SH, Finset.mem_union, Finset.mem_filter]; omega
      have hcards : 1 + SL.card + SH.card = 2 * i + 1 := by
        have hc := congrArg Finset.card hSτ_eq
        rw [Finset.card_insert_of_notMem ha_not, Finset.card_union_of_disjoint hdisj_LH,
            List.toFinset_card_of_nodup hτ_nd, hτ_len] at hc
        omega
      have hSμ_eq : U \ mkSτ SL SH = μ.toFinset := by
        rw [hSτ_eq]
        ext x
        simp only [U, Finset.mem_sdiff, List.mem_toFinset, ← hperm.mem_iff, List.mem_append]
        constructor
        · rintro ⟨hxτ | hxμ, hnot⟩
          · exact absurd hxτ hnot
          · exact hxμ
        · intro hxμ
          exact ⟨Or.inr hxμ, fun hxτ => hdisj_list x hxτ x hxμ rfl⟩
      simp only [Dom, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
        lonelyStartOn, lonelyAllOn, Finset.mem_filter, mem_toList_permutations_iff]
      refine ⟨by omega, by omega, ⟨hSL_sub, trivial⟩, ⟨hSH_sub, by omega⟩, ?_, ?_⟩
      · rw [hSτ_eq]
        exact ⟨⟨hτ_nd, fun x => (List.mem_toFinset).symm⟩, hhead, hτ⟩
      · rw [hSμ_eq]
        exact ⟨⟨hμ_nd, fun x => (List.mem_toFinset).symm⟩, hμ⟩
    · rintro ⟨i, p, SL, SH, τ, μ⟩ hx
      simp only [Dom, Finset.mem_sigma, Finset.mem_range, lonelyStartOn, Finset.mem_filter,
        mem_toList_permutations_iff] at hx
      obtain ⟨hi, hp, hSL, hSH, ⟨⟨hτ_nd, hτ_mem⟩, _, _⟩, _⟩ := hx
      obtain ⟨_, hcard_Sτ, hfL, hfH, _⟩ := hSτ_props hi hp hSL hSH
      obtain ⟨_, hSL_card⟩ := Finset.mem_powersetCard.mp hSL
      have hτ_set : τ.toFinset = mkSτ SL SH := by
        ext x; simp [hτ_mem]
      have hτ_len : τ.length = 2 * i + 1 := by
        rw [← List.toFinset_card_of_nodup hτ_nd, hτ_set, hcard_Sτ]
      dsimp only
      have hi_eq : τ.length / 2 = i := by rw [hτ_len]; omega
      have hL_eq : τ.toFinset.filter (· < a + 1) = SL := by rw [hτ_set, hfL]
      have hH_eq : τ.toFinset.filter (a + 1 < ·) = SH := by rw [hτ_set, hfH]
      have hp_eq : (τ.toFinset.filter (· < a + 1)).card = p := by rw [hL_eq, hSL_card]
      exact congrArg₂ Sigma.mk hi_eq (congrArg₂ Sigma.mk hp_eq (congrArg₂ Sigma.mk hL_eq (congrArg₂ Sigma.mk hH_eq rfl)))
    · rintro ⟨τ, μ⟩ _; rfl
  rw [← hbij]
  simp only [Dom, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro p hp
  have hp' := Finset.mem_range.mp hp
  have hinner : ∀ SL ∈ Low.powersetCard p, ∀ SH ∈ High.powersetCard (2 * i - p),
      ∑ _x ∈ lonelyStartOn (mkSτ SL SH) (a + 1), (lonelyAllOn (U \ mkSτ SL SH)).card =
      (lonelyStartSet i p).card * (lonelyAllSet (k - i)).card := by
    intro SL hSL SH hSH
    obtain ⟨_, hcτ, hfL, _, hcμ⟩ := hSτ_props hi' hp' hSL hSH
    obtain ⟨_, hSL_card⟩ := Finset.mem_powersetCard.mp hSL
    rw [Finset.sum_const, smul_eq_mul,
        lonelyStartOn_card hcτ (Finset.mem_insert_self _ _), hfL, hSL_card,
        lonelyAllOn_card hcμ]
  have hSH_sum : ∀ SL ∈ Low.powersetCard p,
      ∑ SH ∈ High.powersetCard (2 * i - p),
        ∑ _x ∈ lonelyStartOn (mkSτ SL SH) (a + 1), (lonelyAllOn (U \ mkSτ SL SH)).card =
      (2 * k + 1 - a).choose (2 * i - p) * ((lonelyStartSet i p).card * (lonelyAllSet (k - i)).card) := by
    intro SL hSL
    rw [Finset.sum_congr rfl (hinner SL hSL), Finset.sum_const, smul_eq_mul,
        Finset.card_powersetCard]
    have hcH : High.card = 2 * k + 1 - a := by
      simp [High, List.toFinset_card_of_nodup List.nodup_range']
    rw [hcH]
  rw [Finset.sum_congr rfl hSH_sum, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  have hcL : Low.card = a := by
    simp [Low, List.toFinset_card_of_nodup List.nodup_range']
  rw [hcL]; ring

theorem badPairsSet_card (k a : ℕ) (ha : a ≤ 2 * k + 1) :
    (badPairsSet k a).card =
      ∑ i ∈ Finset.range (k + 1),
        ∑ p ∈ Finset.range (2 * i + 1),
        ∑ q ∈ Finset.range (2 * (k - i) + 1),
          (if a ≤ 2 * i + q then a.choose p * (2 * i + q - a).choose (2 * i - p) else 0) *
          (lonelyStartSet i p).card * (lonelyStartSet (k - i) q).card := by
  classical
  let U := (List.range' 1 (2 * k + 2)).toFinset
  let Low := (List.range' 1 a).toFinset
  let Mid (i q : ℕ) := (List.range' (a + 2) (2 * i + q - a)).toFinset
  let mkSτ (SL SM : Finset ℕ) : Finset ℕ := insert (a + 1) (SL ∪ SM)
  let Dom := (Finset.range (k + 1)).sigma fun i =>
    (Finset.range (2 * i + 1)).sigma fun p =>
    (Finset.range (2 * (k - i) + 1)).sigma fun q =>
    (if a ≤ 2 * i + q then Low.powersetCard p else ∅).sigma fun SL =>
    ((Mid i q).powersetCard (2 * i - p)).sigma fun SM =>
    (lonelyStartOn (mkSτ SL SM) (a + 1)).sigma fun _ =>
    lonelyStartOn (U \ mkSτ SL SM) (2 * i + 2 + q)
  have hSτ_props : ∀ {i p q : ℕ} {SL SM : Finset ℕ},
      i < k + 1 → p < 2 * i + 1 → q < 2 * (k - i) + 1 → a ≤ 2 * i + q →
      SL ∈ Low.powersetCard p → SM ∈ (Mid i q).powersetCard (2 * i - p) →
      mkSτ SL SM ⊆ U ∧ (mkSτ SL SM).card = 2 * i + 1 ∧
      (mkSτ SL SM).filter (· < a + 1) = SL ∧
      (mkSτ SL SM).filter (a + 1 < ·) = SM ∧
      (U \ mkSτ SL SM).card = 2 * (k - i) + 1 ∧
      2 * i + 2 + q ∈ U \ mkSτ SL SM ∧
      (∀ x ∈ mkSτ SL SM, x < 2 * i + 2 + q) ∧
      ((U \ mkSτ SL SM).filter (· < 2 * i + 2 + q)).card = q := by
    intro i p q SL SM hi hp hq haq hSL hSM
    obtain ⟨hSL_sub, hSL_card⟩ := Finset.mem_powersetCard.mp hSL
    obtain ⟨hSM_sub, hSM_card⟩ := Finset.mem_powersetCard.mp hSM
    have hdisj : Disjoint SL SM := Finset.disjoint_left.mpr fun x hxL hxM => by
      have h1 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSL_sub hxL))
      have h2 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSM_sub hxM))
      omega
    have ha_not : a + 1 ∉ SL ∪ SM := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hxL | hxM
      · have h1 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSL_sub hxL)); omega
      · have h2 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSM_sub hxM)); omega
    have hall_lt : ∀ x ∈ mkSτ SL SM, x < 2 * i + 2 + q := by
      intro x hx
      simp only [mkSτ, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hxL | hxM
      · omega
      · have h1 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSL_sub hxL)); omega
      · have h2 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSM_sub hxM)); omega
    have hsub_U : mkSτ SL SM ⊆ U := by
      intro x hx
      simp only [mkSτ, Finset.mem_insert, Finset.mem_union] at hx
      simp only [U, List.mem_toFinset, List.mem_range'_1]
      rcases hx with rfl | hxL | hxM
      · omega
      · have h1 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSL_sub hxL)); omega
      · have h2 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSM_sub hxM)); omega
    have hcard_Sτ : (mkSτ SL SM).card = 2 * i + 1 := by
      dsimp only [mkSτ]
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_union_of_disjoint hdisj,
          hSL_card, hSM_card]
      omega
    have hfL : (mkSτ SL SM).filter (· < a + 1) = SL := by
      ext x
      simp only [mkSτ, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hxL | hxM, hlt⟩
        · omega
        · exact hxL
        · have h2 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSM_sub hxM)); omega
      · intro hxL
        have h1 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSL_sub hxL))
        exact ⟨Or.inr (Or.inl hxL), by omega⟩
    have hfM : (mkSτ SL SM).filter (a + 1 < ·) = SM := by
      ext x
      simp only [mkSτ, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hxL | hxM, hgt⟩
        · omega
        · have h1 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSL_sub hxL)); omega
        · exact hxM
      · intro hxM
        have h2 := List.mem_range'_1.mp (List.mem_toFinset.mp (hSM_sub hxM))
        exact ⟨Or.inr (Or.inr hxM), by omega⟩
    have hcard_U : U.card = 2 * k + 2 := by
      simp [U, List.toFinset_card_of_nodup List.nodup_range']
    have hcard_Sμ : (U \ mkSτ SL SM).card = 2 * (k - i) + 1 := by
      have hu : U \ mkSτ SL SM ∪ mkSτ SL SM = U := Finset.sdiff_union_of_subset hsub_U
      have hcu := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint Finset.sdiff_disjoint, hcard_Sτ, hcard_U] at hcu
      omega
    have hy_in : 2 * i + 2 + q ∈ U \ mkSτ SL SM := by
      rw [Finset.mem_sdiff]
      refine ⟨?_, fun h => Nat.lt_irrefl _ (hall_lt _ h)⟩
      simp only [U, List.mem_toFinset, List.mem_range'_1]; omega
    have hq_rank : ((U \ mkSτ SL SM).filter (· < 2 * i + 2 + q)).card = q := by
      have hunion : (U \ mkSτ SL SM).filter (· < 2 * i + 2 + q) ∪ mkSτ SL SM =
          (List.range' 1 (2 * i + 1 + q)).toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, U,
          List.mem_toFinset, List.mem_range'_1]
        constructor
        · rintro (⟨⟨hxU, _⟩, hlt⟩ | hxτ)
          · omega
          · have h1 := List.mem_range'_1.mp (List.mem_toFinset.mp (hsub_U hxτ))
            have h2 := hall_lt x hxτ
            omega
        · intro hx
          by_cases hxτ : x ∈ mkSτ SL SM
          · exact Or.inr hxτ
          · exact Or.inl ⟨⟨by omega, hxτ⟩, by omega⟩
      have hd_filt : Disjoint ((U \ mkSτ SL SM).filter (· < 2 * i + 2 + q)) (mkSτ SL SM) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx2
      have hcu := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd_filt, hcard_Sτ,
          List.toFinset_card_of_nodup List.nodup_range', List.length_range'] at hcu
      omega
    exact ⟨hsub_U, hcard_Sτ, hfL, hfM, hcard_Sμ, hy_in, hall_lt, hq_rank⟩
  have hbij : Dom.card = (badPairsSet k a).card := by
    refine Finset.card_bij'
      (fun x _ => (x.2.2.2.2.2.1, x.2.2.2.2.2.2))
      (fun pair _ =>
        ⟨pair.1.length / 2, (pair.1.toFinset.filter (· < a + 1)).card,
          (pair.2.toFinset.filter (· < pair.2.headI)).card,
          pair.1.toFinset.filter (· < a + 1), pair.1.toFinset.filter (a + 1 < ·),
          pair.1, pair.2⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨i, p, q, SL, SM, τ, μ⟩ hx
      simp only [Dom, Finset.mem_sigma, Finset.mem_range, lonelyStartOn, Finset.mem_filter,
        mem_toList_permutations_iff] at hx
      obtain ⟨hi, hp, hq, hSL_ite, hSM, ⟨⟨hτ_nd, hτ_mem⟩, hτ_head, hτ_lon⟩,
        ⟨hμ_nd, hμ_mem⟩, hμ_head, hμ_lon⟩ := hx
      have haq : a ≤ 2 * i + q := by
        by_contra hnot; rw [ite_eq_right hnot] at hSL_ite; exact Finset.notMem_empty _ hSL_ite
      rw [ite_eq_left haq] at hSL_ite
      obtain ⟨hsub_U, _, _, _, _, _, hall_lt, _⟩ := hSτ_props hi hp hq haq hSL_ite hSM
      simp only [badPairsSet, Finset.mem_filter, mem_allPairsSet]
      have hnd_app : (τ ++ μ).Nodup := List.nodup_append.mpr
        ⟨hτ_nd, hμ_nd, fun x hx y hy heq => by
          subst heq
          exact (Finset.mem_sdiff.mp ((hμ_mem x).mp hy)).2 ((hτ_mem x).mp hx)⟩
      have hperm_app : (τ ++ μ).Perm (List.range' 1 (2 * k + 2)) := by
        rw [List.perm_ext_iff_of_nodup hnd_app List.nodup_range']
        intro x
        rw [List.mem_append, hτ_mem, hμ_mem, ← List.mem_toFinset (l := List.range' 1 (2 * k + 2))]
        change x ∈ mkSτ SL SM ∨ x ∈ U \ mkSτ SL SM ↔ x ∈ U
        rw [← Finset.mem_union, Finset.union_comm, Finset.sdiff_union_of_subset hsub_U]
      have hμ_hI : μ.headI = 2 * i + 2 + q := by
        cases μ with
        | nil => exact absurd rfl hμ_lon.ne_nil
        | cons y ys =>
          simp only [List.head?_cons, Option.some.injEq] at hμ_head
          exact hμ_head
      refine ⟨⟨hperm_app, hτ_head, hτ_lon, hμ_lon⟩, ?_⟩
      rintro ⟨x, hx, hgt⟩
      rw [hμ_hI] at hgt
      exact Nat.lt_irrefl _ (lt_trans (hall_lt x ((hτ_mem x).mp hx)) hgt)
    · rintro ⟨τ, μ⟩ hp
      simp only [badPairsSet, Finset.mem_filter, mem_allPairsSet] at hp
      obtain ⟨⟨hperm, hhead, hτ, hμ⟩, hnot_gt⟩ := hp
      have hnd : (τ ++ μ).Nodup := hperm.nodup_iff.mpr List.nodup_range'
      obtain ⟨hτ_nd, hμ_nd, hdisj_list⟩ := List.nodup_append.mp hnd
      have hodd1 := hτ.length_odd
      have hodd2 := hμ.length_odd
      have hlen : τ.length + μ.length = 2 * k + 2 := by
        have := hperm.length_eq; simp at this; omega
      set i := τ.length / 2
      have hτ_len : τ.length = 2 * i + 1 := by omega
      have hμ_len : μ.length = 2 * (k - i) + 1 := by omega
      have ha_mem : a + 1 ∈ τ := by
        cases τ with
        | nil => exact absurd rfl hτ.ne_nil
        | cons t ts =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead; exact List.mem_cons_self
      have hy_mem : μ.headI ∈ μ := by
        cases μ with
        | nil => exact absurd rfl hμ.ne_nil
        | cons y ys => exact List.mem_cons_self
      have hμ_h_eq : μ.head? = some μ.headI := by
        cases μ with
        | nil => exact absurd rfl hμ.ne_nil
        | cons y ys => rfl
      have hall_lt : ∀ x ∈ τ, x < μ.headI := by
        intro x hx
        have hle : x ≤ μ.headI := Nat.le_of_not_lt fun h => hnot_gt ⟨x, hx, h⟩
        have hne : x ≠ μ.headI := hdisj_list x hx _ hy_mem
        omega
      set q := (μ.toFinset.filter (· < μ.headI)).card
      have hq_le : q ≤ 2 * (k - i) := by
        have hsub : μ.toFinset.filter (· < μ.headI) ⊆ μ.toFinset.erase μ.headI := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
          exact ⟨by omega, hx.1⟩
        have hc := (Finset.card_le_card hsub).trans
          (by rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hy_mem),
                  List.toFinset_card_of_nodup hμ_nd, hμ_len])
        omega
      have hy_val : μ.headI = 2 * i + 2 + q := by
        have hy_range := List.mem_range'_1.mp (hperm.subset (List.mem_append_right _ hy_mem))
        have hunion : (μ.toFinset.filter (· < μ.headI)) ∪ τ.toFinset =
            (List.range' 1 (μ.headI - 1)).toFinset := by
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_range'_1]
          constructor
          · rintro (⟨hxμ, hlt⟩ | hxτ)
            · have hxU := List.mem_range'_1.mp (hperm.subset (List.mem_append_right _ hxμ)); omega
            · have hxU := List.mem_range'_1.mp (hperm.subset (List.mem_append_left _ hxτ))
              have hlt := hall_lt x hxτ; omega
          · intro hx
            have hx_in : x ∈ List.range' 1 (2 * k + 2) := List.mem_range'_1.mpr (by omega)
            rcases List.mem_append.mp (hperm.symm.subset hx_in) with hxτ | hxμ
            · exact Or.inr hxτ
            · exact Or.inl ⟨hxμ, by omega⟩
        have hd_u : Disjoint (μ.toFinset.filter (· < μ.headI)) τ.toFinset :=
          Finset.disjoint_left.mpr fun x hx1 hx2 =>
            hdisj_list x (List.mem_toFinset.mp hx2) x
              (List.mem_toFinset.mp (Finset.mem_filter.mp hx1).1) rfl
        have hcu := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hd_u, List.toFinset_card_of_nodup hτ_nd, hτ_len,
            List.toFinset_card_of_nodup List.nodup_range', List.length_range'] at hcu
        change q + (2 * i + 1) = μ.headI - 1 at hcu
        omega
      have haq : a ≤ 2 * i + q := by
        have := hall_lt (a + 1) ha_mem; omega
      set SL := τ.toFinset.filter (· < a + 1)
      set SM := τ.toFinset.filter (a + 1 < ·)
      have hSτ_eq : mkSτ SL SM = τ.toFinset := by
        ext x
        simp only [mkSτ, SL, SM, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          List.mem_toFinset]
        constructor
        · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
          · exact ha_mem
          · exact hx
          · exact hx
        · intro hx
          rcases lt_trichotomy x (a + 1) with h1 | rfl | h2
          · exact Or.inr (Or.inl ⟨hx, h1⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hx, h2⟩)
      have hSL_sub : SL ⊆ Low := by
        intro x hx
        simp only [SL, Finset.mem_filter, List.mem_toFinset] at hx
        have hxU := List.mem_range'_1.mp (hperm.subset (List.mem_append_left _ hx.1))
        simp only [Low, List.mem_toFinset, List.mem_range'_1]; omega
      have hSM_sub : SM ⊆ Mid i q := by
        intro x hx
        simp only [SM, Finset.mem_filter, List.mem_toFinset] at hx
        have hlt := hall_lt x hx.1
        simp only [Mid, List.mem_toFinset, List.mem_range'_1]; omega
      have hdisj_LM : Disjoint SL SM := Finset.disjoint_left.mpr fun x hxL hxM => by
        simp only [SL, SM, Finset.mem_filter] at hxL hxM; omega
      have ha_not : a + 1 ∉ SL ∪ SM := by
        simp only [SL, SM, Finset.mem_union, Finset.mem_filter]; omega
      have hcards : 1 + SL.card + SM.card = 2 * i + 1 := by
        have hc := congrArg Finset.card hSτ_eq
        rw [Finset.card_insert_of_notMem ha_not, Finset.card_union_of_disjoint hdisj_LM,
            List.toFinset_card_of_nodup hτ_nd, hτ_len] at hc
        omega
      have hSμ_eq : U \ mkSτ SL SM = μ.toFinset := by
        rw [hSτ_eq]
        ext x
        simp only [U, Finset.mem_sdiff, List.mem_toFinset, ← hperm.mem_iff, List.mem_append]
        constructor
        · rintro ⟨hxτ | hxμ, hnot⟩
          · exact absurd hxτ hnot
          · exact hxμ
        · intro hxμ
          exact ⟨Or.inr hxμ, fun hxτ => hdisj_list x hxτ x hxμ rfl⟩
      simp only [Dom, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
        lonelyStartOn, Finset.mem_filter, mem_toList_permutations_iff]
      refine ⟨by omega, by omega, by omega, ?_, ⟨hSM_sub, by omega⟩, ?_, ?_⟩
      · rw [ite_eq_left haq, Finset.mem_powersetCard]; exact ⟨hSL_sub, rfl⟩
      · rw [hSτ_eq]
        exact ⟨⟨hτ_nd, fun x => (List.mem_toFinset).symm⟩, hhead, hτ⟩
      · rw [hSμ_eq, ← hy_val]
        exact ⟨⟨hμ_nd, fun x => (List.mem_toFinset).symm⟩, hμ_h_eq, hμ⟩
    · rintro ⟨i, p, q, SL, SM, τ, μ⟩ hx
      simp only [Dom, Finset.mem_sigma, Finset.mem_range, lonelyStartOn, Finset.mem_filter,
        mem_toList_permutations_iff] at hx
      obtain ⟨hi, hp, hq, hSL_ite, hSM, ⟨⟨hτ_nd, hτ_mem⟩, _, _⟩, ⟨hμ_nd, hμ_mem⟩, hμ_head, hμ_lon⟩ := hx
      have haq : a ≤ 2 * i + q := by
        by_contra hnot; rw [ite_eq_right hnot] at hSL_ite; exact Finset.notMem_empty _ hSL_ite
      rw [ite_eq_left haq] at hSL_ite
      obtain ⟨_, hcard_Sτ, hfL, hfM, _, _, _, hq_rank⟩ := hSτ_props hi hp hq haq hSL_ite hSM
      obtain ⟨_, hSL_card⟩ := Finset.mem_powersetCard.mp hSL_ite
      have hτ_set : τ.toFinset = mkSτ SL SM := by ext x; simp [hτ_mem]
      have hμ_set : μ.toFinset = U \ mkSτ SL SM := by ext x; simp [hμ_mem]
      have hμ_hI : μ.headI = 2 * i + 2 + q := by
        cases μ with
        | nil => exact absurd rfl hμ_lon.ne_nil
        | cons y ys =>
          simp only [List.head?_cons, Option.some.injEq] at hμ_head
          exact hμ_head
      have hτ_len : τ.length = 2 * i + 1 := by
        rw [← List.toFinset_card_of_nodup hτ_nd, hτ_set, hcard_Sτ]
      dsimp only
      have hi_eq : τ.length / 2 = i := by rw [hτ_len]; omega
      have hL_eq : τ.toFinset.filter (· < a + 1) = SL := by rw [hτ_set, hfL]
      have hM_eq : τ.toFinset.filter (a + 1 < ·) = SM := by rw [hτ_set, hfM]
      have hp_eq : (τ.toFinset.filter (· < a + 1)).card = p := by rw [hL_eq, hSL_card]
      have hq_eq : (μ.toFinset.filter (· < μ.headI)).card = q := by
        rw [hμ_set, hμ_hI, hq_rank]
      exact congrArg₂ Sigma.mk hi_eq (congrArg₂ Sigma.mk hp_eq (congrArg₂ Sigma.mk hq_eq (congrArg₂ Sigma.mk hL_eq (congrArg₂ Sigma.mk hM_eq rfl))))
    · rintro ⟨τ, μ⟩ _; rfl
  rw [← hbij]
  simp only [Dom, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro i hi
  have hi' := Finset.mem_range.mp hi
  apply Finset.sum_congr rfl; intro p hp
  have hp' := Finset.mem_range.mp hp
  apply Finset.sum_congr rfl; intro q hq
  have hq' := Finset.mem_range.mp hq
  by_cases haq : a ≤ 2 * i + q
  · rw [ite_eq_left haq, ite_eq_left haq]
    have hinner : ∀ SL ∈ Low.powersetCard p, ∀ SM ∈ (Mid i q).powersetCard (2 * i - p),
        ∑ _x ∈ lonelyStartOn (mkSτ SL SM) (a + 1),
          (lonelyStartOn (U \ mkSτ SL SM) (2 * i + 2 + q)).card =
        (lonelyStartSet i p).card * (lonelyStartSet (k - i) q).card := by
      intro SL hSL SM hSM
      obtain ⟨_, hcτ, hfL, _, hcμ, hy_in, _, hq_rank⟩ := hSτ_props hi' hp' hq' haq hSL hSM
      obtain ⟨_, hSL_card⟩ := Finset.mem_powersetCard.mp hSL
      rw [Finset.sum_const, smul_eq_mul,
          lonelyStartOn_card hcτ (Finset.mem_insert_self _ _), hfL, hSL_card,
          lonelyStartOn_card hcμ hy_in, hq_rank]
    have hSM_sum : ∀ SL ∈ Low.powersetCard p,
        ∑ SM ∈ (Mid i q).powersetCard (2 * i - p),
          ∑ _x ∈ lonelyStartOn (mkSτ SL SM) (a + 1),
            (lonelyStartOn (U \ mkSτ SL SM) (2 * i + 2 + q)).card =
        (2 * i + q - a).choose (2 * i - p) *
          ((lonelyStartSet i p).card * (lonelyStartSet (k - i) q).card) := by
      intro SL hSL
      rw [Finset.sum_congr rfl (hinner SL hSL), Finset.sum_const, smul_eq_mul,
          Finset.card_powersetCard]
      have hcM : (Mid i q).card = 2 * i + q - a := by
        simp [Mid, List.toFinset_card_of_nodup List.nodup_range']
      rw [hcM]
    rw [Finset.sum_congr rfl hSM_sum, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
    have hcL : Low.card = a := by
      simp [Low, List.toFinset_card_of_nodup List.nodup_range']
    rw [hcL]; ring
  · rw [ite_eq_right haq, ite_eq_right haq]
    simp

/-- Bridge #2: Exact equality between `(lonelyStartSet k a).card` and `quotientRow k a` for all `a ≤ 2*k`. -/
theorem lonelyStartSet_card_eq_quotientRow :
    ∀ (k a : ℕ), a ≤ 2 * k → ((lonelyStartSet k a).card : ℤ) = LassalleRefinement.quotientRow k a := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      intro a ha
      have ha0 : a = 0 := by omega
      subst ha0
      rw [lonelyStartSet_zero_zero_card, LassalleRefinement.quotientRow_zero_zero]
      rfl
    | succ k' =>
      intro a ha
      by_cases ha_top : a = 2 * k' + 2
      · subst ha_top
        rw [lonelyStartSet_right_empty k', Finset.card_empty, Nat.cast_zero,
            show 2 * k' + 2 = 2 * (k' + 1) by omega]
        exact (LassalleRefinement.quotientRow_right_zero k').symm
      · have ha_le : a ≤ 2 * k' + 1 := by omega
        have hsum_gb := congrArg (fun x : ℕ => (x : ℤ)) (goodPairs_add_badPairs_card k' a)
        push_cast at hsum_gb
        rw [goodPairsSet_card_eq_lonelyStartSet k' a] at hsum_gb
        have hlhs : ((lonelyStartSet (k' + 1) a).card : ℤ) =
            ((allPairsSet k' a).card : ℤ) - ((badPairsSet k' a).card : ℤ) := by linarith
        rw [hlhs, allPairsSet_card k' a ha_le, badPairsSet_card k' a ha_le,
            LassalleRefinement.quotientRow_succ_recurrence k' a ha_le]
        push_cast
        refine congrArg₂ HSub.hSub ?_ ?_
        · apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_range.mp hi
          refine congrArg₂ HMul.hMul ?_ ?_
          · apply Finset.sum_congr rfl; intro p hp
            have hp' := Finset.mem_range.mp hp
            rw [ih i (by omega) p (by omega)]
          · rw [lonelyAllSet_card_eq_sum (k' - i), Nat.cast_sum]
            unfold LassalleRefinement.rowSumQ
            apply Finset.sum_congr rfl; intro t ht
            have ht' := Finset.mem_range.mp ht
            exact ih (k' - i) (by omega) t (by omega)
        · apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_range.mp hi
          apply Finset.sum_congr rfl; intro p hp
          have hp' := Finset.mem_range.mp hp
          apply Finset.sum_congr rfl; intro q hq
          have hq' := Finset.mem_range.mp hq
          rw [ih i (by omega) p (by omega), ih (k' - i) (by omega) q (by omega)]

/-- Exact match: `(combA k (a + 1) : ℤ) = quotientRow k a` for all `a ≤ 2 * k`. -/
theorem combA_eq_quotientRow (k a : ℕ) (ha : a ≤ 2 * k) :
    (combA k (a + 1) : ℤ) = LassalleRefinement.quotientRow k a := by
  rw [combA_eq_lonelyStartSet_card]
  exact lonelyStartSet_card_eq_quotientRow k a ha

end LassalleCombBridge
