import Conjectures.PureOUnimodality.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Adding one quartic

Sections 2 and 4 of the written proof: Table 1, Lemma 1 and Lemma 3. The weight `om` is twice the
weight `ω` of the text, so that all values are integers.
-/

namespace PureOUnimodality

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- All members have degree four. -/
def Quartics (S : Finset (Multiset V)) : Prop := ∀ w ∈ S, w.card = 4

/-- `λ(S) = 3c - 2p`. -/
def lam (S : Finset (Multiset V)) : ℤ := 3 * (sh S).card - 2 * (sh (sh S)).card

/-- `2 ω(S) = 6p + 4s - 10c - ℓ`. -/
def om (S : Finset (Multiset V)) : ℤ :=
  ∑ u ∈ sh (sh S), wt u + 4 * S.card - 10 * (sh S).card

/-- A nonempty set of quartics in which every cubic divides at least two members. -/
def Robust (S : Finset (Multiset V)) : Prop :=
  S.Nonempty ∧ ∀ m ∈ sh S, ∃ v v', v ≠ v' ∧ v ::ₘ m ∈ S ∧ v' ::ₘ m ∈ S

/-- `S` contains a robust subset. Otherwise it is called peelable. -/
def HasRobust (S : Finset (Multiset V)) : Prop := ∃ R ⊆ S, Robust R

theorem HasRobust.mono {S T : Finset (Multiset V)} (h : S ⊆ T) (hS : HasRobust S) :
    HasRobust T := by
  obtain ⟨R, h1, h2⟩ := hS
  exact ⟨R, h1.trans h, h2⟩

set_option maxRecDepth 100000 in
/-- Table 1 of the text, with the estimates that are derived from it. -/
theorem table_one : ∀ a b c d : Fin 4, a ≤ b → b ≤ c → c ≤ d →
    ∀ J ∈ (sh {({a, b, c, d} : Multiset (Fin 4))}).powerset,
    2 * ((lost {a, b, c, d} J).card : ℤ) ≤ 3 * J.card ∧ (J ≠ ∅ → ∀ G ∈ J.powerset,
      4 * (G.card : ℤ) + 4 + ∑ u ∈ lost {a, b, c, d} J, (wt u - if u ∈ sh G then 4 else 0)
        ≤ 10 * J.card) := by
  decide +kernel

theorem sh_ren_mem {W : Type*} [DecidableEq W] (f : V ↪ W) (G : Finset (Multiset V))
    (u : Multiset V) : ren f u ∈ sh (G.map (ren f)) ↔ u ∈ sh G := by
  rw [sh_map]
  exact Finset.mem_map' _

theorem table_one' [Fintype V] (hV : 4 ≤ Fintype.card V) (w : Multiset V) (hw : w.card = 4)
    (J : Finset (Multiset V)) (hJ : J ⊆ sh {w}) :
    2 * ((lost w J).card : ℤ) ≤ 3 * J.card ∧ (J ≠ ∅ → ∀ G ⊆ J,
      4 * (G.card : ℤ) + 4 + ∑ u ∈ lost w J, (wt u - if u ∈ sh G then 4 else 0)
        ≤ 10 * J.card) := by
  obtain ⟨f, w0, rfl⟩ := exists_ren hV w hw.le
  rw [← Finset.map_singleton, sh_map] at hJ
  obtain ⟨J0, hJ0, rfl⟩ := subset_map_ex hJ
  obtain ⟨a, b, c, d, h1, h2, h3, rfl⟩ := exists_sorted w0 (by simpa using hw)
  have key := table_one a b c d h1 h2 h3 J0 (mem_powerset.2 hJ0)
  rw [lost_map, card_map, card_map]
  refine ⟨key.1, fun hne G hG => ?_⟩
  obtain ⟨G0, hG0, rfl⟩ := subset_map_ex hG
  have := key.2 (by rintro rfl; simp at hne) G0 (mem_powerset.2 hG0)
  rw [sum_map, card_map]
  simpa only [wt_map, sh_ren_mem] using this

section step

variable {S : Finset (Multiset V)} {w : Multiset V}

theorem sh_erase_union (hw : w ∈ S) : sh S = sh (S.erase w) ∪ (sh {w} \ sh (S.erase w)) := by
  rw [union_sdiff_self_eq_union, ← sh_union]
  congr 1
  ext u
  simp only [mem_union, mem_erase, mem_singleton]
  by_cases h : u = w <;> simp [h, hw]

theorem sdiff_subset_lost (hw : w ∈ S) :
    sh (sh S) \ sh (sh (S.erase w)) ⊆ lost w (sh {w} \ sh (S.erase w)) := by
  intro u hu
  rw [mem_sdiff] at hu
  rw [sh_erase_union hw, sh_union, mem_union] at hu
  have h1 := hu.1.resolve_left hu.2
  refine mem_filter.2 ⟨sh_mono sdiff_subset h1, fun m hm hum => mem_sdiff.2 ⟨hm, fun hm' => ?_⟩⟩
  exact hu.2 (sh_mono (singleton_subset_iff.2 hm') hum)

theorem wt_pos (u : Multiset V) : 5 ≤ wt u := by unfold wt; split_ifs <;> norm_num

/-- The change of the counts when `w` is removed. -/
theorem erase_counts (hw : w ∈ S) :
    (S.card : ℤ) = (S.erase w).card + 1 ∧
    ((sh S).card : ℤ) = (sh (S.erase w)).card + (sh {w} \ sh (S.erase w)).card ∧
    ((sh (sh S)).card : ℤ) = (sh (sh (S.erase w))).card +
      (sh (sh S) \ sh (sh (S.erase w))).card ∧
    ∑ u ∈ sh (sh S), wt u = ∑ u ∈ sh (sh (S.erase w)), wt u +
      ∑ u ∈ sh (sh S) \ sh (sh (S.erase w)), wt u := by
  have hs := sh_mono (sh_mono (erase_subset w S))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := card_erase_add_one hw
    omega
  · conv_lhs => rw [sh_erase_union hw, card_union_of_disjoint disjoint_sdiff]
    push_cast; rfl
  · have := card_sdiff_add_card_eq_card hs
    omega
  · rw [← sum_sdiff hs, add_comm]

end step

variable [Fintype V] {S : Finset (Multiset V)}

theorem Quartics.mono {T : Finset (Multiset V)} (h : Quartics T) (hS : S ⊆ T) : Quartics S :=
  fun w hw => h w (hS hw)

/-- Lemma 1. -/
theorem lam_mono (hV : 4 ≤ Fintype.card V) {S T : Finset (Multiset V)} (hT : Quartics T)
    (h : S ⊆ T) : lam S ≤ lam T := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
  rcases eq_or_ne S T with rfl | hne
  · exact le_rfl
  obtain ⟨w, hw, hwS⟩ := Finset.exists_of_ssubset (h.ssubset_of_ne hne)
  refine (ih _ (hn ▸ card_erase_lt_of_mem hw) (hT.mono (erase_subset _ _))
    (subset_erase.2 ⟨h, hwS⟩) rfl).trans ?_
  have h1 := (table_one' hV w (hT w hw) (sh {w} \ sh (T.erase w)) sdiff_subset).1
  have h2 := card_le_card (sdiff_subset_lost hw)
  have h3 := erase_counts hw
  unfold lam
  omega

theorem sum_sub_le {U L : Finset (Multiset V)} (h : U ⊆ L) (G : Finset (Multiset V)) :
    ∑ u ∈ U, (wt u - if u ∈ sh G then 4 else 0) ≤ ∑ u ∈ L, (wt u - if u ∈ sh G then 4 else 0) :=
  sum_le_sum_of_subset_of_nonneg h fun u _ _ => by
    have := wt_pos u
    split_ifs <;> omega

/-- Lemma 3 (i). -/
theorem om_le_erase (hV : 4 ≤ Fintype.card V) (hS : Quartics S) {w : Multiset V} (hw : w ∈ S)
    (hJ : sh {w} \ sh (S.erase w) ≠ ∅) : om S ≤ om (S.erase w) := by
  have h1 := (table_one' hV w (hS w hw) _ sdiff_subset).2 hJ ∅ (empty_subset _)
  have h2 := sum_sub_le (sdiff_subset_lost hw) ∅
  obtain ⟨h3, h4, -, h5⟩ := erase_counts hw
  simp only [sh_empty, notMem_empty, ite_false, sub_zero, card_empty] at h1 h2
  unfold om
  push_cast at h1
  omega

/-- A nonempty set that is not robust has a member with a private cubic. -/
theorem exists_private (hne : S.Nonempty) (h : ¬ Robust S) :
    ∃ w ∈ S, sh {w} \ sh (S.erase w) ≠ ∅ := by
  simp only [Robust, hne, true_and, not_forall] at h
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨v, hv⟩ := mem_sh.1 hm
  refine ⟨_, hv, nonempty_iff_ne_empty.1 ⟨m, mem_sdiff.2 ⟨mem_sh.2 ⟨v, mem_singleton_self _⟩,
    fun hm' => h ?_⟩⟩⟩
  obtain ⟨v', hv'⟩ := mem_sh.1 hm'
  rw [mem_erase] at hv'
  exact ⟨v, v', fun h => hv'.1 (by rw [h]), hv, hv'.2⟩

/-- Lemma 3 (ii). -/
theorem om_le_of_peelable (hV : 4 ≤ Fintype.card V) (hS : Quartics S) (hP : ¬ HasRobust S)
    (G : Finset (Multiset V)) (hG : G ⊆ sh S) :
    om S ≤ -4 * ((G.card : ℤ) - (sh G).card) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S G with
  | _ n ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain rfl : G = ∅ := by simpa using hG
    simp [om]
  obtain ⟨w, hw, hJ⟩ := exists_private hne fun h => hP ⟨S, Subset.rfl, h⟩
  set J := sh {w} \ sh (S.erase w) with hJdef
  have hG' : G \ J ⊆ sh (S.erase w) := fun m hm => by
    have h1 := hG (mem_sdiff.1 hm).1
    rw [sh_erase_union hw, mem_union] at h1
    exact h1.resolve_right (mem_sdiff.1 hm).2
  have h1 := ih _ (hn ▸ card_erase_lt_of_mem hw) (hS.mono (erase_subset _ _))
    (fun h => hP (h.mono (erase_subset _ _))) (G \ J) hG' rfl
  have h2 := (table_one' hV w (hS w hw) J sdiff_subset).2 hJ (G ∩ J) inter_subset_right
  set U := sh (sh S) \ sh (sh (S.erase w)) with hU
  have h3 := sum_sub_le (sdiff_subset_lost hw) (G ∩ J)
  obtain ⟨h4, h5, -, h6⟩ := erase_counts hw
  have h7 : ((sh (G \ J)).card : ℤ) + (U.filter (· ∈ sh (G ∩ J))).card ≤ (sh G).card := by
    rw [← Nat.cast_add, ← card_union_of_disjoint]
    · exact_mod_cast card_le_card (union_subset (sh_mono sdiff_subset) fun u hu =>
        sh_mono inter_subset_left (mem_filter.1 hu).2)
    · rw [Finset.disjoint_left]
      intro u h1 h2
      exact (mem_sdiff.1 (mem_filter.1 h2).1).2 (sh_mono hG' h1)
  have h8 : (G.card : ℤ) = (G \ J).card + (G ∩ J).card := by
    have := card_sdiff_add_card_inter G J
    omega
  rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at h3
  unfold om at h1 ⊢
  linarith

end PureOUnimodality
