import Mathlib.Combinatorics.Graph.Connected.EdgeCut
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Combinatorics.Matroid.Minor.Delete
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Unique unions in circuit systems of matroids

This module proves Conjectures 7.4 and 7.5 of Dochtermann, Huang, Mawhinney, Oh and Xu, *Matroids
with cycle systems are regular*, for matroids on a finite ground set.

A circuit system of a matroid `M` of corank `g` consists of `g` circuits such that every nonempty
subfamily has a dependent unique union (the set of elements in exactly one member).

* `card_indices_le_two` (Theorem 1): if the unique union of the whole system is a circuit, then no
  element lies in more than two members. `conjecture_7_5` is the weaker statement of the paper.
* `existsUnique_uniqueUnion_eq` (Theorem 2, Conjecture 7.4): every circuit of `M` is the unique
  union of exactly one subfamily.
* `isCographic` (Theorem 3): in the situation of Theorem 1, a matroid without coloops is the dual of
  the cycle matroid of a graph whose edge sets at the vertices `1, …, g` are the members.
  `isCographic_delete_coloops` is the version for matroids that may have coloops.
* `question_7_6`: `U_{1,6}` is connected and has a circuit system in which two different subfamilies
  have the same unique union.

No published result on cycle systems is assumed. The proof of Theorem 1 finds the index `v` of the
written proof without contractions and connected components. It compares, for each index `v` whose
circuit meets `D = C_{[g]}`, the largest family that avoids `v` and a fixed index and whose unique
union lies in `D ∪ C v`. If `v` minimizes the size of this family, then the family is empty, and a
count of nullities shows that `D ∪ C v` has nullity at most two.
-/

open Set

namespace CircuitSystemsUniqueUnion

variable {α : Type*} {g : ℕ} {M : Matroid α} {C : Fin g → Set α}

open Classical in
/-- `I(e)`: the indices `i` with `e ∈ C i`. -/
noncomputable def indices (C : Fin g → Set α) (e : α) : Finset (Fin g) :=
  Finset.univ.filter fun i => e ∈ C i

/-- `C_S`: the elements that lie in exactly one `C i` with `i ∈ S`. -/
def uniqueUnion (C : Fin g → Set α) (S : Finset (Fin g)) : Set α :=
  {e | (indices C e ∩ S).card = 1}

/-- A cycle of a matroid is a union of circuits. -/
def IsCycle (M : Matroid α) (X : Set α) : Prop :=
  ∃ F : Set (Set α), (∀ K ∈ F, M.IsCircuit K) ∧ X = ⋃₀ F

/-- The sets `C 0, …, C (g - 1)` form a cycle system of `M`: the corank of `M` is `g`
(written as `|E| = r(M) + g`), every `C i` is a cycle, and every nonempty subfamily has a
dependent unique union. -/
structure IsCycleSystem (M : Matroid α) (C : Fin g → Set α) : Prop where
  corank : M.E.encard = M.eRank + g
  cycle : ∀ i, IsCycle M (C i)
  dep : ∀ S : Finset (Fin g), S.Nonempty → M.Dep (uniqueUnion C S)

/-- A circuit system is a cycle system whose members are circuits. -/
structure IsCircuitSystem (M : Matroid α) (C : Fin g → Set α) : Prop
    extends IsCycleSystem M C where
  circuit : ∀ i, M.IsCircuit (C i)

@[simp] lemma mem_indices {e : α} {i : Fin g} : i ∈ indices C e ↔ e ∈ C i := by
  simp [indices]

lemma mem_uniqueUnion {S : Finset (Fin g)} {e : α} :
    e ∈ uniqueUnion C S ↔ ∃ i ∈ S, e ∈ C i ∧ ∀ j ∈ S, e ∈ C j → j = i := by
  simp only [uniqueUnion, mem_ofPred_eq, Finset.card_eq_one, Finset.ext_iff, Finset.mem_inter,
    mem_indices, Finset.mem_singleton]
  exact exists_congr fun i => ⟨fun h => by grind, fun h j => by grind⟩

/-! ### The nullity of a set -/

/-- The nullity `|Y| - r(Y)` of a finite set. -/
private noncomputable def nul (M : Matroid α) (Y : Set α) : ℤ :=
  (Y.ncard : ℤ) - ((M.eRk Y).toNat : ℤ)

private lemma eRk_ne_top' {Y : Set α} (hY : Y.Finite) : M.eRk Y ≠ ⊤ :=
  ((M.eRk_le_encard Y).trans_lt hY.encard_lt_top).ne

private lemma nul_erase {Y K : Set α} (hY : Y.Finite) (hK : M.IsCircuit K) (hKY : K ⊆ Y) {e : α}
    (he : e ∈ K) : nul M (Y \ {e}) + 1 = nul M Y := by
  have h1 : M.closure (Y \ {e}) = M.closure Y :=
    M.closure_sdiff_singleton_eq_closure
      (M.closure_subset_closure (sdiff_subset_sdiff_left hKY)
        (hK.mem_closure_sdiff_singleton_of_mem he))
  have h2 : M.eRk (Y \ {e}) = M.eRk Y := by rw [← M.eRk_closure_eq, h1, M.eRk_closure_eq]
  have h3 := ncard_sdiff_singleton_add_one (hKY he) hY
  unfold nul
  rw [h2]
  omega

private lemma nul_mono {Z Y : Set α} (hY : Y.Finite) (hZY : Z ⊆ Y) : nul M Z ≤ nul M Y := by
  have h1 : M.eRk Y ≤ M.eRk Z + (Y \ Z).encard := by
    calc M.eRk Y = M.eRk (Z ∪ (Y \ Z)) := by rw [union_sdiff_cancel hZY]
      _ ≤ _ := M.eRk_union_le_eRk_add_encard _ _
  have h2 := ncard_sdiff_add_ncard_of_subset hZY hY
  have hZ := hY.subset hZY
  have hD : (Y \ Z).Finite := hY.subset sdiff_subset
  have h3 := eRk_ne_top' (M := M) hY
  have h4 := eRk_ne_top' (M := M) hZ
  rw [← hD.cast_ncard_eq] at h1
  unfold nul
  lift M.eRk Y to ℕ using h3 with a
  lift M.eRk Z to ℕ using h4 with b
  have : a ≤ b + (Y \ Z).ncard := by exact_mod_cast h1
  simp only [ENat.toNat_natCast]
  omega

private lemma nul_nonneg {Y : Set α} (hY : Y.Finite) : 0 ≤ nul M Y := by
  have h := nul_mono (M := M) hY (empty_subset Y)
  simpa [nul] using h

private lemma nul_pos {Y K : Set α} (hY : Y.Finite) (hK : M.IsCircuit K) (hKY : K ⊆ Y) :
    1 ≤ nul M Y := by
  obtain ⟨e, he⟩ := hK.nonempty
  have := nul_erase hY hK hKY he
  have := nul_nonneg (M := M) (hY.subset (sdiff_subset (t := {e})))
  omega

/-- Three circuits in a set of nullity at most two: if `x ∈ K₁`, `x ∉ K₂`, `x ∉ K₃`, then
`K₂ = K₃`. -/
private lemma circuit_eq {Y K₁ K₂ K₃ : Set α} (hY : Y.Finite) (hn : nul M Y ≤ 2)
    (h1 : M.IsCircuit K₁) (h2 : M.IsCircuit K₂) (h3 : M.IsCircuit K₃)
    (h1Y : K₁ ⊆ Y) (h2Y : K₂ ⊆ Y) (h3Y : K₃ ⊆ Y) {x : α} (hx1 : x ∈ K₁) (hx2 : x ∉ K₂)
    (hx3 : x ∉ K₃) : K₂ = K₃ := by
  by_contra hne
  have hns : ¬ K₂ ⊆ K₃ := fun h => hne (h2.eq_of_subset_isCircuit h3 h)
  obtain ⟨z, hz2, hz3⟩ := not_subset.1 hns
  have e1 := nul_erase hY h1 h1Y hx1
  have hY' : (Y \ {x}).Finite := hY.subset sdiff_subset
  have e2 := nul_erase hY' h2 (subset_sdiff_singleton h2Y hx2) hz2
  have e3 := nul_pos (hY'.subset (sdiff_subset (t := {z}))) h3
    (subset_sdiff_singleton (subset_sdiff_singleton h3Y hx3) hz3)
  omega

/-- If circuits `C i ⊆ Y`, `i ∈ R`, are such that every nonempty subfamily has a unique union
that is not contained in `Z`, then the nullity of `Y` exceeds that of `Z` by at least `|R|`. -/
private lemma nul_add_card_le {Z : Set α} (R : Finset (Fin g)) : ∀ {Y : Set α}, Y.Finite → Z ⊆ Y →
    (∀ i ∈ R, M.IsCircuit (C i) ∧ C i ⊆ Y) →
    (∀ S ⊆ R, S.Nonempty → ∃ e ∈ uniqueUnion C S, e ∉ Z) → nul M Z + R.card ≤ nul M Y := by
  induction R using Finset.strongInduction with
  | H R ih =>
    intro Y hY hZ hC hS
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simpa using nul_mono hY hZ
    obtain ⟨e, he, heZ⟩ := hS R subset_rfl hR
    obtain ⟨i, hi, hei, hu⟩ := mem_uniqueUnion.1 he
    have h1 := nul_erase hY (hC i hi).1 (hC i hi).2 hei
    have h2 := ih (R.erase i) (Finset.erase_ssubset hi) (hY.subset (sdiff_subset (t := {e})))
      (subset_sdiff_singleton hZ heZ)
      (fun j hj => ⟨(hC j (Finset.mem_of_mem_erase hj)).1,
        subset_sdiff_singleton (hC j (Finset.mem_of_mem_erase hj)).2
          fun h => Finset.ne_of_mem_erase hj (hu j (Finset.mem_of_mem_erase hj) h)⟩)
      (fun S hSR => hS S (hSR.trans (Finset.erase_subset _ _)))
    have h3 := Finset.card_erase_add_one hi
    omega

/-! ### Circuit systems of restrictions -/

/-- The sets `C i` with `i ∈ R` form a circuit system of the restriction of `M` to `Y`. -/
private structure Sys (M : Matroid α) (C : Fin g → Set α) (Y : Set α) (R : Finset (Fin g)) :
    Prop where
  fin : Y.Finite
  circ : ∀ i ∈ R, M.IsCircuit (C i)
  sub : ∀ i ∈ R, C i ⊆ Y
  dep : ∀ S ⊆ R, S.Nonempty → M.Dep (uniqueUnion C S)
  nul_eq : nul M Y = R.card

private lemma IsCircuitSystem.sys [M.Finite] (h : IsCircuitSystem M C) :
    Sys M C M.E Finset.univ where
  fin := M.ground_finite
  circ i _ := h.circuit i
  sub i _ := (h.circuit i).subset_ground
  dep S _ hS := h.dep S hS
  nul_eq := by
    have h1 := h.corank
    have h3 := eRk_ne_top' (M := M) M.ground_finite
    rw [← M.eRk_ground, ← M.ground_finite.cast_ncard_eq] at h1
    unfold nul
    lift M.eRk M.E to ℕ using h3 with a
    have : M.E.ncard = a + g := by exact_mod_cast h1
    simp [this]

/-- Deleting an element of the total unique union removes the circuit that contains it. -/
private lemma Sys.erase {Y : Set α} {R : Finset (Fin g)} (h : Sys M C Y R) {e : α} {i : Fin g}
    (he : e ∈ uniqueUnion C R) (hi : i ∈ R) (hei : e ∈ C i) : Sys M C (Y \ {e}) (R.erase i) where
  fin := h.fin.subset sdiff_subset
  circ j hj := h.circ j (Finset.mem_of_mem_erase hj)
  sub j hj := by
    refine subset_sdiff_singleton (h.sub j (Finset.mem_of_mem_erase hj)) fun hej => ?_
    obtain ⟨k, -, -, hu⟩ := mem_uniqueUnion.1 he
    have := hu i hi hei
    have := hu j (Finset.mem_of_mem_erase hj) hej
    exact Finset.ne_of_mem_erase hj (by simp_all)
  dep S hS := h.dep S (hS.trans (Finset.erase_subset _ _))
  nul_eq := by
    have h1 := nul_erase h.fin (h.circ i hi) (h.sub i hi) hei
    have h2 := h.nul_eq
    have h3 := Finset.card_erase_add_one hi
    omega

/-- The choice of an index `v`: outside `D = C_R` every nonempty family that avoids `v` and `i₀`
has a unique union that is not contained in `C v`. -/
private lemma exists_index {Y : Set α} {R : Finset (Fin g)} (h : Sys M C Y R)
    (hD : M.IsCircuit (uniqueUnion C R)) (hR : 2 ≤ R.card) :
    ∃ i₀ ∈ R, ∃ v ∈ R, v ≠ i₀ ∧ (∃ d ∈ uniqueUnion C R, d ∈ C v) ∧
      ∀ S ⊆ R, v ∉ S → i₀ ∉ S → S.Nonempty →
        ∃ e ∈ uniqueUnion C S, e ∉ uniqueUnion C R ∪ C v := by
  classical
  set D := uniqueUnion C R with hDdef
  have hDu : ∀ e ∈ D, ∀ i ∈ R, ∀ j ∈ R, e ∈ C i → e ∈ C j → i = j := by
    intro e he i hi j hj hei hej
    obtain ⟨k, -, -, hu⟩ := mem_uniqueUnion.1 he
    rw [hu i hi hei, hu j hj hej]
  obtain ⟨d₀, hd₀⟩ := hD.nonempty
  obtain ⟨i₀, hi₀, hdi₀, -⟩ := mem_uniqueUnion.1 hd₀
  -- the indices different from `i₀` whose circuit meets `D`
  let P : Finset (Fin g) := R.filter fun v => v ≠ i₀ ∧ ∃ d ∈ D, d ∈ C v
  have hP : P.Nonempty := by
    by_contra hP
    have hP' : ∀ v ∈ R, v ≠ i₀ → ∀ d ∈ D, d ∉ C v := by
      intro v hv hvi d hd hdv
      exact hP ⟨v, Finset.mem_filter.2 ⟨hv, hvi, d, hd, hdv⟩⟩
    have hsub : D ⊆ C i₀ := by
      intro e he
      obtain ⟨i, hi, hei, -⟩ := mem_uniqueUnion.1 he
      by_cases hii : i = i₀
      · exact hii ▸ hei
      · exact (hP' i hi hii e he hei).elim
    have heq : D = C i₀ := hD.eq_of_subset_isCircuit (h.circ i₀ hi₀) hsub
    have hne : (R.erase i₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi₀]; omega
    obtain ⟨e, he⟩ := (h.dep _ (Finset.erase_subset _ _) hne).nonempty
    obtain ⟨i, hi, hei, hu⟩ := mem_uniqueUnion.1 he
    have hiR := Finset.mem_of_mem_erase hi
    by_cases hei₀ : e ∈ C i₀
    · exact hP' i hiR (Finset.ne_of_mem_erase hi) e (heq ▸ hei₀) hei
    · refine hei₀ (hsub (mem_uniqueUnion.2 ⟨i, hiR, hei, fun j hj hej => ?_⟩))
      exact hu j (Finset.mem_erase.2 ⟨fun hjj => hei₀ (hjj ▸ hej), hj⟩) hej
  let Good : Fin g → Finset (Fin g) → Prop := fun v T =>
    T ⊆ R ∧ v ∉ T ∧ i₀ ∉ T ∧ ∀ e ∈ uniqueUnion C T, e ∉ D → e ∈ C v
  have hmax : ∀ v, ∃ T, Good v T ∧ ∀ T', Good v T' → T' ⊆ T := by
    intro v
    have hne : (R.powerset.filter (Good v)).Nonempty :=
      ⟨∅, Finset.mem_filter.2 ⟨by simp, by simp [Good, mem_uniqueUnion]⟩⟩
    obtain ⟨T, hT, hTm⟩ := Finset.exists_max_image _ Finset.card hne
    have hT := (Finset.mem_filter.1 hT).2
    refine ⟨T, hT, fun T' hT' => ?_⟩
    have hU : Good v (T ∪ T') := by
      refine ⟨Finset.union_subset hT.1 hT'.1, by grind, by grind, fun e he heD => ?_⟩
      obtain ⟨i, hi, hei, hu⟩ := mem_uniqueUnion.1 he
      rcases Finset.mem_union.1 hi with hi | hi
      · exact hT.2.2.2 e (mem_uniqueUnion.2 ⟨i, hi, hei, by grind⟩) heD
      · exact hT'.2.2.2 e (mem_uniqueUnion.2 ⟨i, hi, hei, by grind⟩) heD
    have h1 := hTm _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hU.1, hU⟩)
    have h2 := Finset.eq_of_subset_of_card_le Finset.subset_union_left h1
    rw [h2]
    exact Finset.subset_union_right
  choose T hT hTm using hmax
  obtain ⟨v, hv, hvm⟩ := Finset.exists_min_image P (fun v => (T v).card) hP
  obtain ⟨hvR, hvi, hvD⟩ := Finset.mem_filter.1 hv
  refine ⟨i₀, hi₀, v, hvR, hvi, hvD, ?_⟩
  -- it is enough that the largest good set of `v` is empty
  suffices hE : T v = ∅ by
    intro S hS hvS hiS hSne
    by_contra hcon
    push Not at hcon
    have := hTm v S ⟨hS, hvS, hiS, fun e he heD => (hcon e he).resolve_left heD⟩
    rw [hE] at this
    exact hSne.ne_empty (Finset.subset_empty.1 this)
  by_contra hE
  have hTne := Finset.nonempty_iff_ne_empty.2 hE
  obtain ⟨hTR, hvT, hiT, hTv⟩ := hT v
  -- the largest good set of `v` contains an index `w` whose circuit meets `D`
  obtain ⟨w, hwT, hwD⟩ : ∃ w ∈ T v, ∃ d ∈ D, d ∈ C w := by
    by_contra hcon
    push Not at hcon
    have hdisj : ∀ e ∈ uniqueUnion C (T v), e ∉ D := by
      intro e he heD
      obtain ⟨i, hi, hei, -⟩ := mem_uniqueUnion.1 he
      exact hcon i hi e heD hei
    have hsub : uniqueUnion C (T v) ⊆ C v := fun e he => hTv e he (hdisj e he)
    have heq := (h.circ v hvR).eq_of_dep_subset (h.dep _ hTR hTne) hsub
    obtain ⟨d, hdD, hdv⟩ := hvD
    exact hdisj d (heq ▸ hdv) hdD
  have hwP : w ∈ P := Finset.mem_filter.2 ⟨hTR hwT, fun hw => hiT (hw ▸ hwT), hwD⟩
  obtain ⟨hWR, hwW, hiW, hTw⟩ := hT w
  by_cases hvW : v ∈ T w
  · -- the unique union of `T v ∪ T w` would be a circuit without `d₀`
    have hsub : uniqueUnion C (T v ∪ T w) ⊆ D := by
      intro e he
      by_contra heD
      obtain ⟨i, hi, hei, hu⟩ := mem_uniqueUnion.1 he
      rcases Finset.mem_union.1 hi with hi | hi
      · have := hTv e (mem_uniqueUnion.2 ⟨i, hi, hei, by grind⟩) heD
        grind
      · have := hTw e (mem_uniqueUnion.2 ⟨i, hi, hei, by grind⟩) heD
        grind
    have heq := hD.eq_of_dep_subset
      (h.dep _ (Finset.union_subset hTR hWR) (hTne.mono Finset.subset_union_left)) hsub
    have hd := hd₀
    rw [← heq] at hd
    obtain ⟨i, hi, hei, -⟩ := mem_uniqueUnion.1 hd
    have := hDu d₀ hd₀ i (Finset.union_subset hTR hWR hi) i₀ hi₀ hei hdi₀
    grind
  · -- otherwise `T w` is strictly smaller than `T v`
    have hU : Good v (T v ∪ T w) := by
      refine ⟨Finset.union_subset hTR hWR, by grind, by grind, fun e he heD => ?_⟩
      obtain ⟨i, hi, hei, hu⟩ := mem_uniqueUnion.1 he
      by_cases hiv : i ∈ T v
      · exact hTv e (mem_uniqueUnion.2 ⟨i, hiv, hei, by grind⟩) heD
      · have hi : i ∈ T w := by grind
        have := hTw e (mem_uniqueUnion.2 ⟨i, hi, hei, by grind⟩) heD
        grind
    have hsub : T w ⊆ T v := Finset.subset_union_right.trans (hTm v _ hU)
    have hlt : T w ⊂ T v := (Finset.ssubset_iff_of_subset hsub).2 ⟨w, hwT, hwW⟩
    exact absurd (hvm w hwP) (not_le.2 (Finset.card_lt_card hlt))

/-- The inductive step of Theorem 1. -/
private lemma step {Y : Set α} {R : Finset (Fin g)} (h : Sys M C Y R)
    (hD : M.IsCircuit (uniqueUnion C R)) (hR : 2 ≤ R.card) :
    ∃ v ∈ R, (∃ d ∈ uniqueUnion C R, d ∈ C v) ∧ M.IsCircuit (uniqueUnion C (R.erase v)) ∧
      ∀ e ∈ C v, (indices C e ∩ R).card ≤ 2 := by
  classical
  obtain ⟨i₀, hi₀, v, hv, hvi, ⟨d, hdD, hdv⟩, hS⟩ := exists_index h hD hR
  refine ⟨v, hv, ⟨d, hdD, hdv⟩, ?_⟩
  have hDY : uniqueUnion C R ⊆ Y := by
    intro e he
    obtain ⟨i, hi, hei, -⟩ := mem_uniqueUnion.1 he
    exact h.sub i hi hei
  have hZY : uniqueUnion C R ∪ C v ⊆ Y := union_subset hDY (h.sub v hv)
  have hZ : nul M (uniqueUnion C R ∪ C v) ≤ 2 := by
    have h1 := nul_add_card_le (M := M) (C := C) ((R.erase v).erase i₀) h.fin hZY
      (fun i hi => ⟨h.circ i (by grind), h.sub i (by grind)⟩)
      (fun S hSR hSne => hS S (by grind) (by grind) (by grind) hSne)
    have h2 := h.nul_eq
    have h3 := Finset.card_erase_add_one hv
    have h4 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hvi.symm, hi₀⟩)
    omega
  have hZf := h.fin.subset hZY
  -- an element of the unique union without `v` lies in exactly one of `D` and `C v`
  have hX : ∀ e ∈ uniqueUnion C (R.erase v),
      e ∈ uniqueUnion C R ∧ e ∉ C v ∨ e ∉ uniqueUnion C R ∧ e ∈ C v := by
    intro e he
    simp only [mem_uniqueUnion] at he ⊢
    grind
  have hne : (R.erase v).Nonempty := ⟨i₀, Finset.mem_erase.2 ⟨hvi.symm, hi₀⟩⟩
  have hXdep := h.dep _ (Finset.erase_subset _ _) hne
  obtain ⟨K, hKX, hK⟩ := hXdep.exists_isCircuit_subset
  have hKZ : K ⊆ uniqueUnion C R ∪ C v := fun e he => by
    rcases hX e (hKX he) with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hdK : d ∉ K := fun hdK => by
    rcases hX d (hKX hdK) with h | h
    · exact h.2 hdv
    · exact h.1 hdD
  have h1 : ∀ x ∈ C v, x ∉ uniqueUnion C R → x ∈ K := by
    intro x hxv hxD
    by_contra hxK
    have := circuit_eq hZf hZ (h.circ v hv) hD hK subset_union_right subset_union_left hKZ
      hxv hxD hxK
    exact hdK (this ▸ hdD)
  have h2 : ∀ x ∈ uniqueUnion C R, x ∉ C v → x ∈ K := by
    intro x hxD hxv
    by_contra hxK
    have := circuit_eq hZf hZ hD (h.circ v hv) hK subset_union_left subset_union_right hKZ
      hxD hxv hxK
    exact hdK (this ▸ hdv)
  have hKeq : K = uniqueUnion C (R.erase v) := by
    refine subset_antisymm hKX fun x hx => ?_
    rcases hX x hx with h | h
    · exact h2 x h.1 h.2
    · exact h1 x h.2 h.1
  refine ⟨hKeq ▸ hK, fun e he => ?_⟩
  by_cases heD : e ∈ uniqueUnion C R
  · have : (indices C e ∩ R).card = 1 := heD
    omega
  · have h3 : (indices C e ∩ R.erase v).card = 1 := hKX (h1 e he heD)
    have h4 : indices C e ∩ R ⊆ insert v (indices C e ∩ R.erase v) := by grind
    have h5 := (Finset.card_le_card h4).trans (Finset.card_insert_le _ _)
    omega

private theorem card_le_two (R : Finset (Fin g)) : ∀ {Y : Set α}, Sys M C Y R →
    M.IsCircuit (uniqueUnion C R) → ∀ e, (indices C e ∩ R).card ≤ 2 := by
  induction R using Finset.strongInduction with
  | H R ih =>
    intro Y h hD e
    by_cases hR : 2 ≤ R.card
    · obtain ⟨v, hv, ⟨d, hdD, hdv⟩, hX, hle⟩ := step h hD hR
      by_cases hev : e ∈ C v
      · exact hle e hev
      · have h1 := ih _ (Finset.erase_ssubset hv) (h.erase hdD hv hdv) hX e
        have h2 : indices C e ∩ R ⊆ indices C e ∩ R.erase v := by
          intro i hi
          have := mem_indices.1 (Finset.mem_inter.1 hi).1
          grind
        exact (Finset.card_le_card h2).trans h1
    · have := Finset.card_le_card (Finset.inter_subset_right (s₁ := indices C e) (s₂ := R))
      omega

/-- **Theorem 1.** If the unique union of a whole circuit system is a circuit, then every element
lies in at most two of the circuits of the system. -/
theorem card_indices_le_two [M.Finite] (h : IsCircuitSystem M C)
    (hD : M.IsCircuit (uniqueUnion C Finset.univ)) (e : α) : (indices C e).card ≤ 2 := by
  simpa using card_le_two Finset.univ h.sys hD e

/-- **Conjecture 7.5.** If the unique union of a whole circuit system is a circuit, then the
elements in at least three circuits of the system form an independent set. -/
theorem conjecture_7_5 [M.Finite] (h : IsCircuitSystem M C)
    (hD : M.IsCircuit (uniqueUnion C Finset.univ)) :
    M.Indep {e | 3 ≤ (indices C e).card} := by
  have : {e | 3 ≤ (indices C e).card} = ∅ := by
    ext e
    have := card_indices_le_two h hD e
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    omega
  rw [this]
  exact M.empty_indep

/-! ### Theorem 2 -/

/-- The removal process: a circuit `D` is the total unique union of a subsystem, and this
subsystem contains every family with unique union `D`. -/
private lemma exists_subsystem {D : Set α} (hD : M.IsCircuit D) (R : Finset (Fin g)) :
    ∀ {Y : Set α}, Sys M C Y R → D ⊆ Y → ∃ R' ⊆ R, ∃ Y', Sys M C Y' R' ∧ uniqueUnion C R' = D ∧
      ∀ S ⊆ R, uniqueUnion C S = D → S ⊆ R' := by
  induction R using Finset.strongInduction with
  | H R ih =>
    intro Y h hDY
    have hR : R.Nonempty := by
      have h1 := nul_pos h.fin hD hDY
      have h2 := h.nul_eq
      rw [← Finset.card_pos]
      omega
    by_cases heq : uniqueUnion C R = D
    · exact ⟨R, subset_rfl, Y, h, heq, fun S hS _ => hS⟩
    have hns : ¬ uniqueUnion C R ⊆ D := fun hs =>
      heq (hD.eq_of_dep_subset (h.dep R subset_rfl hR) hs)
    obtain ⟨e, he, heD⟩ := not_subset.1 hns
    obtain ⟨i, hi, hei, hu⟩ := mem_uniqueUnion.1 he
    obtain ⟨R', hR', Y', hY', hD', hmax⟩ := ih _ (Finset.erase_ssubset hi) (h.erase he hi hei)
      (subset_sdiff_singleton hDY heD)
    refine ⟨R', hR'.trans (Finset.erase_subset _ _), Y', hY', hD', fun S hS hSD => ?_⟩
    refine hmax S (fun j hj => Finset.mem_erase.2 ⟨?_, hS hj⟩) hSD
    rintro rfl
    exact heD (hSD ▸ mem_uniqueUnion.2 ⟨j, hj, hei, fun k hk => hu k (hS hk)⟩)

/-- **Theorem 2 (Conjecture 7.4).** Every circuit of a matroid with a circuit system is the unique
union of exactly one subfamily. -/
theorem existsUnique_uniqueUnion_eq [M.Finite] (h : IsCircuitSystem M C) {D : Set α}
    (hD : M.IsCircuit D) : ∃! S : Finset (Fin g), uniqueUnion C S = D := by
  classical
  obtain ⟨R, -, Y, hY, hRD, hmax⟩ := exists_subsystem hD Finset.univ h.sys hD.subset_ground
  refine ⟨R, hRD, fun S hSD => ?_⟩
  have hSR := hmax S (Finset.subset_univ _) hSD
  by_contra hne
  have hU : (R \ S).Nonempty := Finset.sdiff_nonempty.2 fun hRS => hne (hSR.antisymm hRS)
  obtain ⟨e, he⟩ := (hY.dep _ Finset.sdiff_subset hU).nonempty
  have h2 := card_le_two R hY (hRD.symm ▸ hD) e
  have he : (indices C e ∩ (R \ S)).card = 1 := he
  have hcard : (indices C e ∩ R).card = (indices C e ∩ S).card + (indices C e ∩ (R \ S)).card := by
    rw [← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; grind)]
    congr 1
    grind
  have hiff : (indices C e ∩ R).card = 1 ↔ (indices C e ∩ S).card = 1 := by
    change e ∈ uniqueUnion C R ↔ e ∈ uniqueUnion C S
    rw [hRD, hSD]
  omega

/-- An element is a coloop if and only if it lies in none of the circuits of the system. -/
theorem isColoop_iff_indices_eq_empty [M.Finite] (h : IsCircuitSystem M C) {e : α}
    (he : e ∈ M.E) : M.IsColoop e ↔ indices C e = ∅ := by
  rw [Matroid.isColoop_iff_forall_notMem_isCircuit he]
  constructor
  · intro hK
    ext i
    simpa using hK (h.circuit i)
  · intro hI K hK heK
    obtain ⟨S, hS, -⟩ := existsUnique_uniqueUnion_eq h hK
    obtain ⟨i, -, hei, -⟩ := mem_uniqueUnion.1 (hS.symm ▸ heK : e ∈ uniqueUnion C S)
    simpa [hI] using mem_indices.2 hei

/-! ### Theorem 3 -/

open Graph
open scoped Matroid

open Classical in
/-- The set of ends of `e` among the vertices `0, 1, …, g`: the vertex `i + 1` for every `i` with
`e ∈ C i`, and the vertex `0` if there is exactly one such `i`. -/
noncomputable def ends (C : Fin g → Set α) (e : α) : Finset (Fin (g + 1)) :=
  (indices C e).image Fin.succ ∪ if (indices C e).card = 1 then {0} else ∅

/-- The graph with vertices `0, 1, …, g` and edges in `M.E`, in which `e` joins `i + 1` and `j + 1`
if `C i` and `C j` are the two members that contain `e`, and joins `i + 1` and `0` if `C i` is the
only member that contains `e`. Elements in no member or in more than two members are not edges. -/
def systemGraph (M : Matroid α) (C : Fin g → Set α) : Graph (Fin (g + 1)) α where
  vertexSet := univ
  IsLink e x y := e ∈ M.E ∧ x ≠ y ∧ ends C e = {x, y}
  isLink_symm e _ := ⟨fun x y h => ⟨h.1, h.2.1.symm, by rw [h.2.2, Finset.pair_comm]⟩⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    have : x ∈ ({v, w} : Finset _) := by rw [← h'.2.2, h.2.2]; simp
    simpa using this
  left_mem_of_isLink _ _ _ _ := mem_univ _

/-- `F` is the edge set of a cycle of the graph `G`: there are distinct vertices
`x 0, …, x (n - 1)` and distinct edges `e 0, …, e (n - 1)`, `n ≥ 1`, such that `e k` joins `x k` and
`x (k + 1)`, where `x n = x 0`. Loops and pairs of parallel edges are cycles. -/
def IsCycleEdgeSet {β : Type*} (G : Graph β α) (F : Set α) : Prop :=
  ∃ (n : ℕ) (x : ℕ → β) (e : ℕ → α), 1 ≤ n ∧ x n = x 0 ∧ InjOn x (Iio n) ∧ InjOn e (Iio n) ∧
    (∀ k < n, G.IsLink (e k) (x k) (x (k + 1))) ∧ F = e '' Iio n

/-- `N` is the cycle matroid `M(G)`: its ground set is the edge set of `G`, and its independent
sets are the edge sets that contain no cycle. -/
def IsCycleMatroid {β : Type*} (N : Matroid α) (G : Graph β α) : Prop :=
  N.E = E(G) ∧ ∀ F, N.Indep F ↔ F ⊆ E(G) ∧ ∀ K ⊆ F, ¬ IsCycleEdgeSet G K

/-- The cycle matroid of a graph is determined by the graph. -/
theorem IsCycleMatroid.unique {β : Type*} {N N' : Matroid α} {G : Graph β α}
    (h : IsCycleMatroid N G) (h' : IsCycleMatroid N' G) : N = N' :=
  Matroid.ext_indep (h.1.trans h'.1.symm) fun F _ => (h.2 F).trans (h'.2 F).symm

/-- If every end of an edge of the nonempty set `X` is an end of another edge of `X`, then `X`
contains a cycle. -/
private lemma exists_cycle {β : Type*} [Finite β] {G : Graph β α} {X : Set α} (hX : X.Nonempty)
    (hXE : X ⊆ E(G)) (hd : ∀ e ∈ X, ∀ x, G.Inc e x → ∃ e' ∈ X, e' ≠ e ∧ G.Inc e' x) :
    ∃ K ⊆ X, IsCycleEdgeSet G K := by
  classical
  let Dart := {d : α × β × β // d.1 ∈ X ∧ G.IsLink d.1 d.2.1 d.2.2}
  have hnext : ∀ d : Dart, ∃ d' : Dart, d'.1.1 ≠ d.1.1 ∧ d'.1.2.1 = d.1.2.2 := by
    rintro ⟨⟨e, x, y⟩, he, hl⟩
    obtain ⟨e', he', hne, z, hz⟩ := hd e he y hl.inc_right
    exact ⟨⟨⟨e', y, z⟩, he', hz⟩, hne, rfl⟩
  choose next hne hxy using hnext
  obtain ⟨e₀, he₀⟩ := hX
  obtain ⟨x₀, y₀, hl₀⟩ := (G.edge_mem_iff_exists_isLink e₀).1 (hXE he₀)
  let d : ℕ → Dart := fun n => next^[n] ⟨⟨e₀, x₀, y₀⟩, he₀, hl₀⟩
  have hdn : ∀ n, d (n + 1) = next (d n) := fun n => Function.iterate_succ_apply' _ _ _
  let x : ℕ → β := fun n => (d n).1.2.1
  let e : ℕ → α := fun n => (d n).1.1
  have hlink : ∀ n, G.IsLink (e n) (x n) (x (n + 1)) := by
    intro n
    have h1 := (d n).2.2
    have h2 : x (n + 1) = (d n).1.2.2 := by simp only [x, hdn, hxy]
    rw [h2]
    exact h1
  have heX : ∀ n, e n ∈ X := fun n => (d n).2.1
  have hene : ∀ n, e (n + 1) ≠ e n := fun n => by simpa only [e, hdn] using hne (d n)
  have hex : ∃ n, 1 ≤ n ∧ ∃ i, x (i + n) = x i := by
    obtain ⟨i, j, hx, hij⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
      simpa [Function.Injective] using not_injective_infinite_finite x
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨j - i, by omega, i, by rw [Nat.add_sub_cancel' h.le, hx]⟩
    · exact ⟨i - j, by omega, j, by rw [Nat.add_sub_cancel' h.le, hx]⟩
  obtain ⟨hn, i, hi⟩ := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → 1 ≤ m → ∀ k, x (k + m) ≠ x k := fun m hm h1 k hk =>
    Nat.find_min hex hm ⟨h1, k, hk⟩
  generalize Nat.find hex = n at hn hi hmin
  have hxi : ∀ a b, a < b → b < n → x (i + a) ≠ x (i + b) := by
    intro a b hab hb hx
    refine hmin (b - a) (by omega) (by omega) (i + a) ?_
    rw [show i + a + (b - a) = i + b by omega, hx]
  have hei : ∀ a b, a < b → b < n → e (i + a) ≠ e (i + b) := by
    intro a b hab hb he
    have h1 := hlink (i + a)
    have h2 := hlink (i + b)
    rw [he] at h1
    rcases h1.eq_and_eq_or_eq_and_eq h2 with ⟨h, -⟩ | ⟨h, h'⟩
    · exact hxi a b hab hb h
    · by_cases hbn : b + 1 < n
      · exact hxi a (b + 1) (by omega) hbn h
      · have hbn : b + 1 = n := by omega
        have ha : a = 0 := by
          by_contra ha
          refine hxi 0 a (by omega) (by omega) ?_
          rw [h, show i + b + 1 = i + n by omega, hi, add_zero]
        have hb1 : b = a + 1 := by
          by_contra hb1
          exact hxi (a + 1) b (by omega) hb h'
        subst ha
        subst hb1
        exact hene (i + 0) he.symm
  refine ⟨(fun k => e (i + k)) '' Iio n, ?_, n, fun k => x (i + k), fun k => e (i + k), hn, ?_, ?_,
    ?_, fun k _ => hlink (i + k), rfl⟩
  · rintro _ ⟨k, -, rfl⟩
    exact heX _
  · simpa using hi
  · intro a ha b hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact (hxi a b h hb hab).elim
    · exact h
    · exact (hxi b a h ha hab.symm).elim
  · intro a ha b hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact (hei a b h hb hab).elim
    · exact h
    · exact (hei b a h ha hab.symm).elim

private lemma isLink_mem_iff {e : α} {x y : Fin (g + 1)} (h : (systemGraph M C).IsLink e x y)
    (i : Fin g) : e ∈ C i ↔ x = i.succ ∨ y = i.succ := by
  have h1 : i.succ ∈ ends C e ↔ i.succ ∈ ({x, y} : Finset _) := by rw [h.2.2]
  have h2 : i.succ ∈ ends C e ↔ e ∈ C i := by
    unfold ends
    split_ifs <;> simp [Fin.succ_ne_zero]
  rw [← h2, h1]
  simp [eq_comm]

private lemma isLink_mem_uniqueUnion_iff {e : α} {x y : Fin (g + 1)}
    (h : (systemGraph M C).IsLink e x y) (S : Finset (Fin g)) :
    e ∈ uniqueUnion C S ↔ ((∃ i ∈ S, x = i.succ) ↔ ¬ ∃ i ∈ S, y = i.succ) := by
  have hxy : x ≠ y := h.2.1
  have hi : ∀ i j : Fin g, i.succ = j.succ → i = j := fun i j h => Fin.succ_injective _ h
  rw [mem_uniqueUnion]
  simp only [isLink_mem_iff h]
  constructor
  · rintro ⟨i, hiS, h1 | h1, hu⟩ <;> grind
  · intro hiff
    by_cases hx : ∃ i ∈ S, x = i.succ
    · have hy := hiff.1 hx
      obtain ⟨i, hiS, hx⟩ := hx
      exact ⟨i, hiS, Or.inl hx, by grind⟩
    · have hy : ∃ i ∈ S, y = i.succ := by grind
      obtain ⟨i, hiS, hy⟩ := hy
      exact ⟨i, hiS, Or.inr hy, by grind⟩

private lemma exists_isLink {e : α} (he : e ∈ M.E) (h1 : 1 ≤ (indices C e).card)
    (h2 : (indices C e).card ≤ 2) : ∃ x y, (systemGraph M C).IsLink e x y := by
  classical
  rcases (by omega : (indices C e).card = 1 ∨ (indices C e).card = 2) with h | h
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
    refine ⟨i.succ, 0, he, Fin.succ_ne_zero i, ?_⟩
    unfold ends
    rw [ite_eq_left h, hi]
    rfl
  · obtain ⟨i, j, hij, hi⟩ := Finset.card_eq_two.1 h
    refine ⟨i.succ, j.succ, he, fun h => hij (Fin.succ_injective _ h), ?_⟩
    unfold ends
    rw [ite_eq_right (by omega), hi]
    ext z
    simp

/-- The edge cuts of the graph are the sets `C_S`. -/
private lemma isEdgeCut_iff (hE : E(systemGraph M C) = M.E) (hC : ∀ i, C i ⊆ M.E) (F : Set α) :
    (systemGraph M C).IsEdgeCut F ↔ ∃ S, uniqueUnion C S = F := by
  classical
  have hlink : ∀ e ∈ M.E, ∃ x y, (systemGraph M C).IsLink e x y := fun e he =>
    ((systemGraph M C).edge_mem_iff_exists_isLink e).1 (hE.symm ▸ he)
  have huE : ∀ S, uniqueUnion C S ⊆ M.E := fun S e he => by
    obtain ⟨i, -, hi, -⟩ := mem_uniqueUnion.1 he
    exact hC i hi
  have hcut : ∀ {e x y} (T : Set (Fin (g + 1))), (systemGraph M C).IsLink e x y →
      (e ∈ (systemGraph M C).edgeCut T ↔ (x ∈ T ↔ y ∉ T)) := by
    intro e x y T h
    rw [Graph.mem_edgeCut_iff]
    constructor
    · rintro ⟨u, v, huv, hu, hv⟩
      rcases h.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · intro hxy
      by_cases hx : x ∈ T
      · exact ⟨x, y, h, hx, hxy.1 hx⟩
      · exact ⟨y, x, h.symm, by tauto, hx⟩
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨Finset.univ.filter fun i => (i.succ ∈ T ↔ (0 : Fin (g + 1)) ∉ T), ?_⟩
    ext e
    by_cases he : e ∈ M.E
    · obtain ⟨x, y, h⟩ := hlink e he
      rw [hcut T h, isLink_mem_uniqueUnion_iff h]
      have hz : ∀ z : Fin (g + 1), (∃ i ∈ Finset.univ.filter fun i : Fin g =>
          (i.succ ∈ T ↔ (0 : Fin (g + 1)) ∉ T), z = i.succ) ↔ (z ∈ T ↔ (0 : Fin (g + 1)) ∉ T) := by
        intro z
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.1 hi).2
        · intro hzT
          have hz0 : z ≠ 0 := by rintro rfl; tauto
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hz0
          exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hzT⟩, rfl⟩
      rw [hz, hz]
      tauto
    · exact iff_of_false (fun h => he (huE _ h)) fun h => he (by
        obtain ⟨u, v, huv, -⟩ := h
        exact huv.1)
  · rintro ⟨S, rfl⟩
    refine ⟨{z | ∃ i ∈ S, z = i.succ}, ?_⟩
    ext e
    by_cases he : e ∈ M.E
    · obtain ⟨x, y, h⟩ := hlink e he
      rw [hcut _ h, isLink_mem_uniqueUnion_iff h]
      rfl
    · exact iff_of_false (fun h => he (by
        obtain ⟨u, v, huv, -⟩ := h
        exact huv.1)) fun h => he (huE _ h)

/-- **Theorem 3.** Let the unique union of a whole circuit system of a matroid `M` without coloops
be a circuit, and let `G` be its graph. Then the edge set of `G` is `M.E`, the member `C i` is the
set of edges at the vertex `i + 1`, the total unique union is the set of edges at the vertex `0`,
the circuits of `M` are the bonds of `G`, and `M` is the dual of the cycle matroid of `G`. -/
theorem isCographic [M.Finite] (h : IsCircuitSystem M C)
    (hD : M.IsCircuit (uniqueUnion C Finset.univ)) (hco : ∀ e, ¬ M.IsColoop e) :
    E(systemGraph M C) = M.E ∧
    (∀ i : Fin g, {e | (systemGraph M C).Inc e i.succ} = C i) ∧
    {e | (systemGraph M C).Inc e 0} = uniqueUnion C Finset.univ ∧
    (∀ K, M.IsCircuit K ↔ (systemGraph M C).IsBond K) ∧
    ∃ N, IsCycleMatroid N (systemGraph M C) ∧ M = N✶ := by
  have hCE : ∀ i, C i ⊆ M.E := fun i => (h.circuit i).subset_ground
  have hlink : ∀ e ∈ M.E, ∃ x y, (systemGraph M C).IsLink e x y := by
    intro e he
    refine exists_isLink he ?_ (card_indices_le_two h hD e)
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
    exact fun h0 => hco e ((isColoop_iff_indices_eq_empty h he).2 h0)
  have hE : E(systemGraph M C) = M.E := by
    ext e
    rw [Graph.edge_mem_iff_exists_isLink]
    exact ⟨fun ⟨x, y, hxy⟩ => hxy.1, hlink e⟩
  have hInc : ∀ i : Fin g, {e | (systemGraph M C).Inc e i.succ} = C i := by
    intro i
    ext e
    constructor
    · rintro ⟨y, hy⟩
      exact (isLink_mem_iff hy i).2 (Or.inl rfl)
    · intro he
      obtain ⟨x, y, hxy⟩ := hlink e (hCE i he)
      rcases (isLink_mem_iff hxy i).1 he with rfl | rfl
      · exact hxy.inc_left
      · exact hxy.inc_right
  have huniv : ∀ {e x y}, (systemGraph M C).IsLink e x y →
      (e ∈ uniqueUnion C Finset.univ ↔ (x = 0 ∨ y = 0)) := by
    intro e x y hxy
    have hne : x ≠ y := hxy.2.1
    have hz : ∀ z : Fin (g + 1), (∃ i ∈ (Finset.univ : Finset (Fin g)), z = i.succ) ↔ z ≠ 0 := by
      intro z
      rw [← Fin.exists_succ_eq]
      simp [eq_comm]
    rw [isLink_mem_uniqueUnion_iff hxy, hz, hz]
    grind
  have hInc0 : {e | (systemGraph M C).Inc e 0} = uniqueUnion C Finset.univ := by
    ext e
    constructor
    · rintro ⟨y, hy⟩
      exact (huniv hy).2 (Or.inl rfl)
    · intro he
      obtain ⟨x, y, hxy⟩ := hlink e (hD.subset_ground he)
      rcases (huniv hxy).1 he with rfl | rfl
      · exact hxy.inc_left
      · exact hxy.inc_right
  have hcutdep : ∀ F, (systemGraph M C).IsEdgeCut F → F.Nonempty → M.Dep F := by
    intro F hF hne
    obtain ⟨S, rfl⟩ := (isEdgeCut_iff hE hCE F).1 hF
    refine h.dep S ?_
    obtain ⟨e, he⟩ := hne
    obtain ⟨i, hi, -⟩ := mem_uniqueUnion.1 he
    exact ⟨i, hi⟩
  have hcirc : ∀ K, M.IsCircuit K → ∃ S, uniqueUnion C S = K := fun K hK =>
    (existsUnique_uniqueUnion_eq h hK).exists
  refine ⟨hE, hInc, hInc0, fun K => ⟨fun hK => ?_, fun hK => ?_⟩, M✶, ⟨hE.symm, fun F => ?_⟩,
    M.dual_dual.symm⟩
  · refine ⟨⟨(isEdgeCut_iff hE hCE K).2 (hcirc K hK), hK.nonempty⟩, fun F hF hFK => ?_⟩
    exact (hK.eq_of_dep_subset (hcutdep F hF.1 hF.2) hFK).ge
  · obtain ⟨K', hK'K, hK'⟩ := (hcutdep K hK.isEdgeCut hK.nonempty).exists_isCircuit_subset
    have h1 : K ⊆ K' :=
      hK.2 ⟨(isEdgeCut_iff hE hCE K').2 (hcirc K' hK'), hK'.nonempty⟩ hK'K
    exact hK'K.antisymm h1 ▸ hK'
  · constructor
    · intro hF
      have hFE : F ⊆ M.E := hF.subset_ground
      refine ⟨hE.symm ▸ hFE, ?_⟩
      rintro K hKF ⟨n, x, e, hn, hxn, -, he, hl, rfl⟩
      have hF' : M✶.Indep (e '' Iio n) := hF.subset hKF
      have hcl := Matroid.Coindep.closure_compl hF'
      have h0 : e 0 ∈ e '' Iio n := ⟨0, by simpa using (show 0 < n by omega), rfl⟩
      have h0E : e 0 ∈ M.closure (M.E \ e '' Iio n) := by
        rw [hcl]; exact hFE (hKF h0)
      obtain ⟨K, hK, hKc, hK0⟩ :=
        (Matroid.mem_closure_iff_exists_isCircuit (fun h => h.2 h0)).1 h0E
      obtain ⟨S, rfl⟩ := hcirc K hKc
      have hstep : ∀ k, 1 ≤ k → k < n →
          ((∃ i ∈ S, x k = i.succ) ↔ ∃ i ∈ S, x (k + 1) = i.succ) := by
        intro k hk hkn
        have hnot : e k ∉ uniqueUnion C S := by
          intro hkS
          rcases hK hkS with h | h
          · have := he hkn (show 0 < n by omega) h
            omega
          · exact h.2 ⟨k, hkn, rfl⟩
        rw [isLink_mem_uniqueUnion_iff (hl k hkn)] at hnot
        by_cases ha : ∃ i ∈ S, x k = i.succ <;> by_cases hb : ∃ i ∈ S, x (k + 1) = i.succ <;>
          simp only [ha, hb] at hnot ⊢ <;> tauto
      have hall : ∀ k, 1 ≤ k → k ≤ n →
          ((∃ i ∈ S, x 1 = i.succ) ↔ ∃ i ∈ S, x k = i.succ) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact fun _ => Iff.rfl
        | succ k hk ih => exact fun hkn => (ih (by omega)).trans (hstep k hk (by omega))
      have h1 := hall n hn le_rfl
      rw [hxn] at h1
      have h2 := (isLink_mem_uniqueUnion_iff (hl 0 (by omega)) S).1 hK0
      rw [zero_add, ← h1] at h2
      exact iff_not_self h2
    · rintro ⟨hFE, hF⟩
      rw [hE] at hFE
      by_contra hdep
      obtain ⟨X, hXF, hX⟩ := (M✶.not_indep_iff hFE).1 hdep |>.exists_isCircuit_subset
      have hX' : M.IsCocircuit X := hX
      obtain ⟨K, hKX, hK⟩ := exists_cycle (G := systemGraph M C) hX.nonempty
        (hE.symm ▸ hXF.trans hFE) (by
          intro e he z hz
          have hZ : M.IsCircuit {e | (systemGraph M C).Inc e z} := by
            refine Fin.cases ?_ (fun i => ?_) z
            · rw [hInc0]; exact hD
            · rw [hInc]; exact h.circuit i
          have hne := hZ.inter_isCocircuit_ne_singleton hX' (e := e)
          by_contra hcon
          push Not at hcon
          refine hne (subset_antisymm (fun f hf => ?_) (singleton_subset_iff.2 ⟨hz, he⟩))
          by_contra hfe
          exact hcon f hf.2 hfe hf.1)
      exact hF K (hKX.trans hXF) hK

/-- Deleting all coloops of the matroid preserves a circuit system. -/
theorem IsCircuitSystem.delete_coloops [M.Finite] (h : IsCircuitSystem M C) :
    IsCircuitSystem (M ＼ M.coloops) C := by
  have hcirc : ∀ {K}, M.IsCircuit K → (M ＼ M.coloops).IsCircuit K := fun hK =>
    Matroid.delete_isCircuit_iff.2 ⟨hK, hK.disjoint_coloops⟩
  refine ⟨⟨?_, fun i => ⟨{C i}, by simpa using hcirc (h.circuit i), by simp⟩, fun S hS => ?_⟩,
    fun i => hcirc (h.circuit i)⟩
  · obtain ⟨B, hB⟩ := M.exists_isBase
    have hKB := hB.coloops_subset
    have hB' : (M ＼ M.coloops).IsBase (B \ M.coloops) := by
      refine Matroid.Indep.isBase_of_forall_insert
        (Matroid.delete_indep_iff.2 ⟨hB.indep.sdiff _, disjoint_sdiff_left⟩) fun e he hi => ?_
      have h1 := (Matroid.delete_indep_iff.1 hi).1
      have h2 := (Matroid.union_indep_iff_indep_of_subset_coloops subset_rfl).2 h1
      have heE : e ∈ M.E \ M.coloops := he.1
      have heB : e ∉ B := fun heB => he.2 ⟨heB, heE.2⟩
      refine (hB.insert_dep ⟨heE.1, heB⟩).not_indep (h2.subset ?_)
      rw [insert_union, sdiff_union_of_subset hKB]
    have hKf : M.coloops.Finite := M.ground_finite.subset M.coloops_subset_ground
    have h1 := h.corank
    rw [← hB.encard_eq_eRank, ← encard_sdiff_add_encard_of_subset hKB,
      ← encard_sdiff_add_encard_of_subset M.coloops_subset_ground, add_right_comm] at h1
    rw [← hB'.encard_eq_eRank]
    exact WithTop.add_right_cancel hKf.encard_lt_top.ne h1
  · obtain ⟨K, hKS, hK⟩ := (h.dep S hS).exists_isCircuit_subset
    refine (hcirc hK).dep.superset hKS fun e he => ?_
    obtain ⟨i, -, hei, -⟩ := mem_uniqueUnion.1 he
    exact (hcirc (h.circuit i)).subset_ground hei

/-- Theorem 3 for a matroid that may have coloops: after the coloops are deleted, the matroid is
the dual of the cycle matroid of the graph of the system, and `C i` is the set of edges at the
vertex `i + 1`. -/
theorem isCographic_delete_coloops [M.Finite] (h : IsCircuitSystem M C)
    (hD : M.IsCircuit (uniqueUnion C Finset.univ)) :
    (∀ i : Fin g, {e | (systemGraph (M ＼ M.coloops) C).Inc e i.succ} = C i) ∧
    ∃ N, IsCycleMatroid N (systemGraph (M ＼ M.coloops) C) ∧ M ＼ M.coloops = N✶ := by
  have : (M ＼ M.coloops).Finite := ⟨M.ground_finite.subset sdiff_subset⟩
  have hD' := Matroid.delete_isCircuit_iff.2 ⟨hD, hD.disjoint_coloops⟩
  have hco : ∀ e, ¬ (M ＼ M.coloops).IsColoop e := by
    intro e he
    have heE : e ∈ M.E \ M.coloops := he.mem_ground
    refine heE.2 ((Matroid.isColoop_iff_forall_notMem_isCircuit heE.1).2 fun K hK => ?_)
    exact (Matroid.isColoop_iff_forall_notMem_isCircuit he.mem_ground).1 he
      (Matroid.delete_isCircuit_iff.2 ⟨hK, hK.disjoint_coloops⟩)
  obtain ⟨-, h1, -, -, h2⟩ := isCographic h.delete_coloops hD' hco
  exact ⟨h1, h2⟩

/-! ### Question 7.6 -/

/-- A matroid is connected if any two distinct elements lie in a common circuit. -/
def IsConnected (M : Matroid α) : Prop :=
  ∀ e ∈ M.E, ∀ f ∈ M.E, e ≠ f → ∃ K, M.IsCircuit K ∧ e ∈ K ∧ f ∈ K

/-- The uniform matroid `U_{1,6}` on `{0, …, 5}`. -/
def uniformOneSix : Matroid (Fin 6) := (Matroid.freeOn (univ : Set Unit)).comap fun _ => ()

/-- The circuits `01, 02, 03, 14, 15` of `U_{1,6}`, which are the circuits `12, 13, 14, 25, 26` of
Example 6.8 in the numbering from `0`. -/
def exampleCircuits (i : Fin 5) : Finset (Fin 6) :=
  ![{0, 1}, {0, 2}, {0, 3}, {1, 4}, {1, 5}] i

theorem uniformOneSix_indep_iff {I : Set (Fin 6)} : uniformOneSix.Indep I ↔ I.encard ≤ 1 := by
  simp only [uniformOneSix, Matroid.comap_indep_iff, Matroid.freeOn_indep_iff, subset_univ,
    true_and, encard_le_one_iff_subsingleton]
  exact ⟨fun h a ha b hb => h ha hb rfl, fun h a ha b hb _ => h ha hb⟩

private lemma uniformOneSix_ground : uniformOneSix.E = univ := by
  simp [uniformOneSix]

private lemma uniformOneSix_isCircuit {a b : Fin 6} (hab : a ≠ b) :
    uniformOneSix.IsCircuit {a, b} := by
  rw [Matroid.isCircuit_iff_forall_ssubset, Matroid.Dep, uniformOneSix_indep_iff, encard_pair hab,
    uniformOneSix_ground]
  refine ⟨⟨by decide, subset_univ _⟩, fun I hI => uniformOneSix_indep_iff.2 ?_⟩
  have h1 := (toFinite I).encard_lt_encard hI
  rw [encard_pair hab] at h1
  exact Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using h1)

private lemma example_uniqueUnion (S : Finset (Fin 5)) :
    uniqueUnion (fun i => (exampleCircuits i : Set (Fin 6))) S =
      ((Finset.univ.filter fun e =>
        ((Finset.univ.filter fun i => e ∈ exampleCircuits i) ∩ S).card = 1 : Finset (Fin 6)) :
        Set (Fin 6)) := by
  ext e
  have : indices (fun i => (exampleCircuits i : Set (Fin 6))) e =
      Finset.univ.filter fun i => e ∈ exampleCircuits i := by
    ext i; simp
  simp [uniqueUnion, this]

/-- **Negative answer to Question 7.6.** The connected matroid `U_{1,6}` has a circuit system for
which the unique unions of two different subfamilies are equal to `{2, 3, 4, 5}`. -/
theorem question_7_6 :
    IsCircuitSystem uniformOneSix (fun i => (exampleCircuits i : Set (Fin 6))) ∧
    IsConnected uniformOneSix ∧
    uniqueUnion (fun i => (exampleCircuits i : Set (Fin 6))) {0, 1, 2, 3, 4} = {2, 3, 4, 5} ∧
    uniqueUnion (fun i => (exampleCircuits i : Set (Fin 6))) {1, 2, 3, 4} = {2, 3, 4, 5} := by
  have hC : ∀ i, uniformOneSix.IsCircuit (exampleCircuits i : Set (Fin 6)) := by
    intro i
    fin_cases i <;>
      simpa [exampleCircuits] using uniformOneSix_isCircuit (by decide)
  refine ⟨⟨⟨?_, fun i => ⟨{(exampleCircuits i : Set (Fin 6))}, by simpa using hC i, by simp⟩, ?_⟩,
    hC⟩, ?_, ?_, ?_⟩
  · have hB : uniformOneSix.IsBase {0} := by
      refine Matroid.Indep.isBase_of_forall_insert (uniformOneSix_indep_iff.2 (by simp)) ?_
      intro e he hi
      have h1 := uniformOneSix_indep_iff.1 hi
      rw [encard_insert_of_notMem he.2, encard_singleton] at h1
      exact absurd h1 (by decide)
    rw [← hB.encard_eq_eRank, uniformOneSix_ground, encard_univ]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, encard_singleton]
    norm_num
  · intro S hS
    rw [Matroid.Dep, uniformOneSix_ground, uniformOneSix_indep_iff, example_uniqueUnion,
      encard_coe_eq_coe_finsetCard]
    refine ⟨?_, subset_univ _⟩
    have : ∀ S : Finset (Fin 5), S.Nonempty → 1 < (Finset.univ.filter fun e =>
        ((Finset.univ.filter fun i => e ∈ exampleCircuits i) ∩ S).card = 1 :
          Finset (Fin 6)).card := by decide +kernel
    have := this S hS
    exact not_le.2 (by exact_mod_cast this)
  · exact fun e _ f _ hef => ⟨{e, f}, uniformOneSix_isCircuit hef, by simp, by simp⟩
  · rw [example_uniqueUnion]
    have : (Finset.univ.filter fun e => ((Finset.univ.filter fun i => e ∈ exampleCircuits i) ∩
      {0, 1, 2, 3, 4}).card = 1 : Finset (Fin 6)) = {2, 3, 4, 5} := by decide +kernel
    rw [this]
    simp
  · rw [example_uniqueUnion]
    have : (Finset.univ.filter fun e => ((Finset.univ.filter fun i => e ∈ exampleCircuits i) ∩
      {1, 2, 3, 4}).card = 1 : Finset (Fin 6)) = {2, 3, 4, 5} := by decide +kernel
    rw [this]
    simp

/-- In the example of `question_7_6` the unique union is not an injective function of the
subfamily. -/
theorem not_injective_uniqueUnion_example :
    ¬ Function.Injective (uniqueUnion fun i => (exampleCircuits i : Set (Fin 6))) := by
  intro h
  have h1 := h (question_7_6.2.2.1.trans question_7_6.2.2.2.symm)
  exact absurd h1 (by decide)

/-- A matroid with a circuit system of `g` circuits has at most `2 ^ g - 1` circuits. -/
theorem ncard_isCircuit_add_one_le [M.Finite] (h : IsCircuitSystem M C) :
    {D | M.IsCircuit D}.ncard + 1 ≤ 2 ^ g := by
  classical
  have hsub : {D | M.IsCircuit D} ⊆
      uniqueUnion C '' ((Finset.univ.erase ∅ : Finset (Finset (Fin g))) : Set _) := by
    intro D hD
    obtain ⟨S, hS, -⟩ := existsUnique_uniqueUnion_eq h hD
    refine ⟨S, ?_, hS⟩
    rw [Finset.mem_coe, Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    obtain ⟨e, he⟩ := hD.nonempty
    rw [← hS] at he
    simp [mem_uniqueUnion] at he
  have h1 := (ncard_le_ncard hsub (toFinite _)).trans (ncard_image_le (toFinite _))
  rw [ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin] at h1
  have := Nat.one_le_two_pow (n := g)
  omega

end CircuitSystemsUniqueUnion
