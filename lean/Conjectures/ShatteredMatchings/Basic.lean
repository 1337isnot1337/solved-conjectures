import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Shattered systems in maximal intersecting families

Definitions of systems, transversals, shattering and the guaranteed sizes `kstar` and `kSlice`,
the elementary lower bounds, and the reductions of the upper bounds to a choice of transversals.
-/

namespace ShatteredMatchings

open Finset

variable {α : Type*} [DecidableEq α]

/-- An `r`-system: a set of pairwise disjoint `r`-element sets, its blocks. -/
def IsSystem (r : ℕ) (M : Finset (Finset α)) : Prop :=
  (∀ A ∈ M, #A = r) ∧ (M : Set (Finset α)).PairwiseDisjoint id

/-- The union of the blocks. -/
def verts (M : Finset (Finset α)) : Finset α := M.biUnion id

/-- A transversal consists of exactly one element from each block. -/
def IsTransversal (M : Finset (Finset α)) (S : Finset α) : Prop :=
  S ⊆ verts M ∧ ∀ A ∈ M, #(S ∩ A) = 1

/-- A family shatters `M` if every transversal of `M` is the trace of a member on the union of
the blocks. -/
def Shatters (F M : Finset (Finset α)) : Prop :=
  ∀ S, IsTransversal M S → ∃ A ∈ F, A ∩ verts M = S

/-- Inclusion-maximal intersecting families of subsets of `α`. -/
def IsMaxIntersecting (F : Finset (Finset α)) : Prop :=
  Maximal (fun G : Finset (Finset α) => (G : Set (Finset α)).Intersecting) F

/-- Inclusion-maximal intersecting families of `h`-element subsets of `α`. -/
def IsMaxIntersectingSlice (h : ℕ) (F : Finset (Finset α)) : Prop :=
  Maximal (fun G : Finset (Finset α) => (G : Set (Finset α)).Intersecting ∧ ∀ A ∈ G, #A = h) F

/-- Every family in the class `𝓒` shatters some `r`-system of size `k`. -/
def Guarantee (𝓒 : Finset (Finset α) → Prop) (r k : ℕ) : Prop :=
  ∀ F, 𝓒 F → ∃ M, IsSystem r M ∧ #M = k ∧ Shatters F M

/-- The largest `k` such that every maximal intersecting family of subsets of an `n`-element set
shatters some `r`-system of size `k`. -/
noncomputable def kstar (r n : ℕ) : ℕ :=
  sSup {k | Guarantee (α := Fin n) IsMaxIntersecting r k}

/-- For even `n`, the largest `k` such that every maximal intersecting family of `n / 2`-element
subsets of an `n`-element set shatters some `r`-system of size `k`. -/
noncomputable def kSlice (r n : ℕ) : ℕ :=
  sSup {k | Guarantee (α := Fin n) (IsMaxIntersectingSlice (n / 2)) r k}

lemma mem_verts {M : Finset (Finset α)} {x : α} : x ∈ verts M ↔ ∃ A ∈ M, x ∈ A := by
  simp [verts]

lemma subset_verts {M : Finset (Finset α)} {A : Finset α} (h : A ∈ M) : A ⊆ verts M :=
  fun _ hx => mem_verts.2 ⟨A, h, hx⟩

lemma IsSystem.card_verts {r : ℕ} {M : Finset (Finset α)} (h : IsSystem r M) :
    #(verts M) = r * #M := by
  rw [verts, card_biUnion h.2, sum_const_nat (f := fun A => #(id A)) (m := r) h.1, mul_comm]

omit [DecidableEq α] in
lemma IsSystem.mono {r : ℕ} {M M' : Finset (Finset α)} (h : IsSystem r M) (hM : M' ⊆ M) :
    IsSystem r M' :=
  ⟨fun A hA => h.1 A (hM hA), h.2.subset (by exact_mod_cast hM)⟩

lemma IsTransversal.card {r : ℕ} {M : Finset (Finset α)} {S : Finset α} (hM : IsSystem r M)
    (hS : IsTransversal M S) : #S = #M := by
  have h : S = M.biUnion fun A => S ∩ A := by
    ext x
    simp only [mem_biUnion, mem_inter]
    exact ⟨fun hx => (mem_verts.1 (hS.1 hx)).imp fun A h => ⟨h.1, hx, h.2⟩,
      fun ⟨_, _, hx, _⟩ => hx⟩
  have hd : (M : Set (Finset α)).PairwiseDisjoint fun A => S ∩ A := fun A hA B hB hAB =>
    disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right (hM.2 hA hB hAB))
  rw [h, card_biUnion hd,
    sum_congr rfl fun A hA => hS.2 A hA]
  simp

/-- If a family shatters a system, then it shatters every subsystem. -/
lemma Shatters.mono {r : ℕ} {F M M' : Finset (Finset α)} (hM : IsSystem r M) (hr : 1 ≤ r)
    (h : Shatters F M) (hM' : M' ⊆ M) : Shatters F M' := by
  intro S hS
  have hne : ∀ A ∈ M, ∃ x, x ∈ A := fun A hA => card_pos.1 (by rw [hM.1 A hA]; exact hr)
  choose x hx using hne
  set E : Finset α := (M \ M').attach.image fun A => x A.1 (mem_sdiff.1 A.2).1 with hE
  have hmemE : ∀ y, y ∈ E ↔ ∃ A, ∃ h : A ∈ M, A ∉ M' ∧ x A h = y := by
    intro y
    simp only [hE, mem_image, mem_attach, true_and, Subtype.exists, mem_sdiff]
    exact ⟨fun ⟨A, h, e⟩ => ⟨A, h.1, h.2, e⟩, fun ⟨A, h1, h2, e⟩ => ⟨A, ⟨h1, h2⟩, e⟩⟩
  have huniq : ∀ A ∈ M, ∀ B ∈ M, ∀ y, y ∈ A → y ∈ B → A = B := by
    intro A hA B hB y hyA hyB
    by_contra hAB
    exact disjoint_left.1 (hM.2 hA hB hAB) hyA hyB
  have hEV : ∀ y ∈ E, y ∉ verts M' := by
    intro y hy hy'
    obtain ⟨A, hA, hA', rfl⟩ := (hmemE y).1 hy
    obtain ⟨B, hB, hyB⟩ := mem_verts.1 hy'
    exact hA' (huniq A hA B (hM' hB) _ (hx A hA) hyB ▸ hB)
  have hT : IsTransversal M (S ∪ E) := by
    refine ⟨union_subset (fun y hy => ?_) fun y hy => ?_, fun A hA => ?_⟩
    · obtain ⟨A, hA, hyA⟩ := mem_verts.1 (hS.1 hy)
      exact mem_verts.2 ⟨A, hM' hA, hyA⟩
    · obtain ⟨A, hA, _, rfl⟩ := (hmemE y).1 hy
      exact mem_verts.2 ⟨A, hA, hx A hA⟩
    · by_cases hA' : A ∈ M'
      · rw [← hS.2 A hA']
        congr 1
        ext y
        simp only [mem_inter, mem_union, and_congr_left_iff, or_iff_left_iff_imp]
        exact fun hyA hyE => (hEV y hyE (mem_verts.2 ⟨A, hA', hyA⟩)).elim
      · rw [card_eq_one]
        refine ⟨x A hA, ?_⟩
        ext y
        simp only [mem_inter, mem_union, mem_singleton]
        constructor
        · rintro ⟨hy | hy, hyA⟩
          · obtain ⟨B, hB, hyB⟩ := mem_verts.1 (hS.1 hy)
            exact (hA' (huniq A hA B (hM' hB) y hyA hyB ▸ hB)).elim
          · obtain ⟨B, hB, _, rfl⟩ := (hmemE y).1 hy
            obtain rfl := huniq A hA B hB _ hyA (hx B hB)
            rfl
        · rintro rfl
          exact ⟨Or.inr ((hmemE _).2 ⟨A, hA, hA', rfl⟩), hx A hA⟩
  obtain ⟨G, hG, hGS⟩ := h _ hT
  refine ⟨G, hG, ?_⟩
  have hsub : verts M' ⊆ verts M := fun y hy => by
    obtain ⟨A, hA, hyA⟩ := mem_verts.1 hy
    exact mem_verts.2 ⟨A, hM' hA, hyA⟩
  have h1 : G ∩ verts M' = (G ∩ verts M) ∩ verts M' := by
    rw [inter_assoc, inter_eq_right.2 hsub]
  rw [h1, hGS]
  ext y
  simp only [mem_inter, mem_union]
  exact ⟨fun ⟨h, h'⟩ => h.elim id fun h => (hEV y h h').elim, fun h => ⟨Or.inl h, hS.1 h⟩⟩

lemma Guarantee.mono {𝓒 : Finset (Finset α) → Prop} {r k l : ℕ} (hr : 1 ≤ r)
    (h : Guarantee 𝓒 r k) (hl : l ≤ k) : Guarantee 𝓒 r l := by
  intro F hF
  obtain ⟨M, hM, hk, hS⟩ := h F hF
  obtain ⟨M', hM', hl'⟩ := exists_subset_card_eq (hk ▸ hl)
  exact ⟨M', hM.mono hM', hl', hS.mono hM hr hM'⟩

variable [Fintype α]

lemma IsSystem.mul_card_le {r : ℕ} {M : Finset (Finset α)} (h : IsSystem r M) :
    r * #M ≤ Fintype.card α := by
  rw [← h.card_verts]; exact card_le_univ _

/-! ### Maximal families -/

omit [Fintype α] in
lemma intersecting_insert {F : Finset (Finset α)} (hF : (F : Set (Finset α)).Intersecting)
    {A : Finset α} (hA : A.Nonempty) (h : ∀ B ∈ F, ¬ Disjoint A B) :
    ((insert A F : Finset (Finset α)) : Set (Finset α)).Intersecting := by
  rw [coe_insert]
  exact hF.insert (by simpa using hA.ne_empty) fun B hB => h B hB

lemma exists_isMaxIntersecting {G : Finset (Finset α)}
    (hG : (G : Set (Finset α)).Intersecting) : ∃ F, G ⊆ F ∧ IsMaxIntersecting F :=
  Finite.exists_le_maximal hG

lemma exists_isMaxIntersectingSlice {h : ℕ} {G : Finset (Finset α)}
    (hG : (G : Set (Finset α)).Intersecting) (hh : ∀ A ∈ G, #A = h) :
    ∃ F, G ⊆ F ∧ IsMaxIntersectingSlice h F :=
  Finite.exists_le_maximal
    (p := fun G : Finset (Finset α) => (G : Set (Finset α)).Intersecting ∧ ∀ A ∈ G, #A = h)
    ⟨hG, hh⟩

/-- A maximal intersecting family contains one of any two complementary sets. -/
lemma IsMaxIntersecting.compl_mem [Nonempty α] {F : Finset (Finset α)} (hF : IsMaxIntersecting F)
    {A : Finset α} (hA : A ∉ F) : Aᶜ ∈ F := by
  have key : ∀ B : Finset α, B.Nonempty → (∀ C ∈ F, ¬ Disjoint B C) → B ∈ F := fun B hB h =>
    hF.2 (intersecting_insert hF.1 hB h) (subset_insert _ _) (mem_insert_self _ _)
  obtain rfl | hne := A.eq_empty_or_nonempty
  · refine key _ (by simp [univ_nonempty]) fun C hC => ?_
    simpa [disjoint_iff_inter_eq_empty] using hF.1.ne_bot hC
  · by_contra hAc
    apply hA
    refine key A hne fun C hC hd => ?_
    have hCA : C ⊆ Aᶜ := fun x hx => mem_compl.2 (disjoint_right.1 hd hx)
    have hC0 : C.Nonempty := nonempty_iff_ne_empty.2 (hF.1.ne_bot hC)
    exact hAc (key _ (hC0.mono hCA) fun D hD hd' => hF.1 hC hD (disjoint_of_subset_left hCA hd'))

/-- A maximal intersecting family of sets of half the size contains one of any two complementary
sets of that size. -/
lemma IsMaxIntersectingSlice.compl_mem {h : ℕ} (hh : 1 ≤ h) (hα : Fintype.card α = 2 * h)
    {F : Finset (Finset α)} (hF : IsMaxIntersectingSlice h F)
    {A : Finset α} (hAh : #A = h) (hA : A ∉ F) : Aᶜ ∈ F := by
  by_contra hAc
  apply hA
  refine hF.2 (y := insert A F) ⟨intersecting_insert hF.1.1 (card_pos.1 (by omega))
    fun C hC hd => ?_, ?_⟩ (subset_insert _ _) (mem_insert_self _ _)
  · have hCA : C ⊆ Aᶜ := fun x hx => mem_compl.2 (disjoint_right.1 hd hx)
    have : C = Aᶜ := eq_of_subset_of_card_le hCA (by rw [card_compl, hF.1.2 C hC]; omega)
    exact hAc (this ▸ hC)
  · intro B hB
    rcases mem_insert.1 hB with rfl | hB
    · exact hAh
    · exact hF.1.2 B hB

/-! ### Lower bounds -/

omit [Fintype α] in
/-- Every set with at least `r * k` elements contains an `r`-system of size `k`. -/
lemma exists_isSystem {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (Y : Finset α) (hY : r * k ≤ #Y) :
    ∃ M, IsSystem r M ∧ #M = k ∧ verts M ⊆ Y := by
  induction k with
  | zero => exact ⟨∅, ⟨by simp, by simp⟩, rfl, by simp [verts]⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hY
    obtain ⟨M, hM, hk, hV⟩ := ih (by omega)
    have hc : r ≤ #(Y \ verts M) := by
      rw [card_sdiff_of_subset hV, hM.card_verts, hk]; omega
    obtain ⟨A, hA, hAr⟩ := exists_subset_card_eq hc
    have hd : ∀ B ∈ M, Disjoint A B := fun B hB =>
      disjoint_left.2 fun x hx hx' => (mem_sdiff.1 (hA hx)).2 (subset_verts hB hx')
    have hAM : A ∉ M := fun h => by
      have := disjoint_self.1 (hd A h)
      rw [this] at hAr
      simp at hAr
      omega
    refine ⟨insert A M, ⟨?_, ?_⟩, by rw [card_insert_of_notMem hAM, hk], ?_⟩
    · intro B hB
      rcases mem_insert.1 hB with rfl | hB
      · exact hAr
      · exact hM.1 B hB
    · rw [coe_insert]
      exact hM.2.insert fun B hB _ => hd B hB
    · intro x hx
      obtain ⟨B, hB, hxB⟩ := mem_verts.1 hx
      rcases mem_insert.1 hB with rfl | hB
      · exact (mem_sdiff.1 (hA hxB)).1
      · exact hV (mem_verts.2 ⟨B, hB, hxB⟩)

/-- The lower bound of Theorem 1 for an arbitrary finite ground set. -/
theorem guarantee_of_mul_le [Nonempty α] {r k : ℕ} (hr : 1 ≤ r)
    (hk : (2 * r - 1) * k ≤ Fintype.card α) : Guarantee (α := α) IsMaxIntersecting r k := by
  intro F hF
  by_contra hcon
  push Not at hcon
  have key : ∀ M, IsSystem r M → #M = k → ∃ S, IsTransversal M S ∧ verts M \ S ∈ F := by
    intro M hM hMk
    have h1 := hcon M hM hMk
    simp only [Shatters, not_forall] at h1
    obtain ⟨S, hS, hno⟩ := h1
    push Not at hno
    refine ⟨S, hS, ?_⟩
    have h2 : S ∪ (verts M)ᶜ ∉ F := fun h => hno _ h (by
      ext x
      simp only [mem_inter, mem_union, mem_compl]
      have := @hS.1 x
      tauto)
    have h3 := hF.compl_mem h2
    convert h3 using 1
    ext x
    simp only [mem_sdiff, mem_union, mem_compl]
    tauto
  have hrk : (2 * r - 1) * k + k = 2 * (r * k) := by
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [show 2 * (q + 1) - 1 = 2 * q + 1 by omega]; ring
  have hkr : k ≤ r * k := Nat.le_mul_of_pos_left k hr
  obtain ⟨M, hM, hMk, _⟩ := exists_isSystem hr k (univ : Finset α) (by rw [card_univ]; omega)
  obtain ⟨S, hS, hSF⟩ := key M hM hMk
  have hc : #(verts M \ S) = r * k - k := by
    rw [card_sdiff_of_subset hS.1, hM.card_verts, hS.card hM, hMk]
  obtain ⟨M', hM', hMk', hV⟩ := exists_isSystem hr k (verts M \ S)ᶜ
    (by rw [card_compl, hc]; omega)
  obtain ⟨S', _, hSF'⟩ := key M' hM' hMk'
  exact hF.1 hSF hSF' (disjoint_left.2 fun x hx hx' =>
    mem_compl.1 (hV (mem_sdiff.1 hx').1) hx)

/-- The lower bound of Corollary 6 for an arbitrary finite ground set of even size. -/
theorem guarantee_slice_of_mul_le {r k h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hα : Fintype.card α = 2 * h) (hk : r * k ≤ h) :
    Guarantee (α := α) (IsMaxIntersectingSlice h) r k := by
  intro F hF
  by_contra hcon
  push Not at hcon
  have key : ∀ M, IsSystem r M → #M = k → ∃ S, IsTransversal M S ∧
      ∀ A ∈ F, A ∩ verts M ≠ S := by
    intro M hM hMk
    have h1 := hcon M hM hMk
    simp only [Shatters, not_forall] at h1
    obtain ⟨S, hS, hno⟩ := h1
    push Not at hno
    exact ⟨S, hS, hno⟩
  have hkr : k ≤ r * k := Nat.le_mul_of_pos_left k hr
  obtain ⟨M, hM, hMk, _⟩ := exists_isSystem hr k (univ : Finset α) (by rw [card_univ]; omega)
  have hVc : #(verts M) = r * k := by rw [hM.card_verts, hMk]
  obtain ⟨M', hM', hMk', hV⟩ := exists_isSystem hr k (verts M)ᶜ (by rw [card_compl, hVc]; omega)
  have hVc' : #(verts M') = r * k := by rw [hM'.card_verts, hMk']
  have hd : Disjoint (verts M) (verts M') :=
    disjoint_left.2 fun x hx hx' => mem_compl.1 (hV hx') hx
  obtain ⟨S, hS, hSF⟩ := key M hM hMk
  obtain ⟨S', hS', hSF'⟩ := key M' hM' hMk'
  have hBc : #(S ∪ (verts M' \ S')) = r * k := by
    rw [card_union_of_disjoint (disjoint_of_subset_left hS.1
      (disjoint_of_subset_right sdiff_subset hd)), card_sdiff_of_subset hS'.1, hVc',
      hS.card hM, hS'.card hM', hMk, hMk']
    omega
  obtain ⟨C, hC, hCc⟩ := exists_subset_card_eq (n := h - r * k) (s := (verts M ∪ verts M')ᶜ)
    (by rw [card_compl, card_union_of_disjoint hd, hVc, hVc']; omega)
  have hCd : ∀ x ∈ C, x ∉ verts M ∧ x ∉ verts M' := fun x hx => by
    simpa [not_or] using hC hx
  set A := S ∪ (verts M' \ S') ∪ C with hA
  have hAc : #A = h := by
    rw [hA, card_union_of_disjoint, hBc, hCc]
    · omega
    · refine disjoint_left.2 fun x hx hxC => ?_
      rcases mem_union.1 hx with hx | hx
      · exact (hCd x hxC).1 (hS.1 hx)
      · exact (hCd x hxC).2 (mem_sdiff.1 hx).1
  have h1 : A ∩ verts M = S := by
    ext x
    simp only [hA, mem_inter, mem_union, mem_sdiff]
    have h1 := @hS.1 x
    have h2 := hCd x
    have h3 : x ∈ verts M → x ∉ verts M' := fun h => disjoint_left.1 hd h
    tauto
  have h2 : Aᶜ ∩ verts M' = S' := by
    ext x
    simp only [hA, mem_inter, mem_union, mem_sdiff, mem_compl]
    have h1 := @hS'.1 x
    have h2 := hCd x
    have h3 : x ∈ verts M → x ∉ verts M' := fun h => disjoint_left.1 hd h
    have h4 := @hS.1 x
    tauto
  exact hSF' _ (hF.compl_mem hh hα hAc fun h => hSF A h h1) h2

/-! ### Reductions of the upper bounds -/

/-- Lemma 2. If the complements of suitable transversals of the `r`-systems of size `k` pairwise
intersect, then some maximal intersecting family shatters no `r`-system of size `k`. -/
theorem not_guarantee_of_crossing {r k : ℕ} (N : Finset (Finset α) → Finset α)
    (hN : ∀ M, IsSystem r M → #M = k → IsTransversal M (N M))
    (hP : ∀ M M', IsSystem r M → #M = k → IsSystem r M' → #M' = k →
      ¬ Disjoint (verts M \ N M) (verts M' \ N M')) :
    ¬ Guarantee (α := α) IsMaxIntersecting r k := by
  classical
  intro hG
  let G : Finset (Finset α) := {T | ∃ M, IsSystem r M ∧ #M = k ∧ T = verts M \ N M}
  have hmem : ∀ T, T ∈ G ↔ ∃ M, IsSystem r M ∧ #M = k ∧ T = verts M \ N M := fun T => by
    simp only [G, mem_filter, mem_univ, true_and]
  obtain ⟨F, hGF, hF⟩ := exists_isMaxIntersecting (G := G) (by
    intro A hA B hB
    obtain ⟨M, h1, h2, rfl⟩ := (hmem A).1 (mem_coe.1 hA)
    obtain ⟨M', h1', h2', rfl⟩ := (hmem B).1 (mem_coe.1 hB)
    exact hP M M' h1 h2 h1' h2')
  obtain ⟨M, hM, hk, hS⟩ := hG F hF
  obtain ⟨A, hA, hAS⟩ := hS _ (hN M hM hk)
  refine hF.1 hA (hGF ((hmem _).2 ⟨M, hM, hk, rfl⟩)) (disjoint_left.2 fun x hx hx' => ?_)
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hx'
  exact h2 (hAS ▸ mem_inter.2 ⟨hx, h1⟩)

/-- Lemma 8. For families of sets of half the size it suffices that for any two systems the
transversals or their complements in the systems intersect. -/
theorem not_guarantee_slice_of_crossing {r k h : ℕ} (hα : Fintype.card α = 2 * h)
    (N : Finset (Finset α) → Finset α)
    (hN : ∀ M, IsSystem r M → #M = k → IsTransversal M (N M))
    (hP : ∀ M M', IsSystem r M → #M = k → IsSystem r M' → #M' = k →
      ¬ Disjoint (verts M \ N M) (verts M' \ N M') ∨ ¬ Disjoint (N M) (N M')) :
    ¬ Guarantee (α := α) (IsMaxIntersectingSlice h) r k := by
  classical
  intro hG
  let G : Finset (Finset α) :=
    {T | #T = h ∧ ∃ M, IsSystem r M ∧ #M = k ∧ T ∩ verts M = verts M \ N M}
  have hmem : ∀ T, T ∈ G ↔ #T = h ∧ ∃ M, IsSystem r M ∧ #M = k ∧
      T ∩ verts M = verts M \ N M := fun T => by
    simp only [G, mem_filter, mem_univ, true_and]
  obtain ⟨F, hGF, hF⟩ := exists_isMaxIntersectingSlice (h := h) (G := G) (by
    intro A hA B hB hd
    obtain ⟨hAh, M, h1, h2, h3⟩ := (hmem A).1 (mem_coe.1 hA)
    obtain ⟨hBh, M', h1', h2', h3'⟩ := (hmem B).1 (mem_coe.1 hB)
    have hBA : B = Aᶜ := eq_of_subset_of_card_le
      (fun x hx => mem_compl.2 (disjoint_right.1 hd hx)) (by rw [card_compl]; omega)
    have hAx : ∀ x ∈ verts M, (x ∈ A ↔ x ∉ N M) := fun x hx => by
      have := congrArg (x ∈ ·) h3
      simpa [hx] using this
    have hBx : ∀ x ∈ verts M', (x ∉ A ↔ x ∉ N M') := fun x hx => by
      have := congrArg (x ∈ ·) h3'
      simpa [hx, hBA] using this
    rcases hP M M' h1 h2 h1' h2' with h | h
    · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 h
      obtain ⟨a, b⟩ := mem_sdiff.1 hx
      obtain ⟨a', b'⟩ := mem_sdiff.1 hx'
      exact (hBx x a').2 b' ((hAx x a).2 b)
    · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 h
      have a := (hN M h1 h2).1 hx
      have a' := (hN M' h1' h2').1 hx'
      have := hAx x a
      have := hBx x a'
      tauto) fun A hA => ((hmem A).1 hA).1
  obtain ⟨M, hM, hk, hS⟩ := hG F hF
  obtain ⟨A, hA, hAS⟩ := hS _ (hN M hM hk)
  have hAc : Aᶜ ∈ G := (hmem _).2 ⟨by rw [card_compl, hF.1.2 A hA]; omega, M, hM, hk, by
    rw [← hAS]
    ext x
    simp only [mem_inter, mem_compl, mem_sdiff]
    tauto⟩
  exact hF.1.1 hA (hGF hAc) disjoint_compl_right

/-! ### The guaranteed sizes are attained maxima -/

lemma Guarantee.mul_le {𝓒 : Finset (Finset α) → Prop} {r k : ℕ} (h : Guarantee 𝓒 r k)
    (h𝓒 : ∃ F, 𝓒 F) : r * k ≤ Fintype.card α := by
  obtain ⟨F, hF⟩ := h𝓒
  obtain ⟨M, hM, rfl, _⟩ := h F hF
  exact hM.mul_card_le

lemma bddAbove_guarantee {𝓒 : Finset (Finset α) → Prop} {r : ℕ} (hr : 1 ≤ r)
    (h𝓒 : ∃ F, 𝓒 F) : BddAbove {k | Guarantee 𝓒 r k} :=
  ⟨Fintype.card α, fun k hk => (Nat.le_mul_of_pos_left k hr).trans (Guarantee.mul_le hk h𝓒)⟩

lemma exists_isMaxIntersecting' : ∃ F : Finset (Finset α), IsMaxIntersecting F :=
  (exists_isMaxIntersecting (G := ∅) (by simp [Set.Intersecting])).imp fun _ h => h.2

lemma exists_isMaxIntersectingSlice' (h : ℕ) :
    ∃ F : Finset (Finset α), IsMaxIntersectingSlice h F :=
  (exists_isMaxIntersectingSlice (h := h) (G := ∅) (by simp [Set.Intersecting])
    (by simp)).imp fun _ h => h.2

omit [Fintype α] in
lemma sSup_guarantee_lt {𝓒 : Finset (Finset α) → Prop} {r k : ℕ} (hr : 1 ≤ r) (hk : 0 < k)
    (hbdd : BddAbove {k | Guarantee 𝓒 r k}) (h : ¬ Guarantee 𝓒 r k) :
    sSup {k | Guarantee 𝓒 r k} < k := by
  by_contra hcon
  have hne : {k | Guarantee 𝓒 r k}.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [h0] at hcon
    simp at hcon
    omega
  exact h ((Nat.sSup_mem hne hbdd : Guarantee 𝓒 r _).mono hr (not_lt.1 hcon))

/-- For `n ≥ 1` the number `kstar r n` is the largest guaranteed size. -/
theorem isGreatest_kstar {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    IsGreatest {k | Guarantee (α := Fin n) IsMaxIntersecting r k} (kstar r n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb := bddAbove_guarantee (α := Fin n) hr exists_isMaxIntersecting'
  exact ⟨Nat.sSup_mem ⟨0, guarantee_of_mul_le hr (by simp)⟩ hb, fun k hk => le_csSup hb hk⟩

/-- For even `n ≥ 2` the number `kSlice r n` is the largest guaranteed size. -/
theorem isGreatest_kSlice {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (he : Even n) :
    IsGreatest {k | Guarantee (α := Fin n) (IsMaxIntersectingSlice (n / 2)) r k} (kSlice r n) := by
  have hb := bddAbove_guarantee (α := Fin n) hr (exists_isMaxIntersectingSlice' (n / 2))
  obtain ⟨h, rfl⟩ := he
  exact ⟨Nat.sSup_mem ⟨0, guarantee_slice_of_mul_le hr (by omega)
    (by rw [Fintype.card_fin]; omega) (by simp)⟩ hb, fun k hk => le_csSup hb hk⟩

lemma kstar_lt {r n k : ℕ} (hr : 1 ≤ r) (hk : 0 < k)
    (h : ¬ Guarantee (α := Fin n) IsMaxIntersecting r k) : kstar r n < k :=
  sSup_guarantee_lt hr hk (bddAbove_guarantee hr exists_isMaxIntersecting') h

lemma kSlice_lt {r n k : ℕ} (hr : 1 ≤ r) (hk : 0 < k)
    (h : ¬ Guarantee (α := Fin n) (IsMaxIntersectingSlice (n / 2)) r k) : kSlice r n < k :=
  sSup_guarantee_lt hr hk (bddAbove_guarantee hr (exists_isMaxIntersectingSlice' _)) h

/-- The lower bound of Theorem 1. -/
theorem div_le_kstar {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) : n / (2 * r - 1) ≤ kstar r n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact (isGreatest_kstar hr hn).2
    (guarantee_of_mul_le hr (by rw [Fintype.card_fin]; exact Nat.mul_div_le _ _))

/-- The lower bound of Corollary 6. -/
theorem div_le_kSlice {r n : ℕ} (hr : 1 ≤ r) (he : Even n) : n / (2 * r) ≤ kSlice r n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  refine (isGreatest_kSlice hr hn he).2 (guarantee_slice_of_mul_le hr ?_ ?_ ?_)
  · obtain ⟨h, rfl⟩ := he; omega
  · obtain ⟨h, rfl⟩ := he; rw [Fintype.card_fin]; omega
  · rw [← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _

/-- The trivial upper bound for `kstar`. -/
lemma mul_kstar_le {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) : r * kstar r n ≤ n := by
  simpa using Guarantee.mul_le (isGreatest_kstar hr hn).1 exists_isMaxIntersecting'

end ShatteredMatchings
