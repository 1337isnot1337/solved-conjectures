import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Chain
import Mathlib.Tactic.Linarith

/-!
# Paired compressions of downsets

The first part of the reduction of Li and Wu: a paired compression of a downset does not decrease the
largest size of a family without chains of `k + 1` sets. Such families are encoded by decreasing
sequences of `k` downsets.
-/

open Finset

namespace DeepIntersectingShadows

variable {α : Type*}

/-- A `k`-Sperner family: every chain has at most `k` members. -/
def KSperner (k : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ C ⊆ F, IsChain (· ⊆ ·) (C : Set (Finset α)) → #C ≤ k

/-- A `k`-Sperner family is one with a strictly increasing height function below `k`. -/
lemma kSperner_iff {k : ℕ} {F : Finset (Finset α)} : KSperner k F ↔
    ∃ h : Finset α → ℕ, (∀ A ∈ F, h A < k) ∧ ∀ A ∈ F, ∀ B ∈ F, A ⊂ B → h A < h B := by
  classical
  constructor
  · intro hF
    let S : Finset α → Finset (Finset (Finset α)) := fun A => F.powerset.filter fun C =>
      IsChain (· ⊆ ·) (C : Set (Finset α)) ∧ ∀ X ∈ C, X ⊂ A
    have hS : ∀ {A C}, C ∈ S A ↔ C ⊆ F ∧ IsChain (· ⊆ ·) (C : Set (Finset α)) ∧ ∀ X ∈ C, X ⊂ A := by
      intro A C; simp [S]
    have hins : ∀ {A C}, A ∈ F → C ∈ S A → insert A C ⊆ F ∧
        IsChain (· ⊆ ·) ((insert A C : Finset (Finset α)) : Set (Finset α)) ∧ #(insert A C) = #C + 1 := by
      intro A C hA hC
      obtain ⟨h1, h2, h3⟩ := hS.1 hC
      refine ⟨insert_subset hA h1, ?_, card_insert_of_notMem fun h => (h3 A h).ne rfl⟩
      rw [coe_insert]
      exact h2.insert fun X hX _ => Or.inr (h3 X hX).subset
    refine ⟨fun A => (S A).sup card, fun A hA => ?_, fun A hA B hB hAB => ?_⟩
    · have h0 : (∅ : Finset (Finset α)) ∈ S A := hS.2 ⟨empty_subset _, by simp, by simp⟩
      obtain ⟨C, hC, h1⟩ := exists_mem_eq_sup (S A) ⟨∅, h0⟩ card
      obtain ⟨h2, h3, h4⟩ := hins hA hC
      have := hF _ h2 h3
      simp only [h1]; omega
    · have h0 : (∅ : Finset (Finset α)) ∈ S A := hS.2 ⟨empty_subset _, by simp, by simp⟩
      obtain ⟨C, hC, h1⟩ := exists_mem_eq_sup (S A) ⟨∅, h0⟩ card
      obtain ⟨h2, h3, h4⟩ := hins hA hC
      have h5 : insert A C ∈ S B := hS.2 ⟨h2, h3, fun X hX => by
        rcases mem_insert.1 hX with rfl | hX
        · exact hAB
        · exact ((hS.1 hC).2.2 X hX).trans hAB⟩
      have := le_sup (f := card) h5
      simp only [h1]; omega
  · rintro ⟨h, h1, h2⟩ C hC hc
    rw [← card_range k]
    refine card_le_card_of_injOn h (fun A hA => mem_coe.2 (mem_range.2 (h1 A (hC hA)))) ?_
    intro A hA B hB hAB
    by_contra hne
    rcases hc hA hB hne with h3 | h3
    · exact (h2 A (hC hA) B (hC hB) (h3.ssubset_of_ne hne)).ne hAB
    · exact (h2 B (hC hB) A (hC hA) (h3.ssubset_of_ne (Ne.symm hne))).ne hAB.symm

lemma KSperner.mono {k : ℕ} {F G : Finset (Finset α)} (h : KSperner k F) (hG : G ⊆ F) :
    KSperner k G := fun C hC => h C (hC.trans hG)

/-- A family that is closed under passing to subsets. -/
def Down (E : Finset (Finset α)) : Prop := ∀ X ∈ E, ∀ Y ⊆ X, Y ∈ E

variable [DecidableEq α]

lemma down_iff {E : Finset (Finset α)} : Down E ↔ E.shadow ⊆ E := by
  constructor
  · intro h X hX
    obtain ⟨a, _, h1⟩ := mem_shadow_iff_insert_mem.1 hX
    exact h _ h1 _ (subset_insert _ _)
  · intro h X
    induction hn : #X using Nat.strong_induction_on generalizing X with
    | _ n ih =>
      intro hX Y hY
      rcases eq_or_ne Y X with rfl | hne
      · exact hX
      · obtain ⟨a, ha, haY⟩ := exists_of_ssubset (hY.ssubset_of_ne hne)
        exact ih _ (by rw [← hn]; exact card_erase_lt_of_mem ha) _ rfl
          (h (erase_mem_shadow hX ha)) Y (subset_erase.2 ⟨hY, haY⟩)

/-- Families without long chains inside `D`, encoded by `k` nested downsets. -/
lemma exists_kSperner_iff {k m : ℕ} {D : Finset (Finset α)} (hD : Down D) :
    (∃ F ⊆ D, KSperner k F ∧ m ≤ #F) ↔ ∃ I : ℕ → Finset (Finset α), (∀ i, Down (I i)) ∧
      (∀ i, I i ⊆ D) ∧ (∀ i, I (i + 1) ⊆ I i) ∧
      m + ∑ i ∈ range k, #((I i).shadow ∪ I (i + 1)) ≤ ∑ i ∈ range k, #(I i) := by
  classical
  constructor
  · rintro ⟨F, hF, hk, hm⟩
    obtain ⟨h, h1, h2⟩ := kSperner_iff.1 hk
    let I : ℕ → Finset (Finset α) := fun i => D.filter fun X => ∃ B ∈ F, X ⊆ B ∧ h B + i < k
    have hI : ∀ {i X}, X ∈ I i ↔ X ∈ D ∧ ∃ B ∈ F, X ⊆ B ∧ h B + i < k := by simp [I]
    have hdown : ∀ i, Down (I i) := fun i X hX Y hY => by
      obtain ⟨h3, B, h4, h5, h6⟩ := hI.1 hX
      exact hI.2 ⟨hD X h3 Y hY, B, h4, hY.trans h5, h6⟩
    have hdec : ∀ i, I (i + 1) ⊆ I i := fun i X hX => by
      obtain ⟨h3, B, h4, h5, h6⟩ := hI.1 hX
      exact hI.2 ⟨h3, B, h4, h5, by omega⟩
    refine ⟨I, hdown, fun i => filter_subset _ _, hdec, ?_⟩
    have h3 : ∀ i ∈ range k, #(F.filter fun A => k - 1 - h A = i) + #((I i).shadow ∪ I (i + 1)) ≤
        #(I i) := fun i hi => by
      rw [mem_range] at hi
      rw [← card_union_of_disjoint]
      · refine card_le_card (union_subset (fun A hA => ?_)
          (union_subset (down_iff.1 (hdown i)) (hdec i)))
        obtain ⟨h4, h5⟩ := mem_filter.1 hA
        exact hI.2 ⟨hF h4, A, h4, Subset.rfl, by have := h1 A h4; omega⟩
      · refine disjoint_left.2 fun A hA hA' => ?_
        obtain ⟨h4, h5⟩ := mem_filter.1 hA
        have h7 := h1 A h4
        rcases mem_union.1 hA' with h6 | h6
        · obtain ⟨a, ha, h8⟩ := mem_shadow_iff_insert_mem.1 h6
          obtain ⟨-, B, h9, h10, h11⟩ := hI.1 h8
          have := h2 A h4 B h9 ((ssubset_insert ha).trans_subset h10)
          omega
        · obtain ⟨-, B, h9, h10, h11⟩ := hI.1 h6
          rcases eq_or_ne A B with rfl | hne
          · omega
          · have := h2 A h4 B h9 (h10.ssubset_of_ne hne)
            omega
    have h4 := sum_le_sum h3
    rw [sum_add_distrib, ← card_eq_sum_card_fiberwise (f := fun A => k - 1 - h A) (s := F)
      (t := range k) fun A hA => mem_coe.2 (mem_range.2 (by have := h1 A hA; show k - 1 - h A < k; omega))] at h4
    omega
  · rintro ⟨I, h1, h2, h3, h4⟩
    have hanti : Antitone I := antitone_nat_of_succ_le h3
    let M : ℕ → Finset (Finset α) := fun i => I i \ ((I i).shadow ∪ I (i + 1))
    have hM : ∀ {i j A}, i < j → A ∈ M i → A ∉ M j := fun {i j A} hij hA hA' => by
      refine (mem_sdiff.1 hA).2 (mem_union_right _ ?_)
      exact hanti (by omega : i + 1 ≤ j) (mem_sdiff.1 hA').1
    refine ⟨(range k).biUnion M, fun A hA => ?_, ?_, ?_⟩
    · obtain ⟨i, _, hi⟩ := mem_biUnion.1 hA
      exact h2 i (mem_sdiff.1 hi).1
    · have hex : ∀ A ∈ (range k).biUnion M, ∃ i < k, A ∈ M i := fun A hA => by
        simpa using hA
      choose! e he1 he2 using hex
      refine kSperner_iff.2 ⟨fun A => k - 1 - e A, fun A hA => ?_, fun A hA B hB hAB => ?_⟩
      · have := he1 A hA; change k - 1 - e A < k; omega
      · have h5 := he1 A hA
        have h6 := he1 B hB
        have : e B < e A := by
          by_contra hle
          have h7 : B ∈ I (e A) := hanti (not_lt.1 hle) (mem_sdiff.1 (he2 B hB)).1
          obtain ⟨a, ha, haA⟩ := exists_of_ssubset hAB
          exact (mem_sdiff.1 (he2 A hA)).2 (mem_union_left _ (mem_shadow_iff_insert_mem.2
            ⟨a, haA, h1 _ B h7 _ (insert_subset ha hAB.subset)⟩))
        change k - 1 - e A < k - 1 - e B
        omega
    · rw [card_biUnion fun i _ j _ hij => disjoint_left.2 fun A hA hA' => by
        rcases lt_or_gt_of_ne hij with h | h
        · exact hM h hA hA'
        · exact hM h hA' hA]
      have h5 : ∀ i ∈ range k, #(M i) + #((I i).shadow ∪ I (i + 1)) = #(I i) := fun i _ =>
        card_sdiff_add_card_eq_card (union_subset (down_iff.1 (h1 i)) (h3 i))
      have h6 := sum_congr rfl h5
      rw [sum_add_distrib] at h6
      omega

/-- The data of a paired compression: an involution that fixes the point `v`. -/
structure Pairing (σ : α → α) (v : α) : Prop where
  invol : ∀ x, σ (σ x) = x
  fix : σ v = v

/-- The partner of a set. -/
def pt (σ : α → α) (v : α) (X : Finset α) : Finset α :=
  if v ∈ X then (X.erase v).image σ else insert v (X.image σ)

section

variable {σ : α → α} {v : α}

omit [DecidableEq α] in
lemma Pairing.inj (h : Pairing σ v) : Function.Injective σ := fun x y hxy => by
  rw [← h.invol x, hxy, h.invol]

lemma Pairing.mem_image (h : Pairing σ v) {X : Finset α} {x : α} : x ∈ X.image σ ↔ σ x ∈ X := by
  rw [Finset.mem_image]
  exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [h.invol], fun hx => ⟨_, hx, h.invol x⟩⟩

lemma Pairing.mem_pt (h : Pairing σ v) {X : Finset α} {x : α} :
    x ∈ pt σ v X ↔ if x = v then v ∉ X else σ x ∈ X := by
  have h1 : ∀ {x}, σ x = v ↔ x = v := fun {x} =>
    ⟨fun hx => by rw [← h.invol x, hx, h.fix], fun hx => by rw [hx, h.fix]⟩
  unfold pt
  split_ifs with h2 h3 h3
  · subst h3; simp [h.mem_image, h.fix, h2]
  · rw [h.mem_image, mem_erase, Ne, h1]; tauto
  · subst h3; simp [h2]
  · rw [mem_insert, h.mem_image]; tauto

lemma Pairing.mem_pt_self (h : Pairing σ v) {X : Finset α} : v ∈ pt σ v X ↔ v ∉ X := by
  rw [h.mem_pt, ite_eq_left rfl]

lemma Pairing.pt_pt (h : Pairing σ v) (X : Finset α) : pt σ v (pt σ v X) = X := by
  ext x
  have h1 : σ x = v ↔ x = v :=
    ⟨fun hx => by rw [← h.invol x, hx, h.fix], fun hx => by rw [hx, h.fix]⟩
  rw [h.mem_pt]
  split_ifs with h2
  · rw [h.mem_pt_self, h2, not_not]
  · rw [h.mem_pt, ite_eq_right (h1.not.2 h2), h.invol]

lemma Pairing.pt_insert (h : Pairing σ v) {X : Finset α} {a : α} (ha : a ∉ X) (hav : a ≠ v) :
    σ a ∉ pt σ v X ∧ pt σ v (insert a X) = insert (σ a) (pt σ v X) := by
  have h1 : σ a ≠ v := fun hx => hav (by rw [← h.invol a, hx, h.fix])
  refine ⟨by rw [h.mem_pt, ite_eq_right h1, h.invol]; exact ha, ?_⟩
  ext x
  rw [mem_insert, h.mem_pt, h.mem_pt]
  split_ifs with h2
  · subst h2; rw [mem_insert]; constructor
    · intro h3; exact Or.inr fun h4 => h3 (Or.inr h4)
    · rintro (h3 | h3)
      · exact absurd h3.symm h1
      · rintro (h4 | h4); exacts [hav h4.symm, h3 h4]
  · rw [mem_insert, h.inj.eq_iff' (h.invol a)]

lemma Pairing.card_pt (h : Pairing σ v) {X : Finset α} (hX : v ∉ X) : #(pt σ v X) = #X + 1 := by
  rw [pt, ite_eq_right hX, card_insert_of_notMem, card_image_of_injective _ h.inj]
  rwa [h.mem_image, h.fix]

variable [Fintype α]

/-- The paired compression of a family. -/
def cmp (σ : α → α) (v : α) (E : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter fun X => if v ∈ X then X ∈ E ∧ pt σ v X ∈ E else X ∈ E ∨ pt σ v X ∈ E

lemma mem_cmp {E : Finset (Finset α)} {X : Finset α} :
    X ∈ cmp σ v E ↔ if v ∈ X then X ∈ E ∧ pt σ v X ∈ E else X ∈ E ∨ pt σ v X ∈ E := by simp [cmp]

lemma cmp_mono {E E' : Finset (Finset α)} (h : E ⊆ E') : cmp σ v E ⊆ cmp σ v E' := fun X hX => by
  rw [mem_cmp] at hX ⊢
  split_ifs at hX ⊢
  · exact ⟨h hX.1, h hX.2⟩
  · exact hX.imp (fun x => h x) (fun x => h x)

/-- A paired compression is a bijection that only replaces sets by smaller ones. -/
lemma Pairing.cmp_eq (h : Pairing σ v) (E : Finset (Finset α)) : ∃ φ : Finset α → Finset α,
    Set.InjOn φ E ∧ E.image φ = cmp σ v E ∧ ∀ X ∈ E, #(φ X) ≤ #X ∧ (φ X ≠ X → #(φ X) < #X) := by
  have hc : ∀ {X}, v ∈ X → #(pt σ v X) < #X := fun {X} hX => by
    have h1 := h.card_pt (X := pt σ v X) (by rw [h.mem_pt_self, not_not]; exact hX)
    rw [h.pt_pt] at h1; omega
  refine ⟨fun X => if v ∈ X ∧ pt σ v X ∉ E then pt σ v X else X, fun X hX Y hY hXY => ?_, ?_,
    fun X hX => ?_⟩
  · simp only at hXY
    split_ifs at hXY with h1 h2 h2
    · rw [← h.pt_pt X, hXY, h.pt_pt]
    · exact absurd (hXY ▸ hY) h1.2
    · exact absurd (hXY ▸ hX) h2.2
    · exact hXY
  · ext X
    rw [Finset.mem_image, mem_cmp]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      by_cases h1 : v ∈ Y ∧ pt σ v Y ∉ E
      · rw [ite_eq_left h1, ite_eq_right (by rw [h.mem_pt_self, not_not]; exact h1.1), h.pt_pt]
        exact Or.inr hY
      · rw [ite_eq_right h1]
        split_ifs with h2
        · exact ⟨hY, by_contra fun h3 => h1 ⟨h2, h3⟩⟩
        · exact Or.inl hY
    · intro hX
      split_ifs at hX with h1
      · exact ⟨X, hX.1, ite_eq_right fun h2 => h2.2 hX.2⟩
      · by_cases h2 : X ∈ E
        · exact ⟨X, h2, ite_eq_right fun h3 => h1 h3.1⟩
        · refine ⟨pt σ v X, hX.resolve_left h2, ?_⟩
          rw [h.pt_pt, ite_eq_left ⟨h.mem_pt_self.2 h1, h2⟩]
  · simp only
    split_ifs with h1
    · exact ⟨(hc h1.1).le, fun _ => hc h1.1⟩
    · exact ⟨le_rfl, fun h2 => absurd rfl h2⟩

lemma Pairing.card_cmp (h : Pairing σ v) (E : Finset (Finset α)) : #(cmp σ v E) = #E := by
  obtain ⟨φ, h1, h2, -⟩ := h.cmp_eq E
  rw [← h2, card_image_of_injOn h1]

/-- A paired compression that moves something decreases the total size. -/
lemma Pairing.sum_cmp (h : Pairing σ v) {E : Finset (Finset α)} (hE : cmp σ v E ≠ E) :
    ∑ X ∈ cmp σ v E, #X < ∑ X ∈ E, #X := by
  obtain ⟨φ, h1, h2, h3⟩ := h.cmp_eq E
  rw [← h2, sum_image h1]
  refine sum_lt_sum (fun X hX => (h3 X hX).1) ?_
  by_contra hcon
  push Not at hcon
  refine hE ?_
  have h4 : ∀ X ∈ E, φ X = X := fun X hX => by_contra fun h5 =>
    absurd ((h3 X hX).2 h5) (not_lt.2 (hcon X hX))
  rw [← h2, image_congr (fun X hX => h4 X hX), image_id']

/-- The shadow of a compressed family lies in the compressed shadow. -/
lemma Pairing.shadow_cmp (h : Pairing σ v) (E : Finset (Finset α)) :
    (cmp σ v E).shadow ⊆ cmp σ v E.shadow := by
  intro X hX
  obtain ⟨a, ha, hY⟩ := mem_shadow_iff_insert_mem.1 hX
  have key : a ≠ v → pt σ v (insert a X) ∈ E → pt σ v X ∈ E.shadow := fun hav h1 => by
    obtain ⟨h2, h3⟩ := h.pt_insert ha hav
    exact mem_shadow_iff_insert_mem.2 ⟨σ a, h2, h3 ▸ h1⟩
  rw [mem_cmp] at hY ⊢
  rcases eq_or_ne a v with rfl | hav
  · rw [ite_eq_left (mem_insert_self _ _)] at hY
    rw [ite_eq_right ha]
    exact Or.inl (mem_shadow_iff_insert_mem.2 ⟨a, ha, hY.1⟩)
  · have hv : v ∈ insert a X ↔ v ∈ X := by rw [mem_insert]; tauto
    simp only [hv] at hY
    split_ifs at hY ⊢ with h1
    · exact ⟨mem_shadow_iff_insert_mem.2 ⟨a, ha, hY.1⟩, key hav hY.2⟩
    · exact hY.imp (fun h2 => mem_shadow_iff_insert_mem.2 ⟨a, ha, h2⟩) (key hav)

lemma Pairing.down_cmp (h : Pairing σ v) {E : Finset (Finset α)} (hE : Down E) :
    Down (cmp σ v E) :=
  down_iff.2 ((h.shadow_cmp E).trans (cmp_mono (down_iff.1 hE)))

/-- A paired compression does not decrease the largest size of a `k`-Sperner subfamily. -/
lemma Pairing.exists_kSperner (h : Pairing σ v) {k m : ℕ} {D : Finset (Finset α)} (hD : Down D)
    (hF : ∃ F ⊆ D, KSperner k F ∧ m ≤ #F) : ∃ F ⊆ cmp σ v D, KSperner k F ∧ m ≤ #F := by
  obtain ⟨I, h1, h2, h3, h4⟩ := (exists_kSperner_iff hD).1 hF
  refine (exists_kSperner_iff (h.down_cmp hD)).2 ⟨fun i => cmp σ v (I i),
    fun i => h.down_cmp (h1 i), fun i => cmp_mono (h2 i), fun i => cmp_mono (h3 i), ?_⟩
  simp only [h.card_cmp]
  refine le_trans (Nat.add_le_add_left (sum_le_sum fun i _ => ?_) m) h4
  rw [← h.card_cmp ((I i).shadow ∪ I (i + 1))]
  exact card_le_card (union_subset ((h.shadow_cmp _).trans (cmp_mono subset_union_left))
    (cmp_mono subset_union_right))

end

end DeepIntersectingShadows
