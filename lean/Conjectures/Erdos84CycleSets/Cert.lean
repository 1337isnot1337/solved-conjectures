import Conjectures.Erdos84CycleSets.Links
import Conjectures.Erdos84CycleSets.Ranks
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt

/-!
# Certificates

The two kinds of certificates of `SQUARE-ROOT.md`, Section 1, and the two ways of using them that do
not involve a cut: many links with disjoint intervals, and many disjoint intervals which each have
several path lengths.
-/

set_option linter.style.header false

open Finset

namespace Erdos84CycleSets

/-- The sums of the submultisets of a multiset. -/
def subsetSums (M : Multiset ℕ) : Set ℕ := {x | ∃ I ≤ M, I.sum = x}

/-- A set of lengths with a short description. Either it is the set of cycle lengths of a rim together
with at most `q / D` paths of length one or two, or it arises from one length `h` by subtracting the
subset sums of a multiset of positive integers with at most `⌈3 √q⌉` distinct values. In the second
case all lengths are at least `3`. -/
def IsDescribed (n q D : ℕ) (C : Set ℕ) : Prop :=
  (∃ (c : ℕ → Fin n) (h : ℕ) (P : Finset (ShortPath (Fin n))), 3 ≤ h ∧ h ≤ n ∧
    Set.InjOn c (Set.Icc 1 h) ∧ #P * D ≤ q ∧ C = cycleLengths (unionGraph c h P)) ∨
  ∃ (h : ℕ) (M : Multiset ℕ), h ≤ n ∧ (∀ x ∈ M, 0 < x) ∧ #M.toFinset ≤ ⌈3 * √(q : ℝ)⌉₊ ∧
    M.sum + 3 ≤ h ∧ C = {k | ∃ x ∈ subsetSums M, k + x = h}

/-- No described set with at least `q` lengths is contained in the set `S`. -/
def NoDescribed (n q D : ℕ) (S : Set ℕ) : Prop :=
  ∀ C ⊆ S, IsDescribed n q D C → C.ncard < q

/-- The certificates of `SQUARE-ROOT.md`, Section 1. The first kind uses at most `q / L ^ 2` paths. -/
def IsCertificate (n q L : ℕ) (C : Set ℕ) : Prop := IsDescribed n q (L ^ 2) C

/-- No certificate with at least `q` lengths is contained in the set `S`. -/
def NoCertificate (n q L : ℕ) (S : Set ℕ) : Prop :=
  ∀ C ⊆ S, IsCertificate n q L C → C.ncard < q

lemma cycleLengths_subset_Icc {n : ℕ} (G : SimpleGraph (Fin n)) :
    cycleLengths G ⊆ Set.Icc 3 n := by
  rintro k ⟨v, p, hp, rfl⟩
  refine ⟨hp.three_le_length, ?_⟩
  have h1 := hp.support_nodup.length_le_card
  simpa using h1

lemma cycleLengths_finite {n : ℕ} (G : SimpleGraph (Fin n)) : (cycleLengths G).Finite :=
  (Set.finite_Icc 3 n).subset (cycleLengths_subset_Icc G)

section

variable {n q L : ℕ} {G : SimpleGraph (Fin n)} {c : ℕ → Fin n} {h s : ℕ} {w : ℕ × ℕ → Fin n}
  {F X : Finset (ℕ × ℕ)}

lemma Rim.le_card (hr : Rim G c h) : h ≤ n := by
  have := card_le_card_of_injOn (s := Icc 1 h) (t := univ) c (fun _ _ => mem_univ _)
    (by simpa using hr.inj)
  simpa using this

/-- Few links generate fewer than `q` cycle lengths. -/
lemma NoDescribed.links {D : ℕ} (hC : NoDescribed n q D (cycleLengths G)) (hL : Links G c h s w F)
    (hX : X ⊆ F) (hXc : #X * D ≤ q) {T : Finset ℕ} (hT : (T : Set ℕ) ⊆ cycLens c h s w X) :
    #T < q := by
  classical
  have h1 := hC (cycLens c h s w X) ((cycLens_mono hX).trans hL.cycLens_subset)
    (.inl ⟨c, h, X.image (toShort c s w), hL.rim.three_le, hL.rim.le_card, hL.rim.inj,
      (Nat.mul_le_mul_right _ card_image_le).trans hXc, by
        rw [cycLens, linkGraph, coe_image]⟩)
  have h2 := Set.ncard_le_ncard hT (cycleLengths_finite _)
  rw [Set.ncard_coe_finset] at h2
  omega

lemma NoCertificate.links (hC : NoCertificate n q L (cycleLengths G)) (hL : Links G c h s w F)
    (hX : X ⊆ F) (hXc : #X * L ^ 2 ≤ q) {T : Finset ℕ} (hT : (T : Set ℕ) ⊆ cycLens c h s w X) :
    #T < q := NoDescribed.links (D := L ^ 2) hC hL hX hXc hT

/-! ### Disjoint links -/

lemma exists_submultiset {α : Type*} (D : Finset α) (σ : α → ℕ) {I : Multiset ℕ}
    (hI : I ≤ D.val.map σ) : ∃ E ⊆ D, E.val.map σ = I := by
  obtain ⟨l, hl⟩ := Quot.exists_rep D.val
  have hl' : (l : Multiset α) = D.val := hl
  rw [← hl', Multiset.map_coe] at hI
  obtain ⟨i, rfl⟩ := Quot.exists_rep I
  obtain ⟨i', h1, h2⟩ := (Multiset.coe_le.1 hI)
  obtain ⟨l', h3, rfl⟩ := List.sublist_map_iff.1 h2
  have h4 : l'.Nodup := h3.nodup (by rw [← Multiset.coe_nodup, hl']; exact D.nodup)
  refine ⟨⟨(l' : Multiset α), h4⟩, fun x hx => ?_, Multiset.coe_eq_coe.2 h1⟩
  rw [← mem_val, ← hl']
  exact h3.subset hx

lemma subsetSums_finite (M : Multiset ℕ) : (subsetSums M).Finite :=
  (Set.finite_Icc 0 M.sum).subset fun x ⟨I, hI, h⟩ => ⟨Nat.zero_le _, h ▸ by
    obtain ⟨J, rfl⟩ := Multiset.le_iff_exists_add.1 hI
    simp⟩

lemma subsetSums_mono {M N : Multiset ℕ} (h : M ≤ N) : subsetSums M ⊆ subsetSums N :=
  fun _ ⟨I, hI, h1⟩ => ⟨I, hI.trans h, h1⟩

lemma le_sum_of_mem_subsetSums {M : Multiset ℕ} {x : ℕ} (h : x ∈ subsetSums M) : x ≤ M.sum := by
  obtain ⟨I, hI, rfl⟩ := h
  obtain ⟨J, rfl⟩ := Multiset.le_iff_exists_add.1 hI
  simp

/-- Positive integers have at least as many nonzero subset sums as elements. -/
lemma card_lt_subsetSums (M : Multiset ℕ) (hM : ∀ x ∈ M, 0 < x) :
    M.card < (subsetSums M).ncard := by
  induction M using Multiset.induction with
  | empty =>
    have : (0 : ℕ) ∈ subsetSums 0 := ⟨0, le_rfl, rfl⟩
    have := (Set.ncard_pos (subsetSums_finite 0)).2 ⟨0, this⟩
    simpa using this
  | cons a M ih =>
    have h1 := ih fun x hx => hM x (Multiset.mem_cons_of_mem hx)
    have h2 : insert (a + M.sum) (subsetSums M) ⊆ subsetSums (a ::ₘ M) := by
      refine Set.insert_subset ⟨_, le_rfl, by simp⟩ (subsetSums_mono (Multiset.le_cons_self _ _))
    have h3 := Set.ncard_le_ncard h2 (subsetSums_finite _)
    rw [Set.ncard_insert_of_notMem (fun h4 => by
      have := le_sum_of_mem_subsetSums h4
      have := hM a (Multiset.mem_cons_self _ _)
      omega) (subsetSums_finite _)] at h3
    rw [Multiset.card_cons]; omega

/-- Distinct positive integers have quadratically many subset sums. -/
lemma sq_le_subsetSums (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) :
    #S * (#S + 1) < 2 * (subsetSums S.val).ncard := by
  induction S using Finset.induction_on_max with
  | empty => have := card_lt_subsetSums 0 (by simp); simp at this ⊢; omega
  | insert m S hm ih =>
    have hmS : m ∉ S := fun h => lt_irrefl _ (hm m h)
    have h1 := ih fun x hx => hS x (mem_insert_of_mem hx)
    have hm0 := hS m (mem_insert_self _ _)
    have h0S : 0 ∉ S := fun h => lt_irrefl _ (hS 0 (mem_insert_of_mem h))
    have hle : ∀ x ∈ insert 0 S, x ≤ S.val.sum := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact Nat.zero_le _
      · exact Multiset.single_le_sum (by simp) x hx
    set N : Finset ℕ := (insert 0 S).image fun x => m + S.val.sum - x with hN
    have hNc : #N = #S + 1 := by
      rw [hN, card_image_of_injOn, card_insert_of_notMem h0S]
      intro x hx y hy hxy
      have := hle x hx
      have := hle y hy
      simp only at hxy
      omega
    have hsub : (N : Set ℕ) ∪ subsetSums S.val ⊆ subsetSums (insert m S).val := by
      rw [insert_val_of_notMem hmS]
      refine Set.union_subset (fun y hy => ?_) (subsetSums_mono (Multiset.le_cons_self _ _))
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨_, le_rfl, by simp⟩
      · refine ⟨m ::ₘ S.val.erase x, Multiset.cons_le_cons _ (Multiset.erase_le _ _), ?_⟩
        have := Multiset.sum_erase hx
        rw [Multiset.sum_cons]; omega
    have h3 := Set.ncard_le_ncard hsub (subsetSums_finite _)
    rw [Set.ncard_union_eq ?_ (Set.toFinite _) (subsetSums_finite _), Set.ncard_coe_finset,
      hNc] at h3
    · rw [card_insert_of_notMem hmS]; nlinarith
    · rw [Set.disjoint_left]
      intro y hy hy'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      have h4 := le_sum_of_mem_subsetSums hy'
      have h5 := hle x hx
      have h6 : x < m := by
        rcases mem_insert.1 hx with rfl | hx
        · exact hm0
        · exact hm x hx
      omega

/-- Intervals in `[1, h]` which are pairwise disjoint have total size at most `h`. -/
lemma sum_disjoint_intervals {ι : Type*} (I : Finset ι) (lo hi : ι → ℕ)
    (h1 : ∀ i ∈ I, 1 ≤ lo i) (h2 : ∀ i ∈ I, hi i ≤ h)
    (hd : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → hi i < lo i' ∨ hi i' < lo i) :
    ∑ i ∈ I, (hi i + 1 - lo i) ≤ h := by
  classical
  have h3 : #(I.biUnion fun i => Icc (lo i) (hi i)) = ∑ i ∈ I, (hi i + 1 - lo i) := by
    rw [card_biUnion]
    · simp
    · intro i hi' j hj hij
      refine disjoint_left.2 fun x hx hy => ?_
      rw [mem_Icc] at hx hy
      have := hd i hi' j hj hij
      omega
  rw [← h3]
  have h4 : (I.biUnion fun i => Icc (lo i) (hi i)) ⊆ Icc 1 h := by
    intro x hx
    obtain ⟨i, hi', hx⟩ := mem_biUnion.1 hx
    rw [mem_Icc] at hx ⊢
    have := h1 i hi'
    have := h2 i hi'
    omega
  simpa using card_le_card h4

/-- Fewer than `q` links have pairwise disjoint intervals. -/
lemma NoCertificate.disjoint_links (hC : NoCertificate n q L (cycleLengths G)) (hq : 1 ≤ q)
    (hL : Links G c h s w F)
    (hd : ∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → p.2 < p'.1 ∨ p'.2 < p.1) : #F < q := by
  classical
  by_contra hcon
  push Not at hcon
  set σ : ℕ × ℕ → ℕ := fun p => p.2 - p.1 - s with hσ
  have hpos : ∀ p ∈ F, 0 < σ p := fun p hp => by
    have := hL.gap p hp; simp only [hσ]; omega
  have h3 := hL.rim.three_le
  -- the savings of a subfamily
  have hsum : ∀ E ⊆ F, E.Nonempty → ∑ p ∈ E, σ p + 3 ≤ h := by
    intro E hE hne
    have h1 := sum_disjoint_intervals (h := h) E Prod.fst Prod.snd (fun p hp => hL.left p (hE hp))
      (fun p hp => hL.right p (hE hp)) fun p hp p' hp' => hd p (hE hp) p' (hE hp')
    have h2 : ∑ p ∈ E, (p.2 + 1 - p.1) = ∑ p ∈ E, σ p + #E * (s + 1) := by
      rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      have := hL.gap p (hE hp); simp only [hσ]; omega
    have hs : 1 ≤ s := by rcases hL.kind with rfl | rfl <;> norm_num
    have hE1 := card_pos.2 hne
    rcases Nat.lt_or_ge 1 #E with h4 | h4
    · nlinarith
    · obtain ⟨p, rfl⟩ := card_eq_one.1 (show #E = 1 by omega)
      have := hL.long p (hE (by simp))
      have := hL.gap p (hE (by simp))
      simp only [sum_singleton, hσ]; omega
  have hreal : ∀ E ⊆ F, h - ∑ p ∈ E, σ p ∈ cycleLengths G := by
    intro E hE
    rcases E.eq_empty_or_nonempty with rfl | hne
    · have := (hL.rim.path le_rfl (by omega) le_rfl).close (by omega) hL.rim.wrap
      convert this using 1
      simp; omega
    have hone : ∀ p ∈ E, σ p + (p.1 + s) = p.2 := fun p hp => by
      have := hL.gap p (hE hp); simp only [hσ]; omega
    obtain ⟨m, hm, hmv⟩ := hL.combine E Prod.fst Prod.snd (fun p => {p}) (fun _ => s)
      (fun p hp => hL.left p (hE hp)) (fun p hp => by have := hL.gap p (hE hp); omega)
      (fun p hp => hL.right p (hE hp)) (fun p hp p' hp' => hd p (hE hp) p' (hE hp'))
      (fun p hp => by simpa using hE hp) (fun p _ x hx => by rw [mem_singleton.1 hx]; simp)
      (fun p hp => by
        obtain ⟨ℓ, h1, h2⟩ := hL.path_one (hL.left p (hE hp)) (hL.right p (hE hp)) (hE hp) le_rfl
          le_rfl
        have : ℓ = s := by omega
        exact this ▸ h1)
    have h4 : (m : ℤ) = h - 1 - ∑ p ∈ E, (σ p : ℤ) := by
      rw [hmv]
      congr 1
      exact sum_congr rfl fun p hp => by have := hone p hp; omega
    have h5 := hsum E hE hne
    have h6 : (m : ℤ) + 1 = h - (∑ p ∈ E, σ p : ℕ) := by push_cast; omega
    have h7 := (cycLens_mono (biUnion_subset.2 fun p hp => by simpa using hE hp)).trans
      hL.cycLens_subset (hL.close hm (by omega))
    convert h7 using 1
    omega
  -- a multiset with few distinct values and many sums
  suffices H : ∃ D ⊆ F, D.Nonempty ∧ #((D.val.map σ).toFinset) ≤ ⌈3 * √(q : ℝ)⌉₊ ∧
      q ≤ (subsetSums (D.val.map σ)).ncard by
    obtain ⟨D, hD, hDne, h1, h2⟩ := H
    have hS := hsum D hD hDne
    have hcert : IsCertificate n q L {k | ∃ x ∈ subsetSums (D.val.map σ), k + x = h} := by
      refine .inr ⟨h, D.val.map σ, hL.rim.le_card, fun x hx => ?_, h1, hS, rfl⟩
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
      exact hpos p (hD hp)
    have h4 := hC _ (fun k hk => ?_) hcert
    · have h5 : {k | ∃ x ∈ subsetSums (D.val.map σ), k + x = h} =
          (fun x => h - x) '' subsetSums (D.val.map σ) := by
        ext k
        constructor
        · rintro ⟨x, hx, h6⟩; exact ⟨x, hx, by simp only; omega⟩
        · rintro ⟨x, hx, rfl⟩
          have h7 := le_sum_of_mem_subsetSums hx
          have : (D.val.map σ).sum = ∑ p ∈ D, σ p := rfl
          exact ⟨x, hx, by simp only; omega⟩
      rw [h5, Set.InjOn.ncard_image] at h4
      · omega
      · intro x hx y hy hxy
        have h7 := le_sum_of_mem_subsetSums hx
        have h8 := le_sum_of_mem_subsetSums hy
        have : (D.val.map σ).sum = ∑ p ∈ D, σ p := rfl
        simp only at hxy
        omega
    · obtain ⟨x, ⟨I, hI, rfl⟩, h6⟩ := hk
      obtain ⟨E, hE, rfl⟩ := exists_submultiset D σ hI
      have h7 := hreal E (hE.trans hD)
      have : (E.val.map σ).sum = ∑ p ∈ E, σ p := rfl
      convert h7 using 1
      omega
  have hFne : F.Nonempty := card_pos.1 (by omega)
  by_cases hcase : #((F.val.map σ).toFinset) ≤ ⌈3 * √(q : ℝ)⌉₊
  · refine ⟨F, subset_rfl, hFne, hcase, ?_⟩
    have := card_lt_subsetSums (F.val.map σ) (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
      exact hpos p hp)
    rw [Multiset.card_map] at this
    exact hcon.trans this.le
  · push Not at hcase
    have himg : (F.val.map σ).toFinset = F.image σ := rfl
    rw [himg] at hcase
    obtain ⟨S, hS1, hS2⟩ := exists_subset_card_eq hcase.le
    obtain ⟨D, hD1, hD2⟩ := Set.SurjOn.exists_bijOn_subset (f := σ)
      (s := (F : Set (ℕ × ℕ))) (t := (S : Set ℕ)) (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 (hS1 hx)
        exact ⟨p, hp, rfl⟩)
    have hDf : D.Finite := F.finite_toSet.subset hD1
    lift D to Finset (ℕ × ℕ) using hDf
    have hmap : D.val.map σ = S.val := by
      have h1 : D.image σ = S := by
        rw [← coe_inj, coe_image]; exact hD2.image_eq
      rw [← h1, image_val_of_injOn hD2.injOn]
    have hr : (3 * √(q : ℝ)) ≤ #S := hS2 ▸ Nat.le_ceil _
    have hq1 : (q : ℝ) ≤ #S ^ 2 := by
      have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
      have h2 := Real.sqrt_nonneg (q : ℝ)
      nlinarith
    have hq2 : q ≤ #S ^ 2 := by exact_mod_cast hq1
    have hq9 : (9 * q : ℝ) ≤ #S ^ 2 := by
      have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
      have h2 := Real.sqrt_nonneg (q : ℝ)
      nlinarith
    have hq3 : 9 * q ≤ #S ^ 2 := by exact_mod_cast hq9
    refine ⟨D, by exact_mod_cast hD1, ?_, ?_, ?_⟩
    · rw [nonempty_iff_ne_empty]
      rintro rfl
      have : S.val = 0 := by rw [← hmap]; simp
      rw [val_eq_zero] at this
      subst this
      simp at hq3; omega
    · rw [hmap, val_toFinset, hS2]
    · rw [hmap]
      have h1 := sq_le_subsetSums S fun x hx => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 (hS1 hx)
        exact hpos p hp
      nlinarith

/-! ### Many intervals with several path lengths -/

open scoped Pointwise in
/-- A lower bound for an iterated sumset of integers. -/
lemma exists_sumset {ι : Type*} [DecidableEq ι] (I : Finset ι) (B : ι → Finset ℤ)
    (hB : ∀ i ∈ I, (B i).Nonempty) :
    ∃ S : Finset ℤ, (∀ b ∈ S, ∃ g : ι → ℤ, (∀ i ∈ I, g i ∈ B i) ∧ ∑ i ∈ I, g i = b) ∧
      ∑ i ∈ I, #(B i) + 1 ≤ #S + #I := by
  induction I using Finset.induction_on with
  | empty => exact ⟨{0}, by simp, by simp⟩
  | insert i I hi ih =>
    obtain ⟨S, h0, h1⟩ := ih fun j hj => hB j (mem_insert_of_mem hj)
    rw [sum_insert hi, card_insert_of_notMem hi]
    have hne : S.Nonempty := by
      rw [← card_pos]
      have h2 : #I ≤ ∑ j ∈ I, #(B j) := by
        rw [card_eq_sum_ones]
        exact sum_le_sum fun j hj => card_pos.2 (hB j (mem_insert_of_mem hj))
      omega
    refine ⟨B i + S, fun b hb => ?_, ?_⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hb
      obtain ⟨g, hg, rfl⟩ := h0 y hy
      refine ⟨Function.update g i x, fun j hj => ?_, ?_⟩
      · rcases eq_or_ne j i with rfl | hji
        · simpa using hx
        · rw [Function.update_of_ne hji]
          exact hg j ((mem_insert.1 hj).resolve_left hji)
      · rw [sum_insert hi, Function.update_self]
        congr 1
        exact sum_congr rfl fun j hj =>
          Function.update_of_ne (fun h => hi (by rw [← h]; exact hj)) _ _
    · have h2 := cauchy_davenport_add_of_linearOrder_isCancelAdd (hB i (mem_insert_self _ _)) hne
      have h3 := card_pos.2 (hB i (mem_insert_self _ _))
      have h4 := card_pos.2 hne
      omega

/-- There are fewer than `2 k` disjoint intervals that each have `t` path lengths, where
`k t ≥ 4 q`. Here any `B` links generate fewer than `q` cycle lengths. -/
lemma Links.intervals {B : ℕ} (hL : Links G c h s w F)
    (hfew : ∀ X ⊆ F, #X ≤ B → ∀ T : Finset ℕ, (T : Set ℕ) ⊆ cycLens c h s w X → #T < q)
    {t k r : ℕ} (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) (hk : 1 ≤ k)
    (hkt : 4 * q ≤ k * t) (hkr : k * (4 * (r + t / r + 1)) ≤ B)
    (N : Finset (ℕ × ℕ)) (hN1 : ∀ v ∈ N, 1 ≤ v.1 ∧ v.1 < v.2 ∧ v.2 ≤ h)
    (hN2 : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → v.2 < v'.1 ∨ v'.2 < v.1)
    (hN3 : ∀ v ∈ N, ∃ T : Finset ℕ, t ≤ #T ∧ ∀ ℓ ∈ T, ∃ X ⊆ F, #X ≤ 4 ∧
      (∀ p ∈ X, v.1 ≤ p.1 ∧ p.2 ≤ v.2) ∧ ℓ ∈ pathLens c h s w v.1 v.2 X) : #N < 2 * k := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨N', hN', hN'c⟩ := exists_subset_card_eq hcon
  have e : Fin k × Fin 2 ≃ N' := Fintype.equivOfCardEq (by simp [hN'c, mul_comm])
  have heN : ∀ i, (e i : ℕ × ℕ) ∈ N := fun i => hN' (e i).2
  have hex : ∀ i, ∃ T : Finset ℕ, #T = t ∧ ∀ ℓ ∈ T, ∃ X ⊆ F, #X ≤ 4 ∧
      (∀ p ∈ X, (e i).1.1 ≤ p.1 ∧ p.2 ≤ (e i).1.2) ∧
      ℓ ∈ pathLens c h s w (e i).1.1 (e i).1.2 X := fun i => by
    obtain ⟨T, h1, h2⟩ := hN3 _ (heN i)
    obtain ⟨T', h3, h4⟩ := exists_subset_card_eq h1
    exact ⟨T', h4, fun ℓ hℓ => h2 ℓ (h3 hℓ)⟩
  choose T hTc hT using hex
  choose! Y hY1 hY2 hY3 hY4 using hT
  -- a small subarray for each pair of intervals
  have harr : ∀ i : Fin k, ∃ U ⊆ T (i, 0), ∃ V ⊆ T (i, 1), #U = r ∧ #V ≤ t / r + 1 ∧
      t ≤ 2 * #((U ×ˢ V).image fun p => (p.1 : ℤ) + p.2) := by
    intro i
    obtain ⟨U, h1, h2, V, h3, h4, h5⟩ := exists_small_subarray (T (i, 0)) (T (i, 1))
      (fun _ _ => True) (fun a b => (a : ℤ) + b) (D := 1) (k := 1) (r := r)
      (by simp) (fun a _ l => by
        refine card_le_one.2 fun x hx y hy => ?_
        have := (mem_filter.1 hx).2.2
        have := (mem_filter.1 hy).2.2
        omega) (fun a _ l => by
        refine card_le_one.2 fun x hx y hy => ?_
        have := (mem_filter.1 hx).2.2
        have := (mem_filter.1 hy).2.2
        omega) hr (by rw [hTc]; exact hrt)
    rw [hTc] at h4 h5
    refine ⟨U, h1, V, h3, h2, h4, h5.trans (le_of_eq ?_)⟩
    simp [labels]
  choose U hU V hV hUc hVc hUV using harr
  set X : Finset (ℕ × ℕ) := univ.biUnion fun i : Fin k =>
    (U i).biUnion (Y (i, 0)) ∪ (V i).biUnion (Y (i, 1)) with hX
  have hXF : X ⊆ F := by
    refine biUnion_subset.2 fun i _ => union_subset ?_ ?_
    · exact biUnion_subset.2 fun a ha => hY1 _ _ (hU i ha)
    · exact biUnion_subset.2 fun a ha => hY1 _ _ (hV i ha)
  have hXc : #X ≤ k * (4 * (r + t / r + 1)) := by
    refine (card_biUnion_le_card_mul _ _ (4 * (r + t / r + 1)) fun i _ => ?_).trans (by simp)
    have h1 := card_biUnion_le_card_mul (U i) (Y (i, 0)) 4 fun a ha => hY2 _ _ (hU i ha)
    have h2 := card_biUnion_le_card_mul (V i) (Y (i, 1)) 4 fun a ha => hY2 _ _ (hV i ha)
    have h3 := card_union_le ((U i).biUnion (Y (i, 0))) ((V i).biUnion (Y (i, 1)))
    have h4 := hUc i
    have h5 := hVc i
    omega
  set B : Fin k → Finset ℤ := fun i => (U i ×ˢ V i).image fun p => (p.1 : ℤ) + p.2 with hB
  have hBne : ∀ i ∈ (univ : Finset (Fin k)), (B i).Nonempty := fun i _ =>
    card_pos.1 (by have := hUV i; simp only [hB]; omega)
  obtain ⟨Z, hZ, hsum⟩ := exists_sumset univ B hBne
  have hsum2 : k * t ≤ 2 * ∑ i, #(B i) := by
    rw [mul_sum]
    calc k * t = ∑ _i : Fin k, t := by simp
      _ ≤ _ := sum_le_sum fun i _ => hUV i
  set κ : ℤ := h - ∑ i : Fin k × Fin 2, (((e i).1.2 : ℤ) - (e i).1.1) with hκ
  have hlen : ∀ b ∈ Z, 0 ≤ κ + b ∧ (κ + b).toNat ∈ cycLens c h s w X := by
    intro b hb
    obtain ⟨g, hg, rfl⟩ := hZ b hb
    have h1 : ∀ i, ∃ u ∈ U i, ∃ v ∈ V i, (u : ℤ) + v = g i := fun i => by
      obtain ⟨p, hp, h2⟩ := mem_image.1 (hg i (mem_univ i))
      obtain ⟨h3, h4⟩ := mem_product.1 hp
      exact ⟨_, h3, _, h4, h2⟩
    choose u hu v hv huv using h1
    let ℓ : Fin k × Fin 2 → ℕ := fun i => if i.2 = 0 then u i.1 else v i.1
    have hℓ : ∀ i, ℓ i ∈ T i := by
      rintro ⟨i, j⟩
      fin_cases j
      · exact hU i (hu i)
      · exact hV i (hv i)
    obtain ⟨m, hm, hmv⟩ := hL.combine univ (fun i => (e i).1.1) (fun i => (e i).1.2)
      (fun i => Y i (ℓ i)) ℓ (fun i _ => (hN1 _ (heN i)).1) (fun i _ => (hN1 _ (heN i)).2.1.le)
      (fun i _ => (hN1 _ (heN i)).2.2)
      (fun i _ i' _ hne => hN2 _ (heN i) _ (heN i') fun h1 => hne (e.injective (Subtype.ext h1)))
      (fun i _ => hY1 _ _ (hℓ i)) (fun i _ => hY3 _ _ (hℓ i)) (fun i _ => hY4 _ _ (hℓ i))
    have hℓsum : ∑ i, (ℓ i : ℤ) = ∑ i, g i := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two, ← huv i]
      simp [ℓ]
    have hmv' : (m : ℤ) + 1 = κ + ∑ i, g i := by
      rw [hmv, hκ, ← hℓsum, sum_sub_distrib]; ring
    have hℓ1 : ∀ i, 1 ≤ ℓ i := by
      intro i
      have h1 := hY4 _ _ (hℓ i)
      have h2 := hN1 _ (heN i)
      obtain ⟨p, -, hp, -⟩ := h1
      refine Nat.pos_of_ne_zero fun h3 => ?_
      have h4 := hL.rim.inj (show (e i).1.1 ∈ Set.Icc 1 h from ⟨h2.1, by omega⟩)
        (show (e i).1.2 ∈ Set.Icc 1 h from ⟨by omega, h2.2.2⟩)
        (SimpleGraph.Walk.eq_of_length_eq_zero (hp.trans h3))
      omega
    have hm2 : 2 ≤ m := by
      have h1 := sum_disjoint_intervals (h := h) univ (fun i => (e i).1.1) (fun i => (e i).1.2)
        (fun i _ => (hN1 _ (heN i)).1) (fun i _ => (hN1 _ (heN i)).2.2)
        (fun i _ i' _ hne => hN2 _ (heN i) _ (heN i') fun h1 => hne (e.injective (Subtype.ext h1)))
      have h2 : ∑ i : Fin k × Fin 2, (((e i).1.2 : ℤ) - (e i).1.1 - ℓ i) ≤
          ∑ i : Fin k × Fin 2, ((((e i).1.2 + 1 - (e i).1.1 : ℕ) : ℤ) - 2) :=
        sum_le_sum fun i _ => by
          have := hℓ1 i
          have := (hN1 _ (heN i)).2.1
          omega
      have h3 : ∑ i : Fin k × Fin 2, ((((e i).1.2 + 1 - (e i).1.1 : ℕ) : ℤ) - 2) =
          ((∑ i : Fin k × Fin 2, ((e i).1.2 + 1 - (e i).1.1) : ℕ) : ℤ) - 4 * k := by
        rw [sum_sub_distrib, ← Nat.cast_sum]
        simp; ring
      rw [h3] at h2
      omega
    have h5 := hL.close hm hm2
    rw [← hmv']
    refine ⟨by omega, cycLens_mono (biUnion_subset.2 ?_) (by convert h5 using 1; omega)⟩
    rintro ⟨i, j⟩ -
    refine Subset.trans ?_ (subset_biUnion_of_mem _ (mem_univ i))
    fin_cases j
    · exact subset_union_left.trans' (subset_biUnion_of_mem (Y (i, 0)) (hu i))
    · exact subset_union_right.trans' (subset_biUnion_of_mem (Y (i, 1)) (hv i))
  have hfin := hfew X hXF (hXc.trans hkr) (Z.image fun b => (κ + b).toNat) (by
      intro l hl
      obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hl)
      exact (hlen b hb).2)
  rw [card_image_of_injOn fun b hb b' hb' h1 => by
    have h2 := (hlen b hb).1
    have h3 := (hlen b' hb').1
    omega] at hfin
  rw [card_univ, Fintype.card_fin] at hsum
  have : 4 * k ≤ k * t := by nlinarith
  omega

end

end Erdos84CycleSets
