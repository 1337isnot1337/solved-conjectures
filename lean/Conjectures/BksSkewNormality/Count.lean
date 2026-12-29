import Conjectures.BksSkewNormality.Transpose
import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting tableaux of unions of diagrams

The number `nx s` of linear extensions of a finite set of cells satisfies the usual recursion by
the first cell.  It gives inequalities for the removal of an initial and a final part, for unions
without comparisons, and for the restriction to a subset.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

/-- The number of standard tableaux of `s`. -/
noncomputable def nx (s : Diagram) : ℕ := (tabs s).card

theorem nx_pos (s : Diagram) : 0 < nx s := card_tabs_pos s

theorem nx_eq (s : Diagram) : nx s = (LX s).card := (card_LX s).symm

/-- The minimal cells. -/
noncomputable def mins (s : Diagram) : Finset (ℕ × ℕ) := s.filter fun c => ∀ d ∈ s, d ≤ c → d = c

theorem mem_mins {s : Diagram} {c : ℕ × ℕ} : c ∈ mins s ↔ c ∈ s ∧ ∀ d ∈ s, d ≤ c → d = c := by
  rw [mins, mem_filter]

theorem sum_LX_first {s : Diagram} (hs : s.Nonempty) {M : Type*} [AddCommMonoid M]
    (g : List (ℕ × ℕ) → M) :
    ∑ L ∈ LX s, g L = ∑ c ∈ mins s, ∑ L ∈ LX (s.erase c), g (c :: L) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun x _ => x.1 :: x.2) ?_ ?_ ?_ ?_
  · rintro ⟨c, L⟩ hx
    simp only [mem_sigma, mem_mins, mem_LX] at hx ⊢
    exact isExt_cons.2 ⟨hx.1.1, hx.1.2, hx.2⟩
  · rintro ⟨a, w⟩ _ ⟨b, w'⟩ _ e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    rfl
  · intro L hL
    rw [mem_LX] at hL
    cases L with
    | nil =>
      have := hL.length
      exact absurd (card_pos.2 hs) (by simp at this; simp [this])
    | cons c L =>
      obtain ⟨h1, h2, h3⟩ := isExt_cons.1 hL
      exact ⟨⟨c, L⟩, mem_sigma.2 ⟨mem_mins.2 ⟨h1, h2⟩, mem_LX.2 h3⟩, rfl⟩
  · intros; rfl

theorem nx_rec {s : Diagram} (hs : s.Nonempty) : nx s = ∑ c ∈ mins s, nx (s.erase c) := by
  simp only [nx_eq, card_eq_sum_ones]
  exact sum_LX_first hs fun _ => 1

theorem nx_empty : nx ∅ = 1 := by
  rw [nx_eq]
  have : LX ∅ = {[]} := by
    ext L
    rw [mem_LX, mem_singleton]
    exact ⟨fun h => List.eq_nil_of_length_eq_zero h.length, by
      rintro rfl; exact ⟨rfl, List.Pairwise.nil⟩⟩
  rw [this, card_singleton]

/-- Removing an initial part. -/
theorem nx_lower {s I : Diagram} (hI : I ⊆ s) (h : ∀ p ∈ s, ∀ q ∈ I, p ≤ q → p ∈ I) :
    nx (s \ I) ≤ nx s := by
  induction hn : I.card generalizing s I with
  | zero => rw [card_eq_zero.1 hn, sdiff_empty]
  | succ n ih =>
    obtain ⟨c, hc⟩ := I.exists_minimal (card_pos.1 (by omega))
    have hc' : c ∈ mins s := mem_mins.2 ⟨hI hc.1, fun d hd hdc =>
      le_antisymm hdc (hc.2 (h d hd c hc.1 hdc) hdc)⟩
    have h1 := ih (s := s.erase c) (I := I.erase c) (erase_subset_erase c hI)
      (fun p hp q hq hpq => mem_erase.2 ⟨(mem_erase.1 hp).1,
        h p (mem_erase.1 hp).2 q (mem_erase.1 hq).2 hpq⟩) (by rw [card_erase_of_mem hc.1]; omega)
    have h2 : s.erase c \ I.erase c = s \ I := by
      ext x; simp only [mem_sdiff, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, fun h => h3 ⟨h1, h⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by rintro rfl; exact h2 hc.1, h1⟩, fun h => h2 h.2⟩
    rw [h2] at h1
    rw [nx_rec ⟨c, hI hc.1⟩]
    exact h1.trans (single_le_sum (f := fun c => nx (s.erase c)) (fun _ _ => Nat.zero_le _) hc')

/-- Removing a final part. -/
theorem nx_upper {s F : Diagram} (h : ∀ p ∈ F, ∀ q ∈ s, p ≤ q → q ∈ F) :
    nx (s \ F) ≤ nx s := by
  induction hn : (s \ F).card generalizing s with
  | zero => rw [card_eq_zero.1 hn, nx_empty]; exact nx_pos s
  | succ n ih =>
    have hne : (s \ F).Nonempty := card_pos.1 (by omega)
    rw [nx_rec hne, nx_rec (hne.mono sdiff_subset)]
    have h1 : mins (s \ F) ⊆ mins s := fun c hc => by
      obtain ⟨h1, h2⟩ := mem_mins.1 hc
      obtain ⟨h1, h3⟩ := mem_sdiff.1 h1
      exact mem_mins.2 ⟨h1, fun d hd hdc => h2 d (mem_sdiff.2 ⟨hd, fun hF => h3 (h d hF c h1 hdc)⟩)
        hdc⟩
    refine le_trans (sum_le_sum fun c hc => ?_) (sum_le_sum_of_subset h1)
    have h2 : (s \ F).erase c = s.erase c \ F := by
      ext x; simp only [mem_sdiff, mem_erase]; tauto
    rw [h2]
    refine ih (fun p hp q hq hpq => h p hp q (mem_erase.1 hq).2 hpq) ?_
    rw [← h2, card_erase_of_mem (mem_mins.1 hc).1]; omega

/-- A union without comparisons between the two parts. -/
theorem nx_union {A B : Diagram} (hAB : Disjoint A B)
    (h : ∀ p ∈ A, ∀ q ∈ B, ¬ p ≤ q ∧ ¬ q ≤ p) :
    (A.card + B.card).choose A.card * (nx A * nx B) ≤ nx (A ∪ B) := by
  induction hn : (A ∪ B).card generalizing A B with
  | zero =>
    obtain ⟨rfl, rfl⟩ := union_eq_empty.1 (card_eq_zero.1 hn)
    simp [nx_empty]
  | succ n ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp [nx_empty]
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp [nx_empty]
    have hmA : ∀ c ∈ mins A, c ∈ mins (A ∪ B) := fun c hc => by
      obtain ⟨h1, h2⟩ := mem_mins.1 hc
      refine mem_mins.2 ⟨mem_union_left _ h1, fun d hd hdc => ?_⟩
      rcases mem_union.1 hd with hd | hd
      · exact h2 d hd hdc
      · exact absurd hdc (h c h1 d hd).2
    have hmB : ∀ c ∈ mins B, c ∈ mins (A ∪ B) := fun c hc => by
      obtain ⟨h1, h2⟩ := mem_mins.1 hc
      refine mem_mins.2 ⟨mem_union_right _ h1, fun d hd hdc => ?_⟩
      rcases mem_union.1 hd with hd | hd
      · exact absurd hdc (h d hd c h1).1
      · exact h2 d hd hdc
    have hd : Disjoint (mins A) (mins B) := disjoint_of_subset_left (filter_subset _ _)
      (disjoint_of_subset_right (filter_subset _ _) hAB)
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.2 hA).ne'
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.2 hB).ne'
    have hc := card_union_of_disjoint hAB
    calc _ = ∑ c ∈ mins A, (a + B.card).choose a * (nx (A.erase c) * nx B) +
          ∑ c ∈ mins B, (A.card + b).choose A.card * (nx A * nx (B.erase c)) := by
          simp only [← mul_sum, ← sum_mul]
          rw [← nx_rec hA, ← nx_rec hB, ← add_mul, ha, hb]
          congr 1
          rw [show a.succ + b.succ = (a + b.succ) + 1 by omega, Nat.choose_succ_succ]
          congr 2; omega
      _ ≤ ∑ c ∈ mins A, nx ((A ∪ B).erase c) + ∑ c ∈ mins B, nx ((A ∪ B).erase c) := by
          refine add_le_add (sum_le_sum fun c hc => ?_) (sum_le_sum fun c hc => ?_)
          · have h1 := (mem_mins.1 hc).1
            have h2 : c ∉ B := fun h => disjoint_left.1 hAB h1 h
            have e : (A ∪ B).erase c = A.erase c ∪ B := by
              rw [erase_union_distrib, erase_eq_of_notMem h2]
            have := ih (A := A.erase c) (B := B) (disjoint_of_subset_left (erase_subset _ _) hAB)
              (fun p hp => h p (mem_erase.1 hp).2)
              (by rw [← e, card_erase_of_mem (mem_union_left _ h1)]; omega)
            rw [card_erase_of_mem h1, ha, Nat.succ_sub_one] at this
            rw [e]; exact this
          · have h1 := (mem_mins.1 hc).1
            have h2 : c ∉ A := fun h => disjoint_left.1 hAB h h1
            have e : (A ∪ B).erase c = A ∪ B.erase c := by
              rw [erase_union_distrib, erase_eq_of_notMem h2]
            have := ih (A := A) (B := B.erase c) (disjoint_of_subset_right (erase_subset _ _) hAB)
              (fun p hp q hq => h p hp q (mem_erase.1 hq).2)
              (by rw [← e, card_erase_of_mem (mem_union_right _ h1)]; omega)
            rw [card_erase_of_mem h1, hb, Nat.succ_sub_one] at this
            rw [e]; exact this
      _ = ∑ c ∈ mins A ∪ mins B, nx ((A ∪ B).erase c) := (sum_union hd).symm
      _ ≤ ∑ c ∈ mins (A ∪ B), nx ((A ∪ B).erase c) := sum_le_sum_of_subset fun c hc => by
          rcases mem_union.1 hc with hc | hc
          · exact hmA c hc
          · exact hmB c hc
      _ = _ := (nx_rec (hA.mono subset_union_left)).symm

/-- The restriction bound. -/
theorem nx_le {A B : Diagram} (hAB : Disjoint A B) :
    nx (A ∪ B) ≤ (A.card + B.card).choose A.card * (nx A * nx B) := by
  induction hn : (A ∪ B).card generalizing A B with
  | zero =>
    obtain ⟨rfl, rfl⟩ := union_eq_empty.1 (card_eq_zero.1 hn)
    simp [nx_empty]
  | succ n ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp [nx_empty]
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp [nx_empty]
    have hsub : mins (A ∪ B) ⊆ mins A ∪ mins B := fun c hc => by
      obtain ⟨h1, h2⟩ := mem_mins.1 hc
      rcases mem_union.1 h1 with h1 | h1
      · exact mem_union_left _ (mem_mins.2 ⟨h1, fun d hd => h2 d (mem_union_left _ hd)⟩)
      · exact mem_union_right _ (mem_mins.2 ⟨h1, fun d hd => h2 d (mem_union_right _ hd)⟩)
    have hd : Disjoint (mins A) (mins B) := disjoint_of_subset_left (filter_subset _ _)
      (disjoint_of_subset_right (filter_subset _ _) hAB)
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.2 hA).ne'
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.2 hB).ne'
    calc nx (A ∪ B) = ∑ c ∈ mins (A ∪ B), nx ((A ∪ B).erase c) := nx_rec (hA.mono subset_union_left)
      _ ≤ ∑ c ∈ mins A ∪ mins B, nx ((A ∪ B).erase c) := sum_le_sum_of_subset hsub
      _ = ∑ c ∈ mins A, nx ((A ∪ B).erase c) + ∑ c ∈ mins B, nx ((A ∪ B).erase c) := sum_union hd
      _ ≤ ∑ c ∈ mins A, (a + B.card).choose a * (nx (A.erase c) * nx B) +
          ∑ c ∈ mins B, (A.card + b).choose A.card * (nx A * nx (B.erase c)) := by
          refine add_le_add (sum_le_sum fun c hc => ?_) (sum_le_sum fun c hc => ?_)
          · have h1 := (mem_mins.1 hc).1
            have h2 : c ∉ B := fun h => disjoint_left.1 hAB h1 h
            have e : (A ∪ B).erase c = A.erase c ∪ B := by
              rw [erase_union_distrib, erase_eq_of_notMem h2]
            have := ih (A := A.erase c) (B := B) (disjoint_of_subset_left (erase_subset _ _) hAB)
              (by rw [← e, card_erase_of_mem (mem_union_left _ h1)]; omega)
            rw [card_erase_of_mem h1, ha, Nat.succ_sub_one] at this
            rw [e]; exact this
          · have h1 := (mem_mins.1 hc).1
            have h2 : c ∉ A := fun h => disjoint_left.1 hAB h h1
            have e : (A ∪ B).erase c = A ∪ B.erase c := by
              rw [erase_union_distrib, erase_eq_of_notMem h2]
            have := ih (A := A) (B := B.erase c) (disjoint_of_subset_right (erase_subset _ _) hAB)
              (by rw [← e, card_erase_of_mem (mem_union_right _ h1)]; omega)
            rw [card_erase_of_mem h1, hb, Nat.succ_sub_one] at this
            rw [e]; exact this
      _ = _ := by
          simp only [← mul_sum, ← sum_mul]
          rw [← nx_rec hA, ← nx_rec hB, ← add_mul, ha, hb]
          congr 1
          rw [show a.succ + b.succ = (a + b.succ) + 1 by omega, Nat.choose_succ_succ]
          congr 2; omega

end BksSkewNormality
