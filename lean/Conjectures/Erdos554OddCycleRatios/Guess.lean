import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Adaptive guesses, short summaries and the colouring between two blocks

This file contains the finite combinatorics of Sections 2 and 3 of the triangle lower bound, and
the count of close or poorly separated blocks from Section 4.
-/

namespace Erdos554OddCycleRatios

open Finset

set_option linter.unusedSectionVars false

section Strategy

variable {C : Type} [DecidableEq C]

/-- The adaptive covering lemma. A strategy sees the list of sets revealed so far and names a
symbol or passes. No symbol is named twice along a path, and every listed summary is hit. -/
lemma exists_strategy (B : ℕ) (n : ℕ) : ∀ (b : ℕ) (P : Finset C) (L : Finset (List (Finset C))),
    #L < 2 ^ b →
    (∀ H ∈ L, H.length = n ∧ (∀ h ∈ H, h = ∅ ∨ #h = B) ∧ b ≤ H.countP (fun h => h ≠ ∅)) →
    #P + b ≤ B →
    ∃ g : List (Finset C) → Option C, (∀ p i, g p = some i → i ∉ P) ∧
      (∀ p h q i, g p = some i → g (p ++ h :: q) ≠ some i) ∧
      (∀ H ∈ L, ∃ p h q i, H = p ++ h :: q ∧ g p = some i ∧ i ∈ h) := by
  induction n with
  | zero =>
    intro b P L hL hH _
    refine ⟨fun _ => none, by simp, by simp, ?_⟩
    intro H hHL
    exfalso
    obtain ⟨h1, -, h2⟩ := hH H hHL
    rw [List.length_eq_zero_iff] at h1
    subst h1
    simp only [List.countP_nil, Nat.le_zero] at h2
    subst h2
    have : 0 < #L := card_pos.mpr ⟨_, hHL⟩
    simp at hL
    simp [hL] at this
  | succ n ih =>
    intro b P L hL hH hP
    rcases b with _ | b
    · refine ⟨fun _ => none, by simp, by simp, ?_⟩
      intro H hHL
      have : 0 < #L := card_pos.mpr ⟨_, hHL⟩
      simp at hL
      simp [hL] at this
    -- the continuations after a first set `h`
    let tl : Finset C → Finset (List (Finset C)) := fun h => ({H ∈ L | H.head? = some h}).image List.tail
    have memtl : ∀ h H, H ∈ tl h → h :: H ∈ L := by
      intro h H hH'
      simp only [tl, mem_image, mem_filter] at hH'
      obtain ⟨H', ⟨h1, h2⟩, rfl⟩ := hH'
      cases H' with
      | nil => simp at h2
      | cons a l => simp at h2; subst h2; exact h1
    have cardtl : ∀ h, #(tl h) ≤ #{H ∈ L | H.head? = some h} := fun h => card_image_le
    by_cases hc : ∃ h0 : Finset C, h0 ≠ ∅ ∧ 2 ^ b ≤ #{H ∈ L | H.head? = some h0}
    · obtain ⟨h0, h0ne, h0c⟩ := hc
      obtain ⟨H0, hH0⟩ : ({H ∈ L | H.head? = some h0}).Nonempty :=
        card_pos.mp (lt_of_lt_of_le (by positivity) h0c)
      have hB : #h0 = B := by
        rw [mem_filter] at hH0
        obtain ⟨-, h2, -⟩ := hH H0 hH0.1
        have : h0 ∈ H0 := List.mem_of_mem_head? hH0.2
        exact (h2 h0 this).resolve_left h0ne
      obtain ⟨i, hi, hiP⟩ := exists_mem_notMem_of_card_lt_card (show #P < #h0 by omega)
      have hother : ∀ h, h ≠ h0 → #{H ∈ L | H.head? = some h} < 2 ^ b := by
        intro h hh
        have hd : Disjoint {H ∈ L | H.head? = some h} {H ∈ L | H.head? = some h0} := by
          rw [Finset.disjoint_left]
          intro H h1 h2
          rw [mem_filter] at h1 h2
          exact hh (Option.some.inj (h1.2.symm.trans h2.2))
        have h1 := card_le_card (union_subset (filter_subset (fun H => H.head? = some h) L)
          (filter_subset (fun H => H.head? = some h0) L))
        rw [card_union_of_disjoint hd] at h1
        rw [pow_succ] at hL
        omega
      have hrec : ∀ h, ∃ g : List (Finset C) → Option C, (∀ p j, g p = some j → j ∉ insert i P) ∧
          (∀ p h q j, g p = some j → g (p ++ h :: q) ≠ some j) ∧
          (∀ H ∈ (if h = h0 then ∅ else tl h), ∃ p h q j, H = p ++ h :: q ∧ g p = some j ∧ j ∈ h) := by
        intro h
        apply ih b
        · split_ifs with hh
          · simp
          · exact (cardtl h).trans_lt (hother h hh)
        · intro H hH'
          split_ifs at hH' with hh
          · simp at hH'
          · obtain ⟨h1, h2, h3⟩ := hH _ (memtl h H hH')
            refine ⟨by simpa using h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx), ?_⟩
            rw [List.countP_cons] at h3
            split_ifs at h3 <;> omega
        · rw [card_insert_of_notMem hiP]; omega
      choose G hG1 hG2 hG3 using hrec
      refine ⟨fun p => match p with | [] => some i | h :: p => G h p, ?_, ?_, ?_⟩
      · intro p j hj
        cases p with
        | nil => simp at hj; subst hj; exact hiP
        | cons h p => exact fun hjP => hG1 h p j hj (mem_insert_of_mem hjP)
      · intro p h q j hj hj'
        cases p with
        | nil =>
          simp at hj; subst hj
          exact hG1 h q i hj' (mem_insert_self _ _)
        | cons h' p => exact hG2 h' p h q j hj hj'
      · intro H hHL
        obtain ⟨h1, -, -⟩ := hH H hHL
        cases H with
        | nil => simp at h1
        | cons h H =>
          by_cases hh : h = h0
          · subst hh
            exact ⟨[], h, H, i, rfl, rfl, hi⟩
          · have h4 := hG3 h H
            rw [ite_eq_right hh] at h4
            obtain ⟨p, h', q, j, h5, h6, h7⟩ := h4 (mem_image.mpr ⟨h :: H, by simp [hHL], rfl⟩)
            exact ⟨h :: p, h', q, j, by rw [h5]; rfl, h6, h7⟩
    · push Not at hc
      have hrec : ∀ h, ∃ g : List (Finset C) → Option C, (∀ p j, g p = some j → j ∉ P) ∧
          (∀ p h q j, g p = some j → g (p ++ h :: q) ≠ some j) ∧
          (∀ H ∈ tl h, ∃ p h q j, H = p ++ h :: q ∧ g p = some j ∧ j ∈ h) := by
        intro h
        by_cases hh : h = ∅
        · apply ih (b + 1) P _ ((cardtl h).trans_lt ((card_filter_le _ _).trans_lt hL)) _ hP
          intro H hH'
          obtain ⟨h1, h2, h3⟩ := hH _ (memtl h H hH')
          refine ⟨by simpa using h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx), ?_⟩
          rw [List.countP_cons] at h3
          simpa [hh] using h3
        · apply ih b P _ ((cardtl h).trans_lt (hc h (nonempty_iff_ne_empty.mpr hh))) _ (by omega)
          intro H hH'
          obtain ⟨h1, h2, h3⟩ := hH _ (memtl h H hH')
          refine ⟨by simpa using h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx), ?_⟩
          rw [List.countP_cons] at h3
          split_ifs at h3 <;> omega
      choose G hG1 hG2 hG3 using hrec
      refine ⟨fun p => match p with | [] => none | h :: p => G h p, ?_, ?_, ?_⟩
      · intro p j hj
        cases p with
        | nil => simp at hj
        | cons h p => exact hG1 h p j hj
      · intro p h q j hj hj'
        cases p with
        | nil => simp at hj
        | cons h' p => exact hG2 h' p h q j hj hj'
      · intro H hHL
        obtain ⟨h1, -, -⟩ := hH H hHL
        cases H with
        | nil => simp at h1
        | cons h H =>
          obtain ⟨p, h', q, j, h5, h6, h7⟩ := hG3 h H (mem_image.mpr ⟨h :: H, by simp [hHL], rfl⟩)
          exact ⟨h :: p, h', q, j, by rw [h5]; rfl, h6, h7⟩

/-- Words assigned to summaries, by counting all assignments. -/
lemma exists_words {S D : Type} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D] (j L : ℕ)
    (hj : 1 ≤ j)
    (hlt : (j : ℝ) ^ Fintype.card D * (Fintype.card S : ℝ) ^ L *
      Real.exp (-(Fintype.card D * L / j)) < 1) :
    ∃ F : S → D → Fin j, ∀ z : D → Fin j, #{h | ∀ i, F h i ≠ z i} < L := by
  by_contra hno
  push Not at hno
  set d := Fintype.card D
  set N := Fintype.card S
  let M : (D → Fin j) → Finset (D → Fin j) := fun z => Fintype.piFinset fun i => univ.erase (z i)
  have hM : ∀ z, #(M z) = (j - 1) ^ d := by
    intro z
    simp [M, d]
  let X : (D → Fin j) → Finset S → Finset (S → D → Fin j) := fun z s =>
    Fintype.piFinset fun h => if h ∈ s then M z else univ
  have hX : ∀ z, ∀ s ∈ powersetCard L (univ : Finset S),
      (#(X z s) : ℝ) ≤ ((j : ℝ) ^ d) ^ N * Real.exp (-(d * L / j)) := by
    intro z s hs
    rw [mem_powersetCard] at hs
    have h1 : #(X z s) = ((j - 1) ^ d) ^ L * (j ^ d) ^ (N - L) := by
      simp only [X, Fintype.card_piFinset]
      have : ∀ h, #(if h ∈ s then M z else univ) = if h ∈ s then (j - 1) ^ d else j ^ d := by
        intro h; split_ifs
        · exact hM z
        · simp [d]
      simp_rw [this]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have e1 : ({x | x ∈ s} : Finset S) = s := by ext; simp
      have e2 : ({x | x ∉ s} : Finset S) = sᶜ := by ext; simp
      rw [e1, e2, card_compl, hs.2]
    have hLN : L ≤ N := by rw [← hs.2]; exact card_le_univ s
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have h2 : ((j - 1 : ℕ) : ℝ) ≤ j * Real.exp (-(1 / j)) := by
      have h3 := Real.add_one_le_exp (-(1 / (j : ℝ)))
      have h4 : (j : ℝ) * (-(1 / j) + 1) = ((j - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hj]; field_simp; push_cast; ring
      rw [← h4]
      exact mul_le_mul_of_nonneg_left h3 hj0.le
    rw [h1]
    push_cast [Nat.cast_pow]
    calc ((((j - 1 : ℕ) : ℝ)) ^ d) ^ L * ((j : ℝ) ^ d) ^ (N - L)
        ≤ ((j * Real.exp (-(1 / j))) ^ d) ^ L * ((j : ℝ) ^ d) ^ (N - L) := by gcongr
      _ = (((j : ℝ) ^ d) ^ L * ((j : ℝ) ^ d) ^ (N - L)) * (Real.exp (-(1 / j)) ^ d) ^ L := by
          rw [mul_pow, mul_pow]; ring
      _ = _ := by
          rw [← pow_add, Nat.add_sub_cancel' hLN, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 2
          ring
  have hcov : (univ : Finset (S → D → Fin j)) ⊆
      (univ : Finset (D → Fin j)).biUnion fun z => (powersetCard L univ).biUnion fun s => X z s := by
    intro F _
    obtain ⟨z, hz⟩ := hno F
    obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq hz
    simp only [mem_biUnion, mem_univ, true_and, mem_powersetCard]
    refine ⟨z, s, ⟨subset_univ _, hsc⟩, ?_⟩
    simp only [X, Fintype.mem_piFinset]
    intro h
    split_ifs with hh
    · simp only [M, Fintype.mem_piFinset]
      intro i
      have := (mem_filter.mp (hs hh)).2 i
      simp [this]
    · simp
  have h1 : (#(univ : Finset (S → D → Fin j)) : ℝ) ≤
      ∑ z : D → Fin j, ∑ s ∈ powersetCard L (univ : Finset S), (#(X z s) : ℝ) := by
    have := (card_le_card hcov).trans (card_biUnion_le.trans
      (Finset.sum_le_sum fun z _ => card_biUnion_le))
    exact_mod_cast this
  have h2 : (#(univ : Finset (S → D → Fin j)) : ℝ) = ((j : ℝ) ^ d) ^ N := by
    simp [d, N]
  have h3 := h1.trans (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun s hs => hX z s hs)
  rw [h2, Finset.sum_const, Finset.sum_const, card_powersetCard, card_univ, nsmul_eq_mul,
    nsmul_eq_mul] at h3
  have h4 : ((N.choose L : ℕ) : ℝ) ≤ (N : ℝ) ^ L := by exact_mod_cast Nat.choose_le_pow N L
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hpos : (0 : ℝ) < ((j : ℝ) ^ d) ^ N := by positivity
  have h5 : (Fintype.card (D → Fin j) : ℝ) = (j : ℝ) ^ d := by simp [d]
  rw [h5, card_univ] at h3
  have h6 : (j : ℝ) ^ d * (((N.choose L : ℕ) : ℝ) * (((j : ℝ) ^ d) ^ N * Real.exp (-(d * L / j))))
      ≤ (j : ℝ) ^ d * ((N : ℝ) ^ L * (((j : ℝ) ^ d) ^ N * Real.exp (-(d * L / j)))) := by
    gcongr
  have h7 : (j : ℝ) ^ d * ((N : ℝ) ^ L * (((j : ℝ) ^ d) ^ N * Real.exp (-(d * L / j)))) =
      ((j : ℝ) ^ d) ^ N * ((j : ℝ) ^ d * (N : ℝ) ^ L * Real.exp (-(d * L / j))) := by ring
  have h8 := mul_lt_mul_of_pos_left hlt hpos
  rw [mul_one] at h8
  have h9 := h3.trans h6
  rw [h7] at h9
  exact absurd h9 (not_le.mpr h8)

end Strategy

/-! ### Summaries -/

section Summary

variable {C : Type} [DecidableEq C]

/-- The colours of `A` occurring at time `a`. -/
def cls (τ : C → ℕ) (A : Finset C) (a : ℕ) : Finset C := {i ∈ A | τ i = a}

/-- The number of times below `j` at which at least `B` colours of `A` occur. -/
def nheavy (τ : C → ℕ) (A : Finset C) (j B : ℕ) : ℕ := #{a ∈ range j | B ≤ #(cls τ A a)}

/-- The first `B` heavy times are recorded. -/
def IsRec (τ : C → ℕ) (A : Finset C) (B a : ℕ) : Prop :=
  B ≤ #(cls τ A a) ∧ #{b ∈ range a | B ≤ #(cls τ A b)} < B

instance (τ : C → ℕ) (A : Finset C) (B a : ℕ) : Decidable (IsRec τ A B a) := by
  unfold IsRec; infer_instance

open Classical in
/-- A fixed choice of a subset of size `B`. -/
noncomputable def pick (B : ℕ) (s : Finset C) : Finset C :=
  if h : B ≤ #s then (exists_subset_card_eq h).choose else ∅

lemma pick_subset (B : ℕ) (s : Finset C) : pick B s ⊆ s := by
  unfold pick
  split_ifs with h
  · exact (exists_subset_card_eq h).choose_spec.1
  · simp

lemma card_pick {B : ℕ} {s : Finset C} (h : B ≤ #s) : #(pick B s) = B := by
  unfold pick
  rw [dite_eq_left h]
  exact (exists_subset_card_eq h).choose_spec.2

/-- The entry of the summary at time `a`. -/
noncomputable def ent (τ : C → ℕ) (A : Finset C) (B a : ℕ) : Finset C :=
  if IsRec τ A B a then pick B (cls τ A a) else ∅

/-- The summary of a history. -/
noncomputable def summ (τ : C → ℕ) (A : Finset C) (j B : ℕ) : List (Finset C) :=
  (List.range j).map (ent τ A B)

lemma rec_count (p : ℕ → Prop) [DecidablePred p] (B j : ℕ) :
    #{a ∈ range j | p a ∧ #{b ∈ range a | p b} < B} = min B #{a ∈ range j | p a} := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [range_add_one, filter_insert, filter_insert]
    by_cases h1 : p j
    · by_cases h2 : #{b ∈ range j | p b} < B
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, card_insert_of_notMem (by simp),
          card_insert_of_notMem (by simp), ih]
        omega
      · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1, card_insert_of_notMem (by simp), ih]
        omega
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, ih]

lemma countP_range (p : ℕ → Prop) [DecidablePred p] (j : ℕ) :
    (List.range j).countP (fun a => decide (p a)) = #{a ∈ range j | p a} := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.countP_append, ih, range_add_one, filter_insert]
    by_cases h : p j
    · rw [ite_eq_left h, card_insert_of_notMem (by simp)]; simp [h]
    · rw [ite_eq_right h]; simp [h]

lemma ent_ne_empty_iff {τ : C → ℕ} {A : Finset C} {B : ℕ} (hB : 1 ≤ B) (a : ℕ) :
    ent τ A B a ≠ ∅ ↔ IsRec τ A B a := by
  unfold ent
  split_ifs with h
  · simp only [h, iff_true]
    rw [← card_pos.trans nonempty_iff_ne_empty, card_pick h.1]
    exact hB
  · simp [h]

/-- The structural condition on lists used by the strategy. -/
def SummOK (B n : ℕ) (H : List (Finset C)) : Prop :=
  H.length = n ∧ (∀ h ∈ H, h = ∅ ∨ #h = B) ∧ B ≤ H.countP (fun h => h ≠ ∅)

lemma card_isRec {τ : C → ℕ} {A : Finset C} {j B : ℕ} (h : B ≤ nheavy τ A j B) :
    #{a ∈ range j | IsRec τ A B a} = B := by
  have := rec_count (fun a => B ≤ #(cls τ A a)) B j
  have h' : B ≤ #{a ∈ range j | B ≤ #(cls τ A a)} := h
  rw [min_eq_left h'] at this
  exact this

lemma summ_ok {τ : C → ℕ} {A : Finset C} {j B : ℕ} (hB : 1 ≤ B) (h : B ≤ nheavy τ A j B) :
    SummOK B j (summ τ A j B) := by
  refine ⟨by simp [summ], ?_, ?_⟩
  · intro x hx
    simp only [summ, List.mem_map, List.mem_range] at hx
    obtain ⟨a, _, rfl⟩ := hx
    unfold ent
    split_ifs with h
    · exact Or.inr (card_pick h.1)
    · exact Or.inl rfl
  · rw [summ, List.countP_map]
    have : ((fun h => decide (h ≠ ∅)) ∘ ent τ A B) = fun a => decide (IsRec τ A B a) := by
      funext a
      simp only [Function.comp]
      exact decide_eq_decide.mpr (ent_ne_empty_iff hB a)
    rw [this, countP_range, card_isRec h]

/-- A summary written with `B` positions and `B` words of length `B`. -/
def decode (j B : ℕ) (φ : Fin B → Fin j × (Fin B → C)) : List (Finset C) :=
  (List.range j).map fun a =>
    ({m | ((φ m).1 : ℕ) = a} : Finset (Fin B)).biUnion fun m => univ.image (φ m).2

lemma exists_decode {τ : C → ℕ} {A : Finset C} {j B : ℕ} (h : B ≤ nheavy τ A j B) :
    ∃ φ, decode j B φ = summ τ A j B := by
  let e := (Finset.equivFinOfCardEq (card_isRec h)).symm
  have he : ∀ m, IsRec τ A B (e m) := fun m => (mem_filter.mp (e m).2).2
  have hej : ∀ m, (e m : ℕ) < j := fun m => mem_range.mp (mem_filter.mp (e m).2).1
  let f : ∀ m, Fin B ≃ pick B (cls τ A (e m)) := fun m =>
    (Finset.equivFinOfCardEq (card_pick (he m).1)).symm
  refine ⟨fun m => (⟨e m, hej m⟩, fun l => (f m l : C)), ?_⟩
  unfold decode summ
  apply List.map_congr_left
  intro a ha
  rw [List.mem_range] at ha
  by_cases hr : IsRec τ A B a
  · obtain ⟨m, hm⟩ := e.surjective ⟨a, mem_filter.mpr ⟨mem_range.mpr ha, hr⟩⟩
    have hm' : (e m : ℕ) = a := by rw [hm]
    have h1 : ({m' | (e m' : ℕ) = a} : Finset (Fin B)) = {m} := by
      ext m'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h'; exact e.injective (Subtype.ext (h'.trans hm'.symm))
      · rintro rfl; exact hm'
    simp only [h1, singleton_biUnion]
    unfold ent
    rw [ite_eq_left hr, ← hm']
    ext c
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨l, rfl⟩; exact (f m l).2
    · intro hc
      obtain ⟨l, hl⟩ := (f m).surjective ⟨c, hc⟩
      exact ⟨l, by rw [hl]⟩
  · have h1 : ({m' | (e m' : ℕ) = a} : Finset (Fin B)) = ∅ := by
      ext m'
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h'
      exact hr (h' ▸ he m')
    simp only [h1, biUnion_empty]
    unfold ent
    rw [ite_eq_right hr]

lemma cls_congr {τ τ' : C → ℕ} {A U : Finset C} (hA : A ⊆ U) {b : ℕ}
    (h : ∀ c ∈ U, τ c = b ↔ τ' c = b) : cls τ A b = cls τ' A b := by
  unfold cls
  apply filter_congr
  intro c hc
  exact h c (hA hc)

lemma take_summ_congr {τ τ' : C → ℕ} {A U : Finset C} (hA : A ⊆ U) {a j B : ℕ}
    (h : ∀ c ∈ U, ∀ b < a, τ c = b ↔ τ' c = b) :
    (summ τ A j B).take a = (summ τ' A j B).take a := by
  unfold summ
  rw [← List.map_take, ← List.map_take, List.take_range]
  apply List.map_congr_left
  intro x hx
  rw [List.mem_range] at hx
  have hx' : x < a := by omega
  have h1 : ∀ b < a, cls τ A b = cls τ' A b := fun b hb =>
    cls_congr hA fun c hc => h c hc b hb
  have h2 : ({b ∈ range x | B ≤ #(cls τ A b)} : Finset ℕ) =
      {b ∈ range x | B ≤ #(cls τ' A b)} := by
    apply filter_congr
    intro b hb
    rw [h1 b ((mem_range.mp hb).trans hx')]
  unfold ent
  have h3 : IsRec τ A B x ↔ IsRec τ' A B x := by unfold IsRec; rw [h1 x hx', h2]
  by_cases h4 : IsRec τ A B x
  · rw [ite_eq_left h4, ite_eq_left (h3.mp h4), h1 x hx']
  · rw [ite_eq_right h4, ite_eq_right (fun h => h4 (h3.mpr h))]

/-- A hit in the summary happens at the time of the named colour. -/
lemma hit_time {τ : C → ℕ} {A : Finset C} {j B : ℕ} {p q : List (Finset C)} {h : Finset C} {i : C}
    (hs : summ τ A j B = p ++ h :: q) (hi : i ∈ h) :
    i ∈ A ∧ τ i < j ∧ p = (summ τ A j B).take (τ i) := by
  have hlen : (summ τ A j B).length = j := by simp [summ]
  have hpj : p.length < j := by rw [← hlen, hs]; simp
  have h1 : h = ent τ A B p.length := by
    have : (summ τ A j B)[p.length]? = some h := by rw [hs]; simp
    simp only [summ, List.getElem?_map, List.getElem?_range hpj, Option.map_some,
      Option.some.injEq] at this
    exact this.symm
  have h2 : i ∈ cls τ A p.length := by
    rw [h1] at hi
    unfold ent at hi
    split_ifs at hi
    · exact pick_subset _ _ hi
    · simp at hi
  obtain ⟨h3, h4⟩ := mem_filter.mp h2
  refine ⟨h3, by omega, ?_⟩
  rw [h4, hs]
  simp

end Summary

/-! ### The invariant and one pair of blocks -/

section Pair

variable {C : Type} [DecidableEq C]

/-- The invariant of Section 1: `τ x` gives the times of the colours of `U` in the history of `x`,
and `χ` is the edge-colouring. -/
structure Good (t j : ℕ) (U : Finset C) (V : Type) (τ : V → C → ℕ) (χ : V → V → C) : Prop where
  symm : ∀ x y, χ x y = χ y x
  lt : ∀ x, ∀ i ∈ U, τ x i < j
  card : ∀ x, ∀ a < j, #(cls (τ x) U a) = t
  mem : ∀ x y, x ≠ y → χ x y ∈ U
  ne : ∀ x y, x ≠ y → τ x (χ x y) ≠ τ y (χ x y)
  pre : ∀ x y, x ≠ y → ∀ c ∈ U, ∀ a, a < τ x (χ x y) → a < τ y (χ x y) → (τ x c = a ↔ τ y c = a)
  tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → χ x y = χ y z → χ x z = χ x y → False

variable [Fintype C]

open Classical in
/-- The colouring of Section 3 between two blocks. `A` is the set of colours missing in the block of
the vertices `y`, and `D` the set of colours missing in the block of the vertices `x`. -/
lemma exists_pair {t j B : ℕ} (hj : 1 ≤ j) (hB : 1 ≤ B) {U₁ U₂ A D : Finset C} {V₁ V₂ : Type}
    [Nonempty C] {τ₁ : V₁ → C → ℕ} {τ₂ : V₂ → C → ℕ} {χ₁ : V₁ → V₁ → C} {χ₂ : V₂ → V₂ → C}
    (g₁ : Good t j U₁ V₁ τ₁ χ₁) (g₂ : Good t j U₂ V₂ τ₂ χ₂) (hA : A ⊆ U₁) (hD : D ⊆ U₂)
    (hAD : Disjoint A D)
    (hnum : (j : ℝ) ^ #D * (((j * Fintype.card C ^ B) ^ B : ℕ) : ℝ) ^ (2 ^ B) *
      Real.exp (-(#D * (2 ^ B : ℕ) / j)) < 1) :
    ∃ f : V₁ → V₂ → C, (∀ x y, B ≤ nheavy (τ₁ x) A j B → f x y ∈ A ∨ f x y ∈ D) ∧
      (∀ x x' y, B ≤ nheavy (τ₁ x) A j B → B ≤ nheavy (τ₁ x') A j B → x ≠ x' →
        f x y = f x' y → f x y ∈ A → χ₁ x x' ≠ f x y) ∧
      (∀ x y y', B ≤ nheavy (τ₁ x) A j B → y ≠ y' → f x y = f x y' → f x y ∈ D →
        χ₂ y y' ≠ f x y) := by
  let Hs : Finset (List (Finset C)) := ({H ∈ univ.image (decode j B) | SummOK B j H})
  have hHs : ∀ x, B ≤ nheavy (τ₁ x) A j B → summ (τ₁ x) A j B ∈ Hs := by
    intro x hx
    simp only [Hs, mem_filter, mem_image, mem_univ, true_and]
    exact ⟨exists_decode hx, summ_ok hB hx⟩
  have hHcard : Fintype.card Hs ≤ (j * Fintype.card C ^ B) ^ B := by
    rw [Fintype.card_coe]
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    simp
  obtain ⟨F, hF⟩ := exists_words (S := Hs) (D := D) j (2 ^ B) hj (by
    refine lt_of_le_of_lt ?_ hnum
    rw [Fintype.card_coe]
    have : (Fintype.card Hs : ℝ) ≤ (((j * Fintype.card C ^ B) ^ B : ℕ) : ℝ) := by
      exact_mod_cast hHcard
    gcongr)
  let z : V₂ → D → Fin j := fun y i => ⟨τ₂ y i, g₂.lt y i (hD i.2)⟩
  have hstrat : ∀ y, ∃ g : List (Finset C) → Option C,
      (∀ p h q i, g p = some i → g (p ++ h :: q) ≠ some i) ∧
      (∀ H : Hs, (∀ i, F H i ≠ z y i) → ∃ (p : List (Finset C)) (h : Finset C) (q : List (Finset C)) (i : C),
        (H : List (Finset C)) = p ++ h :: q ∧ g p = some i ∧ i ∈ h) := by
    intro y
    obtain ⟨g, -, h2, h3⟩ := exists_strategy B j B ∅
      (({h | ∀ i, F h i ≠ z y i} : Finset Hs).image Subtype.val)
      (card_image_le.trans_lt (hF (z y))) (by
        intro H hH
        obtain ⟨H', -, rfl⟩ := mem_image.mp hH
        exact (mem_filter.mp H'.2).2) (by simp)
    refine ⟨g, h2, fun H hH => h3 H (mem_image.mpr ⟨H, by simpa using hH, rfl⟩)⟩
  choose g hg1 hg2 using hstrat
  have hex : ∀ x y, ∃ i, B ≤ nheavy (τ₁ x) A j B →
      (∃ (hi : i ∈ D) (h : summ (τ₁ x) A j B ∈ Hs), F ⟨_, h⟩ ⟨i, hi⟩ = z y ⟨i, hi⟩) ∨
      (i ∈ A ∧ τ₁ x i < j ∧ g y ((summ (τ₁ x) A j B).take (τ₁ x i)) = some i) := by
    intro x y
    by_cases hx : B ≤ nheavy (τ₁ x) A j B
    · by_cases h1 : ∀ i, F ⟨_, hHs x hx⟩ i ≠ z y i
      · obtain ⟨p, h, q, i, h2, h3, h4⟩ := hg2 y _ h1
        obtain ⟨h5, h6, h7⟩ := hit_time h2 h4
        exact ⟨i, fun _ => Or.inr ⟨h5, h6, h7 ▸ h3⟩⟩
      · push Not at h1
        obtain ⟨i, hi⟩ := h1
        exact ⟨i, fun _ => Or.inl ⟨i.2, hHs x hx, hi⟩⟩
    · obtain ⟨c⟩ := ‹Nonempty C›
      exact ⟨c, fun h => absurd h hx⟩
  choose f hf using hex
  have hnotA : ∀ i ∈ A, i ∉ D := fun i h1 h2 => Finset.disjoint_left.mp hAD h1 h2
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y hx
    rcases hf x y hx with ⟨h, -⟩ | ⟨h, -⟩
    exacts [Or.inr h, Or.inl h]
  · -- two hits by the same strategy on an old edge
    have asym : ∀ x x' y, B ≤ nheavy (τ₁ x) A j B → B ≤ nheavy (τ₁ x') A j B → x ≠ x' →
        f x y = f x' y → f x y ∈ A → χ₁ x x' = f x y → τ₁ x (f x y) < τ₁ x' (f x y) → False := by
      intro x x' y hx hx' hne hff hfA hχ hlt
      have h1 := (hf x y hx).resolve_left (fun h => hnotA _ hfA h.1)
      have h2 := (hf x' y hx').resolve_left (fun h => hnotA _ (hff ▸ hfA) h.1)
      rw [← hff] at h2
      set i := f x y
      have h3 := take_summ_congr (τ := τ₁ x) (τ' := τ₁ x') (B := B) (j := j) hA (a := τ₁ x i) (by
        intro c hc b hb
        exact g₁.pre x x' hne c hc b (by rw [hχ]; exact hb) (by rw [hχ]; exact hb.trans hlt))
      have h4 := h1.2.2
      rw [h3] at h4
      set s := summ (τ₁ x') A j B
      have hlen : s.length = j := by simp [s, summ]
      have h5 : s.take (τ₁ x' i) = s.take (τ₁ x i) ++
          s[τ₁ x i]'(by omega) :: (s.take (τ₁ x' i)).drop (τ₁ x i + 1) := by
        have h6 : τ₁ x i < (s.take (τ₁ x' i)).length := by rw [List.length_take]; omega
        have h7 := List.take_append_drop (τ₁ x i) (s.take (τ₁ x' i))
        rw [List.drop_eq_getElem_cons h6, List.take_take, min_eq_left hlt.le] at h7
        rw [List.getElem_take] at h7
        exact h7.symm
      have h6 := h2.2.2
      rw [h5] at h6
      exact hg1 y _ _ _ i h4 h6
    intro x x' y hx hx' hne hff hfA hχ
    have hn := g₁.ne x x' hne
    rw [hχ] at hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact asym x x' y hx hx' hne hff hfA hχ h
    · exact asym x' x y hx' hx hne.symm hff.symm (hff ▸ hfA) (by rw [g₁.symm, hχ, hff])
        (by rw [← hff]; exact h)
  · intro x y y' hx hne hff hfD hχ
    have h1 := (hf x y hx).resolve_right (fun h => hnotA _ h.1 hfD)
    have h2 := (hf x y' hx).resolve_right (fun h => hnotA _ h.1 (hff ▸ hfD))
    obtain ⟨a1, a2, a3⟩ := h1
    obtain ⟨b1, b2, b3⟩ := h2
    have hn := g₂.ne y y' hne
    rw [hχ] at hn
    apply hn
    have e : F ⟨_, a2⟩ ⟨f x y, a1⟩ = F ⟨_, b2⟩ ⟨f x y', b1⟩ := by
      congr 1; exact Subtype.ext hff
    rw [a3, b3] at e
    have := congrArg Fin.val e
    simp only [z] at this
    rw [this, hff]

end Pair

end Erdos554OddCycleRatios
