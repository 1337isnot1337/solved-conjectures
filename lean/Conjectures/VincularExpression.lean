-- NSXSHINOBI with Codex, solved-conjectures #1268 (MIT).
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/babson-steingrimsson-integrality/Expression.lean
-- Lean 4.35 port. Finite tests use only kernel reduction.

import Conjectures.VincularLayout

open Finset BigOperators
open scoped Classical

namespace VincularIntegrality

set_option maxRecDepth 4096

abbrev Signature := Fin 26 → Fin 26 → Bool

def digit (col : Fin 64) (g : Fin 3) : Nat := col.val / 4 ^ (2 - g.val) % 4

def lane (col : Fin 64) (g : Fin 3) : Fin 6 :=
  ⟨2 * g.val + digit col g / 2, by
    have h : digit col g < 4 := Nat.mod_lt _ (by decide)
    omega⟩

def choiceOf (col : Fin 64) : Fin 8 :=
  ⟨4 * (digit col 0 / 2) + 2 * (digit col 1 / 2) + digit col 2 / 2, by
    have h (g : Fin 3) : digit col g < 4 := Nat.mod_lt _ (by decide)
    have := h 0
    have := h 1
    have := h 2
    omega⟩

theorem lane_choice : ∀ (col : Fin 64) (g : Fin 3),
    leftSide (choiceOf col) g = true ↔ (lane col g).val % 2 = 0 := by decide

def bitsAsFin {n : Nat} (word : Fin n → Nat) (c : Core n) (i : Fin 6) : Fin 2 :=
  ⟨coreBits word c i, Nat.lt_succ_of_le (coreBits_le_one word c i)⟩

theorem accepts_bits : ∀ (col : Fin 64) (f : Fin 6 → Fin 2),
    accepts col (encodeBits (fun i => (f i).val)) = true ↔
    ∀ g : Fin 3, (f (lane col g)).val = digit col g % 2 := by decide +kernel

def signatureAccepts (col : Fin 64) (sig : Signature) : Prop :=
  (∀ i j : Fin 23, sig (markerIndex i) (markerIndex j) = decide (coreReference i < coreReference j)) ∧
  (∀ g : Fin 3, sig (thresholdIndex g) (fillerIndex g) = decide (digit col g % 2 = 1))

theorem bit_shape {n : Nat} (word : Fin n → Nat) (c : Core n) (col : Fin 64) (g : Fin 3) :
    coreBits word c (lane col g) =
      observedBit (word ((extend c (choiceOf col)).atPos (fillerIndex g)))
        (word ((extend c (choiceOf col)).atPos (thresholdIndex g))) := by
  have hdiv : (lane col g).val / 2 = g.val := by
    have h : digit col g < 4 := Nat.mod_lt _ (by decide)
    unfold lane
    dsimp
    omega
  rw [filler_unchanged, threshold_unchanged]
  unfold coreBits
  have he : (⟨(lane col g).val / 2, by omega⟩ : Fin 3) = g := Fin.ext hdiv
  simp only [he]
  cases h : leftSide (choiceOf col) g
  · have hn : ¬ (lane col g).val % 2 = 0 := by
      intro hn
      have ht := (lane_choice col g).mpr hn
      rw [h] at ht
      contradiction
    simp [hn]
  · simp [(lane_choice col g).mp h]

theorem extended_signature {n : Nat} (word : Fin n → Nat) (c : Core n) (col : Fin 64) :
    signatureAccepts col (orderType word (extend c (choiceOf col))) ↔
      coreOrder word c ∧ accepts col (coreWorld word c) = true := by
  have hb := accepts_bits col (bitsAsFin word c)
  change accepts col (encodeBits (coreBits word c)) = true ↔
    ∀ g : Fin 3, coreBits word c (lane col g) = digit col g % 2 at hb
  change _ ↔ coreOrder word c ∧ accepts col (encodeBits (coreBits word c)) = true
  rw [hb]
  unfold signatureAccepts
  apply and_congr
  · simp [orderType, marker_unchanged, coreOrder]
  · apply forall_congr'
    intro g
    change decide (_ < _) = decide (digit col g % 2 = 1) ↔ coreBits word c (lane col g) = _
    rw [bit_shape]
    unfold observedBit
    have hm : digit col g % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h : word ((extend c (choiceOf col)).atPos (thresholdIndex g)) <
        word ((extend c (choiceOf col)).atPos (fillerIndex g))
    · simp [h, eq_comm]
    · simp [h]
      omega

/-- Comparison matrices accepted here are realized by actual permutation words. -/
def realized (sig : Signature) : Prop :=
  ∃ word : Fin 26 → Nat, Function.Injective word ∧
    sig = orderType word (identityPlacement 26)

theorem realized_orderType {n : Nat} (word : Fin n → Nat) (hw : Function.Injective word)
    (p : Placement n 26) : realized (orderType word p) :=
  ⟨word ∘ p.atPos, hw.comp p.ordered.injective, rfl⟩

private noncomputable def signatureCatalogue : {s : Finset Signature // ∀ sig, sig ∈ s} :=
  let catalogue := Fintype.ofFinite Signature
  ⟨@Finset.univ Signature catalogue, @Finset.mem_univ Signature catalogue⟩

noncomputable def allSignatures : Finset Signature := signatureCatalogue.val

theorem mem_allSignatures (sig : Signature) : sig ∈ allSignatures :=
  signatureCatalogue.property sig

attribute [irreducible] allSignatures

noncomputable def matrices (col : Fin 64) : Finset Signature := by
  classical
  exact allSignatures.filter (fun sig => realized sig ∧ signatureAccepts col sig)

theorem mem_matrices_iff (col : Fin 64) (sig : Signature) :
    sig ∈ matrices col ↔ realized sig ∧ signatureAccepts col sig := by
  classical
  unfold matrices
  rw [Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem_allSignatures sig, h⟩⟩

attribute [irreducible] matrices

def matrixPattern (col : Fin 64) (sig : Signature) : OpenPattern 26 :=
  ⟨sig, layoutMask (choiceOf col)⟩

theorem count_matrix_sum {n : Nat} (word : Fin n → Nat) (hw : Function.Injective word)
    (col : Fin 64) :
    (∑ sig ∈ matrices col, count word (matrixPattern col sig)) =
      ∑ p : Placement n 26, if respectsLayout (choiceOf col) p ∧
          signatureAccepts col (orderType word p) then 1 else 0 := by
  classical
  unfold count
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  have ho (sig : Signature) : occurs word (matrixPattern col sig) p ↔
      orderType word p = sig ∧ respectsLayout (choiceOf col) p := Iff.rfl
  by_cases hm : respectsLayout (choiceOf col) p
  · simp only [ho, hm, and_true, true_and]
    by_cases hsig : signatureAccepts col (orderType word p)
    · rw [ite_eq_left hsig, Finset.sum_eq_single (orderType word p)]
      · simp
      · intro sig _ hne
        simp [Ne.symm hne]
      · intro hno
        exact (hno ((mem_matrices_iff col _).mpr ⟨realized_orderType word hw p, hsig⟩)).elim
    · rw [ite_eq_right hsig]
      apply Finset.sum_eq_zero
      intro sig hs
      have ht : signatureAccepts col sig := ((mem_matrices_iff col sig).mp hs).2
      have hn : orderType word p ≠ sig := fun he => hsig (he ▸ ht)
      simp [hn]
  · simp [ho, hm]

noncomputable def cylinderCount {n : Nat} (word : Fin n → Nat) (col : Fin 64) : Nat :=
  ∑ c : Core n, if coreOrder word c ∧ accepts col (coreWorld word c) = true then 1 else 0

theorem count_cylinder {n : Nat} (word : Fin n → Nat) (hw : Function.Injective word)
    (col : Fin 64) :
    (∑ sig ∈ matrices col, count word (matrixPattern col sig)) = cylinderCount word col := by
  classical
  rw [count_matrix_sum word hw col]
  unfold cylinderCount
  have hfilter :
      (∑ p : Placement n 26, if respectsLayout (choiceOf col) p ∧
        signatureAccepts col (orderType word p) then (1 : Nat) else 0) =
      ∑ p ∈ univ.filter (respectsLayout (choiceOf col)),
        if signatureAccepts col (orderType word p) then (1 : Nat) else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hm : respectsLayout (choiceOf col) p <;> simp [hm]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun c _ => extend c (choiceOf col)) ?_ ?_ ?_ ?_
  · intro c _
    simp [extend_respects]
  · intro c _ c' _ h
    simpa only [erase_extended] using congrArg eraseFillers h
  · intro p hp
    have hl : respectsLayout (choiceOf col) p := (mem_filter.mp hp).2
    exact ⟨eraseFillers p, mem_univ _, extend_erased _ _ hl⟩
  · intro c _
    by_cases h : coreOrder word c ∧ accepts col (coreWorld word c) = true
    · simp [h, (extended_signature word c col).mpr h]
    · have hn : ¬ signatureAccepts col (orderType word (extend c (choiceOf col))) :=
        fun he => h ((extended_signature word c col).mp he)
      simp [h, hn]

noncomputable def halfTerms : List (OpenPattern 26) :=
  selected.flatMap (fun col =>
    let column := Fin.ofNat 64 col
    ((matrices column).toList.map (matrixPattern column)))

theorem list_halfTerms {n : Nat} (word : Fin n → Nat) (hw : Function.Injective word) :
    (halfTerms.map (count word)).sum =
      (selected.map (fun col => cylinderCount word (Fin.ofNat 64 col))).sum := by
  classical
  have h (xs : List Nat) :
      ((xs.flatMap (fun col => (matrices (Fin.ofNat 64 col)).toList.map
        (matrixPattern (Fin.ofNat 64 col)))).map (count word)).sum =
      (xs.map (fun col => cylinderCount word (Fin.ofNat 64 col))).sum := by
    induction xs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map, List.map_cons, List.sum_cons]
      rw [ih, ← count_cylinder word hw (Fin.ofNat 64 c)]
      rw [Finset.sum_map_toList]
      rfl
  exact h selected

private theorem sum_indicator_list (p : Nat → Bool) (xs : List Nat) :
    (xs.map (fun x => if p x then 1 else 0)).sum = (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, Nat.add_comm]

theorem twice_statistic {n : Nat} (word : Fin n → Nat) (hw : Function.Injective word) :
    2 * statistic n word = (halfTerms.map (count word)).sum := by
  classical
  rw [list_halfTerms word hw]
  unfold statistic
  rw [Finset.mul_sum]
  have hcol : ∀ x ∈ selected, x < 64 := by decide
  have distribute (xs : List Nat) :
      (xs.map (fun col => cylinderCount word (Fin.ofNat 64 col))).sum =
      ∑ c : Core n, (xs.map (fun col =>
        if coreOrder word c ∧ accepts (Fin.ofNat 64 col) (coreWorld word c) = true then 1 else 0)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ← ih]
      rfl
  rw [distribute]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : coreOrder word c
  · simp only [hc, true_and, ite_true]
    rw [twice_target]
    unfold numerator
    rw [← sum_indicator_list]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    have hmod : (Fin.ofNat 64 x).val = x := Nat.mod_eq_of_lt (hcol x hx)
    rw [hmod]
  · simp [hc]

theorem halfTerms_four_runs : ∀ pat ∈ halfTerms, pat.mask.card = 22 := by
  intro pat hp
  obtain ⟨col, _, hcol⟩ := List.mem_flatMap.mp hp
  obtain ⟨sig, _, rfl⟩ := List.mem_map.mp hcol
  have h : ∀ s : Fin 8, (layoutMask s).card = 22 := by decide +kernel
  exact h _

end VincularIntegrality
