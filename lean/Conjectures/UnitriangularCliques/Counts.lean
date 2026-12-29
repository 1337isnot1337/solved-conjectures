import Conjectures.UnitriangularCliques.InnerBlocks
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The numbers of matrices of the two largest indices

The first two superdiagonals decide whether a strictly upper triangular matrix has index `n` or
`n - 1`, and which entries of `X^(n-2)` are nonzero. We count with these coordinates.
-/

namespace UnitriangularCliques

open Finset Matrix

variable {F : Type*} [Field F] {m : ℕ}

/-- Positions above the second superdiagonal. -/
abbrev Rest (m : ℕ) : Type := {p : Fin (m + 3) × Fin (m + 3) // p.1.1 + 2 < p.2.1}

/-- The strictly upper triangular matrix with prescribed first and second superdiagonals. -/
def assemble (a : Fin (m + 2) → F) (c : Fin (m + 1) → F) (r : Rest m → F) :
    Matrix (Fin (m + 3)) (Fin (m + 3)) F := fun i j =>
  if h : i.1 + 1 = j.1 then a ⟨i, by omega⟩
  else if h : i.1 + 2 = j.1 then c ⟨i, by omega⟩
  else if h : i.1 + 2 < j.1 then r ⟨(i, j), h⟩
  else 0

theorem assemble_strictUpper (a : Fin (m + 2) → F) (c : Fin (m + 1) → F) (r : Rest m → F) :
    StrictUpper (assemble a c r) := by
  intro i j h
  have h' : j.1 ≤ i.1 := h
  simp only [assemble]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

theorem ent_assemble_one (a : Fin (m + 2) → F) (c : Fin (m + 1) → F) (r : Rest m → F)
    (i : Fin (m + 2)) : ent (assemble a c r) i (i + 1) = a i := by
  rw [ent_of_lt _ (by omega) (by omega)]
  simp [assemble]

theorem ent_assemble_two (a : Fin (m + 2) → F) (c : Fin (m + 1) → F) (r : Rest m → F)
    (i : Fin (m + 1)) : ent (assemble a c r) i (i + 2) = c i := by
  rw [ent_of_lt _ (by omega) (by omega)]
  simp [assemble]

theorem assemble_injective : Function.Injective
    fun p : (Fin (m + 2) → F) × (Fin (m + 1) → F) × (Rest m → F) => assemble p.1 p.2.1 p.2.2 := by
  rintro ⟨a, c, r⟩ ⟨a', c', r'⟩ h
  simp only at h
  have h1 : a = a' := funext fun i => by
    rw [← ent_assemble_one a c r i, h, ent_assemble_one]
  have h2 : c = c' := funext fun i => by
    rw [← ent_assemble_two a c r i, h, ent_assemble_two]
  have h3 : r = r' := funext fun p => by
    have := congrFun (congrFun h p.1.1) p.1.2
    have hp := p.2
    simp only [assemble] at this
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hp, dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left hp] at this
    exact this
  rw [h1, h2, h3]

theorem exists_assemble {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : StrictUpper X) :
    ∃ p : (Fin (m + 2) → F) × (Fin (m + 1) → F) × (Rest m → F), assemble p.1 p.2.1 p.2.2 = X := by
  refine ⟨(fun i => X ⟨i, by omega⟩ ⟨i + 1, by omega⟩, fun i => X ⟨i, by omega⟩ ⟨i + 2, by omega⟩,
    fun p => X p.1.1 p.1.2), ?_⟩
  ext i j
  simp only [assemble]
  split_ifs with h1 h2 h3
  · congr 1; exact Fin.ext h1
  · congr 1; exact Fin.ext h2
  · rfl
  · exact (hX i j (by rw [Fin.le_def]; omega)).symm

theorem card_rest (m : ℕ) : Fintype.card (Rest m) = (m + 1).choose 2 := by
  classical
  have h1 : Fintype.card (Rest m) = ∑ j : Fin (m + 3), (j.1 - 2) := by
    rw [Fintype.card_subtype, card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun j _ => ?_
    have : (univ.filter fun p : Fin (m + 3) × Fin (m + 3) => p.1.1 + 2 < p.2.1).filter
        (fun p => p.2 = j) = (univ.filter fun i : Fin (m + 3) => i.1 < j.1 - 2).map
          ⟨fun i => (i, j), fun _ _ h => (Prod.ext_iff.1 h).1⟩ := by
      ext ⟨i, k⟩
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨i, by omega, rfl⟩
      · rintro ⟨i', h, h'⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact ⟨by omega, rfl⟩
    rw [this, card_map, Fin.card_filter_val_lt]
    omega
  rw [h1, Fin.sum_univ_eq_sum_range (fun j => j - 2) (m + 3), sum_range_succ', sum_range_succ']
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_cancel, Nat.zero_add, Nat.zero_sub,
    Nat.reduceSub, Nat.add_zero]
  rw [Finset.sum_range_id, Nat.choose_two_right]

section Finite

variable [Fintype F]

/-- Counting strictly upper triangular matrices by the first two superdiagonals. -/
theorem ncard_assemble (P : Matrix (Fin (m + 3)) (Fin (m + 3)) F → Prop)
    (Q : Set ((Fin (m + 2) → F) × (Fin (m + 1) → F))) (hP : ∀ X, P X → StrictUpper X)
    (hPQ : ∀ a c r, P (assemble a c r) ↔ (a, c) ∈ Q) :
    {X | P X}.ncard = Q.ncard * Fintype.card F ^ (m + 1).choose 2 := by
  classical
  have h : {X | P X} = (fun p : ((Fin (m + 2) → F) × (Fin (m + 1) → F)) × (Rest m → F) =>
      assemble p.1.1 p.1.2 p.2) '' (Q ×ˢ Set.univ) := by
    ext X
    constructor
    · intro hX
      obtain ⟨⟨a, c, r⟩, rfl⟩ := exists_assemble (hP X hX)
      exact ⟨((a, c), r), ⟨(hPQ a c r).1 hX, trivial⟩, rfl⟩
    · rintro ⟨⟨⟨a, c⟩, r⟩, ⟨h, -⟩, rfl⟩
      exact (hPQ a c r).2 h
  rw [h, Set.ncard_image_of_injective, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fun, card_rest]
  rintro ⟨⟨a, c⟩, r⟩ ⟨⟨a', c'⟩, r'⟩ h
  have := @assemble_injective F _ m (a, c, r) (a', c', r') h
  simp only [Prod.mk.injEq] at this ⊢
  exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩

/-- The number of vectors with zero set in a given family. -/
theorem card_zeroSet [DecidableEq F] {k : ℕ} (𝒮 : Finset (Finset (Fin k))) :
    (univ.filter fun a : Fin k → F => (univ.filter fun i => a i = 0) ∈ 𝒮).card =
      ∑ S ∈ 𝒮, (Fintype.card F - 1) ^ (k - S.card) := by
  rw [card_eq_sum_card_fiberwise (s := univ.filter fun a : Fin k → F =>
      (univ.filter fun i => a i = 0) ∈ 𝒮) (f := fun a : Fin k → F => univ.filter fun i => a i = 0)
    (t := 𝒮) (fun a ha => (mem_filter.1 (mem_coe.1 ha)).2)]
  refine sum_congr rfl fun S hS => ?_
  have : (univ.filter fun a : Fin k → F => (univ.filter fun i => a i = 0) ∈ 𝒮).filter
      (fun a => (univ.filter fun i => a i = 0) = S) =
      Fintype.piFinset fun i => if i ∈ S then ({0} : Finset F) else univ.erase 0 := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, rfl⟩ i
      split_ifs with h <;> simpa using h
    · intro h
      have : (univ.filter fun i => a i = 0) = S := by
        ext i
        have := h i
        split_ifs at this with h' <;> simp_all
      exact ⟨this ▸ hS, this⟩
  rw [this, Fintype.card_piFinset]
  have h1 : ∀ i, (if i ∈ S then ({0} : Finset F) else univ.erase 0).card =
      if i ∈ S then 1 else Fintype.card F - 1 := by
    intro i; split_ifs <;> simp [card_erase_of_mem]
  simp only [h1]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin]

/-- The nonzero values of a nonzero linear functional. -/
theorem card_functional_ne_zero [DecidableEq F] {k : ℕ} (g : Fin (k + 1) → F) (hg : g ≠ 0) :
    (univ.filter fun c : Fin (k + 1) → F => ∑ i, c i * g i ≠ 0).card =
      (Fintype.card F - 1) * Fintype.card F ^ k := by
  let L : (Fin (k + 1) → F) →ₗ[F] F :=
    ∑ i, (LinearMap.proj i : (Fin (k + 1) → F) →ₗ[F] F).smulRight (g i)
  have hL : ∀ c, L c = ∑ i, c i * g i := by intro c; simp [L]
  have hL0 : L ≠ 0 := by
    intro h
    apply hg
    ext i
    have := hL (Pi.single i 1)
    rw [h] at this
    simpa [Pi.single_apply] using this.symm
  have hr : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 (LinearMap.surjective hL0)
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
  have h2 : Nat.card (LinearMap.ker L) = Fintype.card F ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
      show Module.finrank F (LinearMap.ker L) = k by omega]
  have h3 : (univ.filter fun c : Fin (k + 1) → F => ∑ i, c i * g i = 0).card =
      Fintype.card F ^ k := by
    rw [← h2, ← Set.ncard_coe_finset, ← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
    congr 1
    ext c
    simp [hL]
  have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (k + 1) → F)))
    (fun c => ∑ i, c i * g i = 0)
  rw [h3, card_univ, Fintype.card_fun, Fintype.card_fin, pow_succ] at h4
  simp only [← ne_eq] at h4
  rw [Nat.sub_mul, one_mul]
  have : Fintype.card F ^ k * Fintype.card F = Fintype.card F * Fintype.card F ^ k := mul_comm _ _
  rw [← this, ← h4, Nat.add_sub_cancel_left]

/-! ### The three families -/

section Families

omit [Fintype F] in
/-- The three interesting entries of `X^(n-2)` for an assembled matrix. -/
theorem prod_left_ne_zero_iff [DecidableEq F] (a : Fin (m + 2) → F) (c : Fin (m + 1) → F)
    (r : Rest m → F) : ent (assemble a c r ^ (m + 1)) 0 (m + 1) ≠ 0 ↔
      (univ.filter fun i => a i = 0) ⊆ {Fin.last _} := by
  have h := ent_pow_diag (assemble_strictUpper a c r) (m + 1) (i := 0) (by omega)
  rw [Nat.zero_add] at h
  rw [h, prod_ne_zero_iff]
  constructor
  · intro h i hi
    rw [mem_singleton]
    by_contra hne
    have := h i.1 (mem_range.2 (by have := Fin.val_lt_last hne; omega))
    rw [Nat.zero_add, ent_assemble_one] at this
    exact this (mem_filter.1 hi).2
  · intro h l hl h0
    rw [mem_range] at hl
    rw [Nat.zero_add, ent_assemble_one a c r ⟨l, by omega⟩] at h0
    have := mem_singleton.1 (h (mem_filter.2 ⟨mem_univ _, h0⟩))
    have := congrArg Fin.val this
    simp at this; omega

omit [Fintype F] in
theorem prod_right_ne_zero_iff [DecidableEq F] (a : Fin (m + 2) → F) (c : Fin (m + 1) → F)
    (r : Rest m → F) : ent (assemble a c r ^ (m + 1)) 1 (m + 2) ≠ 0 ↔
      (univ.filter fun i => a i = 0) ⊆ {0} := by
  have h := ent_pow_diag (assemble_strictUpper a c r) (m + 1) (i := 1) (by omega)
  rw [show 1 + (m + 1) = m + 2 by omega] at h
  rw [h, prod_ne_zero_iff]
  constructor
  · intro h i hi
    rw [mem_singleton]
    by_contra hne
    have h0 : i.1 ≠ 0 := fun e => hne (Fin.ext e)
    have := h (i.1 - 1) (mem_range.2 (by omega))
    rw [show 1 + (i.1 - 1) = i.1 by omega, ent_assemble_one] at this
    exact this (mem_filter.1 hi).2
  · intro h l hl h0
    rw [mem_range] at hl
    rw [ent_assemble_one a c r ⟨1 + l, by omega⟩] at h0
    have := mem_singleton.1 (h (mem_filter.2 ⟨mem_univ _, h0⟩))
    have := congrArg Fin.val this
    simp at this

/-- The coefficients of the second superdiagonal in the corner entry of `X^(n-2)`. -/
def cornerCoeff (a : Fin (m + 2) → F) (t : Fin (m + 1)) : F :=
  ∏ i : Fin (m + 2), if i = t.castSucc ∨ i = t.succ then 1 else a i

omit [Fintype F] in
theorem cornerCoeff_ne_zero_iff [DecidableEq F] (a : Fin (m + 2) → F) (t : Fin (m + 1)) :
    cornerCoeff a t ≠ 0 ↔ (univ.filter fun i => a i = 0) ⊆ {t.castSucc, t.succ} := by
  rw [cornerCoeff, prod_ne_zero_iff]
  constructor
  · intro h i hi
    have := h i (mem_univ _)
    by_contra hne
    rw [mem_insert, mem_singleton] at hne
    rw [ite_eq_right hne] at this
    exact this (mem_filter.1 hi).2
  · intro h i _
    split_ifs with hi
    · exact one_ne_zero
    · intro h0
      exact hi (by simpa using h (mem_filter.2 ⟨mem_univ _, h0⟩))

omit [Fintype F] in
theorem ent_corner_pow (a : Fin (m + 2) → F) (c : Fin (m + 1) → F) (r : Rest m → F) :
    ent (assemble a c r ^ (m + 1)) 0 (m + 2) = ∑ t, c t * cornerCoeff a t := by
  have h := ent_pow_diag_succ (assemble_strictUpper a c r) (m + 1) (i := 0) (by omega)
  rw [show 0 + (m + 1) + 1 = m + 2 by omega] at h
  rw [h, ← Fin.sum_univ_eq_sum_range (fun t => ent (assemble a c r) (0 + t) (0 + t + 2) *
    ((∏ l ∈ range t, ent (assemble a c r) (0 + l) (0 + l + 1)) *
      ∏ l ∈ Ico (t + 1) (m + 1), ent (assemble a c r) (0 + l + 1) (0 + l + 2))) (m + 1)]
  refine sum_congr rfl fun t _ => ?_
  simp only [Nat.zero_add]
  rw [ent_assemble_two]
  congr 1
  let g : ℕ → F := fun l => if l = t.1 ∨ l = t.1 + 1 then 1 else ent (assemble a c r) l (l + 1)
  have h1 : cornerCoeff a t = ∏ l ∈ range (m + 2), g l := by
    rw [← Fin.prod_univ_eq_prod_range g (m + 2), cornerCoeff]
    refine prod_congr rfl fun i _ => ?_
    simp only [g, ent_assemble_one, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  have ht := t.2
  rw [h1, show range (m + 2) = Ico 0 (m + 2) from range_eq_Ico _, ← prod_Ico_consecutive g (Nat.zero_le t.1) (by omega : t.1 ≤ m + 2),
    prod_eq_prod_Ico_succ_bot (by omega : t.1 < m + 2),
    prod_eq_prod_Ico_succ_bot (by omega : t.1 + 1 < m + 2)]
  have g1 : g t.1 = 1 := by simp [g]
  have g2 : g (t.1 + 1) = 1 := by simp [g]
  rw [g1, g2, one_mul, one_mul]
  congr 1
  · refine prod_congr (range_eq_Ico _) fun l hl => ?_
    rw [mem_Ico] at hl
    simp only [g]
    rw [ite_eq_right (by omega)]
  · rw [show m + 2 = m + 1 + 1 from rfl, ← prod_Ico_add' g (t.1 + 1) (m + 1) 1]
    refine prod_congr rfl fun l hl => ?_
    rw [mem_Ico] at hl
    simp only [g]
    rw [ite_eq_right (by omega)]

omit [Fintype F] in
/-- An inner matrix in terms of the entries of its power. -/
theorem inner_iff {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} : Inner X ↔
    StrictUpper X ∧ ent (X ^ (m + 1)) 0 (m + 1) = 0 ∧ ent (X ^ (m + 1)) 1 (m + 2) = 0 ∧
      ent (X ^ (m + 1)) 0 (m + 2) ≠ 0 := by
  constructor
  · rintro ⟨hX, ζ, hζ, h⟩
    refine ⟨hX, ?_, ?_, ?_⟩
    · rw [h, ent_smul, ent_corner (by omega), mul_zero]
    · rw [h, ent_smul, ent_corner (by omega), mul_zero]
    · rwa [h, ent_smul, ent_corner_self, mul_one]
  · rintro ⟨hX, h1, h2, h3⟩
    refine ⟨hX, _, h3, ?_⟩
    ext i j
    rw [← ent_val (X ^ (m + 1)), Matrix.smul_apply, ← ent_val (corner F m), smul_eq_mul]
    by_cases hij : i.1 = 0 ∧ j.1 = m + 2
    · rw [hij.1, hij.2, ent_corner_self, mul_one]
    · rw [ent_corner hij, mul_zero]
      rcases lt_or_ge j.1 (i.1 + (m + 1)) with h | h
      · exact ent_pow_eq_zero hX _ h
      · have hj := j.2
        rcases (show (i.1 = 0 ∧ j.1 = m + 1) ∨ (i.1 = 1 ∧ j.1 = m + 2) by omega) with ⟨e, e'⟩ | ⟨e, e'⟩
        · rw [e, e', h1]
        · rw [e, e', h2]

end Families

/-- The number of regular matrices. -/
theorem ncard_regular : {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F | LeftLong X ∧ RightLong X}.ncard =
    (Fintype.card F - 1) ^ (m + 2) * Fintype.card F ^ (m + 1) *
      Fintype.card F ^ (m + 1).choose 2 := by
  classical
  rw [ncard_assemble (fun X => LeftLong X ∧ RightLong X)
    (((univ.filter fun a : Fin (m + 2) → F => (univ.filter fun i => a i = 0) ∈
      ({∅} : Finset (Finset (Fin (m + 2))))) ×ˢ (univ : Finset (Fin (m + 1) → F)) : Finset _) : Set _)
    (fun X h => h.1.1)]
  · have hz := card_zeroSet (F := F) ({∅} : Finset (Finset (Fin (m + 2))))
    rw [Set.ncard_coe_finset, card_product]
    simp only [sum_singleton, card_empty, Nat.sub_zero] at hz
    rw [← hz, card_univ, Fintype.card_fun, Fintype.card_fin]
  · intro a c r
    rw [LeftLong, RightLong, prod_left_ne_zero_iff, prod_right_ne_zero_iff]
    simp only [assemble_strictUpper, true_and, coe_product, coe_univ, Set.mem_prod, mem_coe,
      Set.mem_univ, and_true, mem_filter, mem_univ, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rw [eq_empty_iff_forall_notMem]
      intro i hi
      have e1 := mem_singleton.1 (h1 hi)
      have e2 := mem_singleton.1 (h2 hi)
      rw [e1] at e2
      exact absurd (congrArg Fin.val e2) (by simp)
    · intro h; rw [h]; simp

/-- The number of matrices with a long row of nonzero superdiagonal entries. -/
theorem ncard_long : {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F | Long X}.ncard =
    ((Fintype.card F - 1) ^ (m + 2) + 2 * (Fintype.card F - 1) ^ (m + 1)) *
      Fintype.card F ^ (m + 1) * Fintype.card F ^ (m + 1).choose 2 := by
  classical
  have h0 : (0 : Fin (m + 2)) ≠ Fin.last _ := by
    intro e; exact absurd (congrArg Fin.val e) (by simp)
  rw [ncard_assemble Long
    (((univ.filter fun a : Fin (m + 2) → F => (univ.filter fun i => a i = 0) ∈
      ({∅, {0}, {Fin.last _}} : Finset (Finset (Fin (m + 2))))) ×ˢ
        (univ : Finset (Fin (m + 1) → F)) : Finset _) : Set _) (fun X h => h.strictUpper)]
  · have hz := card_zeroSet (F := F) ({∅, {0}, {Fin.last _}} : Finset (Finset (Fin (m + 2))))
    rw [sum_insert, sum_pair] at hz
    · rw [Set.ncard_coe_finset, card_product, hz]
      simp only [card_empty, card_singleton, card_univ, Fintype.card_fun, Fintype.card_fin,
        Nat.sub_zero, show m + 2 - 1 = m + 1 by omega]
      ring
    · simp
    · simp [Finset.ext_iff]
  · intro a c r
    rw [Long, LeftLong, RightLong, prod_left_ne_zero_iff, prod_right_ne_zero_iff]
    simp only [assemble_strictUpper, true_and, coe_product, coe_univ, Set.mem_prod, mem_coe,
      Set.mem_univ, and_true, mem_filter, mem_univ, mem_singleton, mem_insert, subset_singleton_iff]
    tauto

/-- The number of inner matrices. -/
theorem ncard_inner : {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F | Inner X}.ncard =
    (m * (Fintype.card F - 1) ^ (m + 1) + (m + 1) * (Fintype.card F - 1) ^ m) *
      ((Fintype.card F - 1) * Fintype.card F ^ m) * Fintype.card F ^ (m + 1).choose 2 := by
  classical
  let 𝒮₁ : Finset (Finset (Fin (m + 2))) := univ.image fun i : Fin m => {i.castSucc.succ}
  let 𝒮₂ : Finset (Finset (Fin (m + 2))) := univ.image fun i : Fin (m + 1) => {i.castSucc, i.succ}
  have hc1 : ∀ S ∈ 𝒮₁, S.card = 1 := by
    intro S hS; obtain ⟨i, -, rfl⟩ := mem_image.1 hS; exact card_singleton _
  have hc2 : ∀ S ∈ 𝒮₂, S.card = 2 := by
    intro S hS; obtain ⟨i, -, rfl⟩ := mem_image.1 hS
    exact card_pair (Fin.castSucc_lt_succ).ne
  have hdisj : Disjoint 𝒮₁ 𝒮₂ := by
    rw [disjoint_left]; intro S h h'
    have := hc1 S h; have := hc2 S h'; omega
  have hn1 : 𝒮₁.card = m := by
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j h
    have := singleton_injective h
    simpa using this
  have hn2 : 𝒮₂.card = m + 1 := by
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j h
    simp only at h
    have h1 : i.castSucc ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 2))) := by
      rw [← h]; simp
    have h2 : i.succ ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 2))) := by
      rw [← h]; simp
    simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h1 h2
    exact Fin.ext (by omega)
  let A : Finset (Fin (m + 2) → F) :=
    univ.filter fun a => (univ.filter fun i => a i = 0) ∈ 𝒮₁ ∪ 𝒮₂
  let B : (Fin (m + 2) → F) → Finset (Fin (m + 1) → F) := fun a =>
    univ.filter fun c => ∑ t, c t * cornerCoeff a t ≠ 0
  -- which zero sets occur
  have hzero : ∀ a : Fin (m + 2) → F, a ∈ A ↔
      (¬ (univ.filter fun i => a i = 0) ⊆ {Fin.last _}) ∧
      (¬ (univ.filter fun i => a i = 0) ⊆ {0}) ∧ cornerCoeff a ≠ 0 := by
    intro a
    have hne : cornerCoeff a ≠ 0 ↔ ∃ t : Fin (m + 1),
        (univ.filter fun i => a i = 0) ⊆ {t.castSucc, t.succ} := by
      rw [Function.ne_iff]
      exact exists_congr fun t => cornerCoeff_ne_zero_iff a t
    rw [hne]
    simp only [A, mem_filter, mem_univ, true_and, mem_union, 𝒮₁, 𝒮₂, mem_image]
    set S := univ.filter fun i => a i = 0
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · rw [← hi]
        refine ⟨?_, ?_, i.castSucc, ?_⟩
        · rw [singleton_subset_singleton]
          intro e; have := congrArg Fin.val e; simp at this; omega
        · rw [singleton_subset_singleton]
          exact Fin.succ_ne_zero _
        · simp
      · rw [← hi]
        refine ⟨fun h => ?_, fun h => ?_, i, subset_rfl⟩
        · have := card_le_card h
          rw [card_pair (Fin.castSucc_lt_succ).ne, card_singleton] at this; omega
        · have := card_le_card h
          rw [card_pair (Fin.castSucc_lt_succ).ne, card_singleton] at this; omega
    · rintro ⟨h1, h2, t, h3⟩
      rw [subset_singleton_iff, not_or] at h1 h2
      by_cases hp : S = {t.castSucc, t.succ}
      · exact Or.inr ⟨t, hp.symm⟩
      · left
        have hS : S = {t.castSucc} ∨ S = {t.succ} := by
          by_cases h4 : t.castSucc ∈ S
          · by_cases h5 : t.succ ∈ S
            · exact absurd (subset_antisymm h3 (insert_subset h4 (singleton_subset_iff.2 h5))) hp
            · exact Or.inl (((subset_singleton_iff (s := S)).1 fun x hx => by
                rcases mem_insert.1 (h3 hx) with e | e
                · exact mem_singleton.2 e
                · exact absurd (mem_singleton.1 e ▸ hx) h5).resolve_left h1.1)
          · exact Or.inr (((subset_singleton_iff (s := S)).1 fun x hx => by
                rcases mem_insert.1 (h3 hx) with e | e
                · exact absurd (e ▸ hx) h4
                · exact e).resolve_left h1.1)
        rcases hS with hS | hS
        · have ht : t.1 ≠ 0 := fun e => h2.2 (hS.trans (by congr 1; exact Fin.ext e))
          refine ⟨⟨t.1 - 1, by omega⟩, Eq.trans ?_ hS.symm⟩
          rw [singleton_inj]
          exact Fin.ext (by simp; omega)
        · have ht : t.1 ≠ m := fun e => h1.2 (hS.trans (by congr 1; exact Fin.ext (by simp [e])))
          exact ⟨⟨t.1, by omega⟩, hS.symm⟩
  rw [ncard_assemble Inner ((A.sigma B).image (fun p => (p.1, p.2)) : Finset _) (fun X h => h.1)]
  · have hz := card_zeroSet (F := F) (𝒮₁ ∪ 𝒮₂)
    have hz1 : ∑ S ∈ 𝒮₁, (Fintype.card F - 1) ^ (m + 2 - S.card) =
        m * (Fintype.card F - 1) ^ (m + 1) := by
      rw [sum_congr rfl fun S hS => by rw [hc1 S hS], sum_const, hn1, smul_eq_mul]; rfl
    have hz2 : ∑ S ∈ 𝒮₂, (Fintype.card F - 1) ^ (m + 2 - S.card) =
        (m + 1) * (Fintype.card F - 1) ^ m := by
      rw [sum_congr rfl fun S hS => by rw [hc2 S hS], sum_const, hn2, smul_eq_mul]; rfl
    rw [sum_union hdisj, hz1, hz2] at hz
    change A.card = _ at hz
    rw [Set.ncard_coe_finset, card_image_of_injective _ (by
      rintro ⟨a, c⟩ ⟨a', c'⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl), card_sigma, sum_congr rfl (fun a ha => card_functional_ne_zero (cornerCoeff a)
        ((hzero a).1 ha).2.2), sum_const, hz]
    rw [smul_eq_mul]
  · intro a c r
    have h1 := prod_left_ne_zero_iff a c r
    have h2 := prod_right_ne_zero_iff a c r
    rw [inner_iff, ent_corner_pow]
    have h3 : (a, c) ∈ ((((A.sigma B).image fun p => (p.1, p.2)) : Finset _) : Set
        ((Fin (m + 2) → F) × (Fin (m + 1) → F))) ↔ a ∈ A ∧ ∑ t, c t * cornerCoeff a t ≠ 0 := by
      simp only [coe_image, Set.mem_image, mem_coe, mem_sigma]
      constructor
      · rintro ⟨⟨a', c'⟩, ⟨h, h'⟩, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨h, (mem_filter.1 h').2⟩
      · rintro ⟨h, h'⟩
        exact ⟨⟨a, c⟩, ⟨h, mem_filter.2 ⟨mem_univ _, h'⟩⟩, rfl⟩
    rw [h3, hzero, ← h1, ← h2, not_not, not_not]
    constructor
    · rintro ⟨-, e1, e2, e3⟩
      refine ⟨⟨e1, e2, fun h => e3 ?_⟩, e3⟩
      simp [h]
    · rintro ⟨⟨e1, e2, -⟩, e3⟩
      exact ⟨assemble_strictUpper a c r, e1, e2, e3⟩

end Finite

end UnitriangularCliques
