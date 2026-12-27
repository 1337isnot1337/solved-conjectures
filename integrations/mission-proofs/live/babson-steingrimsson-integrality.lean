import Definitions.Def_Prove2MeVincularMeans

open scoped Classical
open Filter Topology

namespace VincularCE

open Prove2MeVincularMeans

/-! ## Section 1: Finite 3-gap Boolean table and impossibility of nonnegative integer decomposition -/

def bitA (x : Fin 64) (g : Fin 3) : Bool :=
  ((x.val / 2 ^ (5 - 2 * g.val)) % 2) == 1

def bitB (x : Fin 64) (g : Fin 3) : Bool :=
  ((x.val / 2 ^ (4 - 2 * g.val)) % 2) == 1

def litHolds (lit : Fin 4) (a b : Bool) : Bool :=
  match lit.val with
  | 0 => !a
  | 1 => a
  | 2 => !b
  | _ => b

def cylDigit (c : Fin 64) (g : Fin 3) : Fin 4 :=
  ⟨(c.val / 4 ^ (2 - g.val)) % 4, Nat.mod_lt _ (by decide)⟩

def inCyl (c x : Fin 64) : Bool :=
  litHolds (cylDigit c 0) (bitA x 0) (bitB x 0) &&
  litHolds (cylDigit c 1) (bitA x 1) (bitB x 1) &&
  litHolds (cylDigit c 2) (bitA x 2) (bitB x 2)

def C16 : List (Fin 64) :=
  [3, 5, 11, 14, 18, 20, 26, 31, 32, 38, 40, 45, 49, 55, 57, 60]

def h2 (x : Fin 64) : ℕ :=
  (C16.filter fun c => inCyl c x).length

def hTable (x : Fin 64) : ℕ :=
  h2 x / 2

lemma h2_eq_two_mul_hTable (x : Fin 64) : h2 x = 2 * hTable x := by
  revert x; decide

lemma hTable_six : hTable 6 = 1 := by decide

def zeroRows : List (Fin 64) := [2, 13, 16, 24, 35, 43, 49, 62]

lemma hTable_zeroRows : ∀ z ∈ zeroRows, hTable z = 0 := by decide

def isZeroCyl (c : Fin 64) : Bool :=
  zeroRows.any fun z => inCyl c z

lemma cyl_zero_of_isZeroCyl {coeff : Fin 64 → ℕ}
    (hrep : ∀ x : Fin 64, ∑ c : Fin 64, (if inCyl c x = true then coeff c else 0) = hTable x)
    {c : Fin 64} (hz : isZeroCyl c = true) : coeff c = 0 := by
  rw [isZeroCyl, List.any_eq_true] at hz
  obtain ⟨z, hz_mem, hcz⟩ := hz
  have hsum := hrep z
  rw [hTable_zeroRows z hz_mem] at hsum
  have hle : (if inCyl c z = true then coeff c else 0) ≤
      ∑ c' : Fin 64, (if inCyl c' z = true then coeff c' else 0) :=
    Finset.single_le_sum (f := fun c' : Fin 64 => if inCyl c' z = true then coeff c' else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  rw [if_pos hcz, hsum] at hle
  exact Nat.eq_zero_of_le_zero hle

def survInRow (x : Fin 64) : Finset (Fin 64) :=
  Finset.univ.filter fun c => inCyl c x = true ∧ isZeroCyl c = false

lemma sum_eq_survInRow {coeff : Fin 64 → ℕ}
    (hrep : ∀ x : Fin 64, ∑ c : Fin 64, (if inCyl c x = true then coeff c else 0) = hTable x)
    (x : Fin 64) :
    ∑ c ∈ survInRow x, coeff c = hTable x := by
  rw [← hrep x]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (survInRow x))]
  · refine Finset.sum_congr rfl fun c hc => ?_
    simp only [survInRow, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [if_pos hc.1]
  · intro c _ hnot
    simp only [survInRow, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      Bool.not_eq_false] at hnot
    by_cases hcx : inCyl c x = true
    · rw [if_pos hcx]
      exact cyl_zero_of_isZeroCyl hrep (hnot hcx)
    · rw [if_neg hcx]

lemma no_nat_decomp_hTable :
    ¬ ∃ coeff : Fin 64 → ℕ,
      ∀ x : Fin 64, ∑ c : Fin 64, (if inCyl c x = true then coeff c else 0) = hTable x := by
  rintro ⟨coeff, hrep⟩
  have h6 : coeff 13 + coeff 14 + coeff 45 + coeff 46 = 1 := by
    have h := sum_eq_survInRow hrep 6
    have hs : survInRow 6 = {13, 14, 45, 46} := by decide
    have hv : hTable 6 = 1 := by decide
    rw [hs, hv] at h; simpa [add_assoc, add_comm, add_left_comm] using h
  have h7 : coeff 3 + coeff 13 + coeff 45 = 1 := by
    have h := sum_eq_survInRow hrep 7
    have hs : survInRow 7 = {3, 13, 45} := by decide
    have hv : hTable 7 = 1 := by decide
    rw [hs, hv] at h; simpa [add_assoc, add_comm, add_left_comm] using h
  have h20 : coeff 14 + coeff 60 = 1 := by
    have h := sum_eq_survInRow hrep 20
    have hs : survInRow 20 = {14, 60} := by decide
    have hv : hTable 20 = 1 := by decide
    rw [hs, hv] at h; simpa [add_assoc, add_comm, add_left_comm] using h
  have h21 : coeff 3 + coeff 60 + coeff 63 = 1 := by
    have h := sum_eq_survInRow hrep 21
    have hs : survInRow 21 = {3, 60, 63} := by decide
    have hv : hTable 21 = 1 := by decide
    rw [hs, hv] at h; simpa [add_assoc, add_comm, add_left_comm] using h
  have h22 : coeff 13 + coeff 14 + coeff 49 = 1 := by
    have h := sum_eq_survInRow hrep 22
    have hs : survInRow 22 = {13, 14, 49} := by decide
    have hv : hTable 22 = 1 := by decide
    rw [hs, hv] at h; simpa [add_assoc, add_comm, add_left_comm] using h
  have h26 : coeff 5 + coeff 57 = 1 := by
    have h := sum_eq_survInRow hrep 26
    have hs : survInRow 26 = {5, 57} := by decide
    have hv : hTable 26 = 1 := by decide
    rw [hs, hv] at h; simpa [add_assoc, add_comm, add_left_comm] using h
  have h29 : coeff 55 + coeff 60 + coeff 63 = 1 := by
    have h := sum_eq_survInRow hrep 29
    have hs : survInRow 29 = {55, 60, 63} := by decide
    have hv : hTable 29 = 1 := by decide
    rw [hs, hv] at h; simpa [add_assoc, add_comm, add_left_comm] using h
  have h30 : coeff 5 + coeff 13 + coeff 14 = 1 := by
    have h := sum_eq_survInRow hrep 30
    have hs : survInRow 30 = {5, 13, 14} := by decide
    have hv : hTable 30 = 1 := by decide
    rw [hs, hv] at h; simpa [add_assoc, add_comm, add_left_comm] using h
  have h52 : coeff 18 + coeff 28 + coeff 60 = 1 := by
    have h := sum_eq_survInRow hrep 52
    have hs : survInRow 52 = {18, 28, 60} := by decide
    have hv : hTable 52 = 1 := by decide
    rw [hs, hv] at h; simpa [add_assoc, add_comm, add_left_comm] using h
  have h54 : coeff 18 + coeff 49 = 1 := by
    have h := sum_eq_survInRow hrep 54
    have hs : survInRow 54 = {18, 49} := by decide
    have hv : hTable 54 = 1 := by decide
    rw [hs, hv] at h; simpa [add_assoc, add_comm, add_left_comm] using h
  have h59 : coeff 55 + coeff 57 = 1 := by
    have h := sum_eq_survInRow hrep 59
    have hs : survInRow 59 = {55, 57} := by decide
    have hv : hTable 59 = 1 := by decide
    rw [hs, hv] at h; simpa [add_assoc, add_comm, add_left_comm] using h
  omega

/-! ## Section 2: Extension to `b ≥ 3` gaps -/

def boolVal (x : Bool) : ℕ := if x then 1 else 0

lemma proj3_bits_roundtrip (x : Fin 64) :
    32 * boolVal (bitA x 0) + 16 * boolVal (bitB x 0) +
    8 * boolVal (bitA x 1) + 4 * boolVal (bitB x 1) +
    2 * boolVal (bitA x 2) + boolVal (bitB x 2) = x.val := by
  revert x; decide

lemma bitA_pack (a0 b0 a1 b1 a2 b2 : Bool) (g : Fin 3) :
    bitA ⟨32 * boolVal a0 + 16 * boolVal b0 + 8 * boolVal a1 + 4 * boolVal b1 +
      2 * boolVal a2 + boolVal b2, by
      cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide⟩ g =
    match g.val with | 0 => a0 | 1 => a1 | _ => a2 := by
  revert a0 b0 a1 b1 a2 b2 g; decide

lemma bitB_pack (a0 b0 a1 b1 a2 b2 : Bool) (g : Fin 3) :
    bitB ⟨32 * boolVal a0 + 16 * boolVal b0 + 8 * boolVal a1 + 4 * boolVal b1 +
      2 * boolVal a2 + boolVal b2, by
      cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide⟩ g =
    match g.val with | 0 => b0 | 1 => b1 | _ => b2 := by
  revert a0 b0 a1 b1 a2 b2 g; decide

lemma cylDigit_pack (d0 d1 d2 : Fin 4) (g : Fin 3) :
    cylDigit ⟨16 * d0.val + 4 * d1.val + d2.val, by omega⟩ g =
    match g.val with | 0 => d0 | 1 => d1 | _ => d2 := by
  revert d0 d1 d2 g; decide

def proj3 {b : ℕ} (hb : 3 ≤ b) (α : Fin b → Bool × Bool) : Fin 64 :=
  ⟨32 * boolVal (α ⟨0, by omega⟩).1 + 16 * boolVal (α ⟨0, by omega⟩).2 +
   8 * boolVal (α ⟨1, by omega⟩).1 + 4 * boolVal (α ⟨1, by omega⟩).2 +
   2 * boolVal (α ⟨2, by omega⟩).1 + boolVal (α ⟨2, by omega⟩).2, by
    have h01 : boolVal (α ⟨0, by omega⟩).1 ≤ 1 := by cases (α ⟨0, by omega⟩).1 <;> decide
    have h02 : boolVal (α ⟨0, by omega⟩).2 ≤ 1 := by cases (α ⟨0, by omega⟩).2 <;> decide
    have h11 : boolVal (α ⟨1, by omega⟩).1 ≤ 1 := by cases (α ⟨1, by omega⟩).1 <;> decide
    have h12 : boolVal (α ⟨1, by omega⟩).2 ≤ 1 := by cases (α ⟨1, by omega⟩).2 <;> decide
    have h21 : boolVal (α ⟨2, by omega⟩).1 ≤ 1 := by cases (α ⟨2, by omega⟩).1 <;> decide
    have h22 : boolVal (α ⟨2, by omega⟩).2 ≤ 1 := by cases (α ⟨2, by omega⟩).2 <;> decide
    omega⟩

def lift3 {b : ℕ} (x : Fin 64) : Fin b → Bool × Bool :=
  fun i => if h : i.val < 3 then (bitA x ⟨i.val, h⟩, bitB x ⟨i.val, h⟩) else (false, false)

lemma proj3_lift3 {b : ℕ} (hb : 3 ≤ b) (x : Fin 64) : proj3 hb (lift3 x) = x := by
  ext
  simp only [proj3, lift3, show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega,
    show (2 : ℕ) < 3 by omega, dite_true]
  exact proj3_bits_roundtrip x

lemma bitA_proj3 {b : ℕ} (hb : 3 ≤ b) (α : Fin b → Bool × Bool) (g : Fin 3) :
    bitA (proj3 hb α) g = (α ⟨g.val, by omega⟩).1 := by
  have h := bitA_pack (α ⟨0, by omega⟩).1 (α ⟨0, by omega⟩).2
    (α ⟨1, by omega⟩).1 (α ⟨1, by omega⟩).2 (α ⟨2, by omega⟩).1 (α ⟨2, by omega⟩).2 g
  fin_cases g <;> simpa [proj3] using h

lemma bitB_proj3 {b : ℕ} (hb : 3 ≤ b) (α : Fin b → Bool × Bool) (g : Fin 3) :
    bitB (proj3 hb α) g = (α ⟨g.val, by omega⟩).2 := by
  have h := bitB_pack (α ⟨0, by omega⟩).1 (α ⟨0, by omega⟩).2
    (α ⟨1, by omega⟩).1 (α ⟨1, by omega⟩).2 (α ⟨2, by omega⟩).1 (α ⟨2, by omega⟩).2 g
  fin_cases g <;> simpa [proj3] using h

def hbTable {b : ℕ} (hb : 3 ≤ b) (α : Fin b → Bool × Bool) : ℕ :=
  if ∀ i : Fin b, 3 ≤ i.val → (α i).1 = false then hTable (proj3 hb α) else 0

def inCylB {b : ℕ} (c : Fin b → Fin 4) (α : Fin b → Bool × Bool) : Prop :=
  ∀ i : Fin b, litHolds (c i) (α i).1 (α i).2 = true

def extCyl {b : ℕ} (c₀ : Fin 64) : Fin b → Fin 4 :=
  fun i => if h : i.val < 3 then cylDigit c₀ ⟨i.val, h⟩ else 0

lemma inCylB_extCyl_iff {b : ℕ} (hb : 3 ≤ b) (c₀ : Fin 64) (α : Fin b → Bool × Bool) :
    inCylB (extCyl c₀) α ↔
      (inCyl c₀ (proj3 hb α) = true ∧ ∀ i : Fin b, 3 ≤ i.val → (α i).1 = false) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simp only [inCyl, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have h0 := h ⟨0, by omega⟩
        simpa [extCyl, bitA_proj3, bitB_proj3] using h0
      · have h1 := h ⟨1, by omega⟩
        simpa [extCyl, bitA_proj3, bitB_proj3] using h1
      · have h2 := h ⟨2, by omega⟩
        simpa [extCyl, bitA_proj3, bitB_proj3] using h2
    · intro i hi
      have h' := h i
      simp only [extCyl, show ¬ i.val < 3 by omega, dite_false, litHolds, Fin.val_zero,
        Bool.not_eq_true'] at h'
      exact h'
  · rintro ⟨hin, htail⟩ i
    by_cases hi : i.val < 3
    · simp only [inCyl, Bool.and_eq_true] at hin
      simp only [extCyl, hi, dite_true]
      have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have hg : (⟨i.val, hi⟩ : Fin 3) = 0 := Fin.ext h0
        have hi' : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hg, hi']; simpa [bitA_proj3, bitB_proj3] using hin.1.1
      · have hg : (⟨i.val, hi⟩ : Fin 3) = 1 := Fin.ext h1
        have hi' : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hg, hi']; simpa [bitA_proj3, bitB_proj3] using hin.1.2
      · have hg : (⟨i.val, hi⟩ : Fin 3) = 2 := Fin.ext h2
        have hi' : i = ⟨2, by omega⟩ := Fin.ext h2
        rw [hg, hi']; simpa [bitA_proj3, bitB_proj3] using hin.2
    · simp only [extCyl, hi, dite_false, litHolds, Fin.val_zero, Bool.not_eq_true']
      exact htail i (by omega)

lemma two_mul_hbTable {b : ℕ} (hb : 3 ≤ b) (α : Fin b → Bool × Bool) :
    (C16.map fun c₀ => if inCylB (extCyl c₀) α then 1 else 0).sum = 2 * hbTable hb α := by
  have hmap : (C16.map fun c₀ => if inCylB (extCyl c₀) α then 1 else 0).sum =
      (C16.filter fun c₀ => decide (inCylB (extCyl c₀) α)).length := by
    induction C16 with
    | nil => simp
    | cons a t ih =>
      by_cases h : inCylB (extCyl a) α
      · simp [h, ih, Nat.add_comm]
      · simp [h, ih]
  rw [hmap]
  unfold hbTable
  by_cases htail : ∀ i : Fin b, 3 ≤ i.val → (α i).1 = false
  · rw [if_pos htail, ← h2_eq_two_mul_hTable]
    unfold h2
    congr 1
    refine List.filter_congr fun c₀ _ => ?_
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, inCylB_extCyl_iff hb, and_iff_left htail])
  · rw [if_neg htail, mul_zero]
    have hempty : C16.filter (fun c₀ => decide (inCylB (extCyl c₀) α)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c₀ _
      rw [decide_eq_true_eq, inCylB_extCyl_iff hb]
      rintro ⟨_, ht⟩; exact htail ht
    rw [hempty]; rfl

def projCyl3 {b : ℕ} (hb : 3 ≤ b) (c : Fin b → Fin 4) : Fin 64 :=
  ⟨16 * (c ⟨0, by omega⟩).val + 4 * (c ⟨1, by omega⟩).val + (c ⟨2, by omega⟩).val, by
    have := (c ⟨0, by omega⟩).isLt
    have := (c ⟨1, by omega⟩).isLt
    have := (c ⟨2, by omega⟩).isLt
    omega⟩

lemma inCylB_lift3_iff {b : ℕ} (hb : 3 ≤ b) (c : Fin b → Fin 4) (x : Fin 64) :
    inCylB c (lift3 x) ↔
      (inCyl (projCyl3 hb c) x = true ∧ ∀ i : Fin b, 3 ≤ i.val → litHolds (c i) false false = true) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simp only [inCyl, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have h0 := h ⟨0, by omega⟩
        simp only [lift3, show (0 : ℕ) < 3 by omega, dite_true] at h0
        simpa [projCyl3, cylDigit_pack] using h0
      · have h1 := h ⟨1, by omega⟩
        simp only [lift3, show (1 : ℕ) < 3 by omega, dite_true] at h1
        simpa [projCyl3, cylDigit_pack] using h1
      · have h2 := h ⟨2, by omega⟩
        simp only [lift3, show (2 : ℕ) < 3 by omega, dite_true] at h2
        simpa [projCyl3, cylDigit_pack] using h2
    · intro i hi
      have h' := h i
      simpa [lift3, show ¬ i.val < 3 by omega] using h'
  · rintro ⟨hin, htail⟩ i
    by_cases hi : i.val < 3
    · simp only [inCyl, Bool.and_eq_true] at hin
      simp only [lift3, hi, dite_true]
      have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have hg : (⟨i.val, hi⟩ : Fin 3) = 0 := Fin.ext h0
        have hi' : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hg, hi']; simpa [projCyl3, cylDigit_pack] using hin.1.1
      · have hg : (⟨i.val, hi⟩ : Fin 3) = 1 := Fin.ext h1
        have hi' : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hg, hi']; simpa [projCyl3, cylDigit_pack] using hin.1.2
      · have hg : (⟨i.val, hi⟩ : Fin 3) = 2 := Fin.ext h2
        have hi' : i = ⟨2, by omega⟩ := Fin.ext h2
        rw [hg, hi']; simpa [projCyl3, cylDigit_pack] using hin.2
    · simp only [lift3, hi, dite_false]
      exact htail i (by omega)

lemma no_nat_decomp_hbTable {b : ℕ} (hb : 3 ≤ b) :
    ¬ ∃ coeffB : (Fin b → Fin 4) → ℕ,
      ∀ α : Fin b → Bool × Bool,
        ∑ c : Fin b → Fin 4, (if inCylB c α then coeffB c else 0) = hbTable hb α := by
  rintro ⟨coeffB, hrep⟩
  apply no_nat_decomp_hTable
  let tailOK (c : Fin b → Fin 4) : Prop := ∀ i : Fin b, 3 ≤ i.val → litHolds (c i) false false = true
  let coeff0 (c₀ : Fin 64) : ℕ :=
    ∑ c ∈ Finset.univ.filter (fun c : Fin b → Fin 4 => projCyl3 hb c = c₀ ∧ tailOK c), coeffB c
  refine ⟨coeff0, fun x => ?_⟩
  have h1 := hrep (lift3 x)
  have htail_lift : ∀ i : Fin b, 3 ≤ i.val → (lift3 (b := b) x i).1 = false := by
    intro i hi; simp [lift3, show ¬ i.val < 3 by omega]
  have hhb : hbTable hb (lift3 x) = hTable x := by
    unfold hbTable; rw [if_pos htail_lift, proj3_lift3]
  rw [hhb] at h1
  rw [← h1]
  have hpart : ∑ c : Fin b → Fin 4, (if inCylB c (lift3 x) then coeffB c else 0) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin b → Fin 4 => inCyl (projCyl3 hb c) x = true ∧ tailOK c),
        coeffB c := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : inCylB c (lift3 x)
    · rw [if_pos h, if_pos ((inCylB_lift3_iff hb c x).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((inCylB_lift3_iff hb c x).mpr h'))]
  rw [hpart]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := projCyl3 hb) (t := (Finset.univ : Finset (Fin 64)))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  dsimp only [coeff0]
  by_cases hcx : inCyl c₀ x = true
  · rw [if_pos hcx]
    congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, ht⟩, rfl⟩; exact ⟨rfl, ht⟩
    · rintro ⟨rfl, ht⟩; exact ⟨⟨hcx, ht⟩, rfl⟩
  · rw [if_neg hcx]
    refine Finset.sum_eq_zero fun c hc => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨⟨h1, _⟩, rfl⟩
    exact absurd h1 hcx

/-! ## Section 3: Order standardization, permutation lifting, and pattern-mean combinatorics -/

lemma strictMono_val_ge {k n : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) (i : Fin k) :
    i.val ≤ (f i).val := by
  have h : ∀ m (hm : m < k), m ≤ (f ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 : (f ⟨m, by omega⟩).val < (f ⟨m + 1, hm⟩).val := hf (Fin.mk_lt_mk.mpr (by omega))
      omega
  exact h i.val i.isLt

lemma strictMono_eq_of_image_eq {k m : ℕ} {u₁ u₂ : Fin k → Fin m}
    (h1 : StrictMono u₁) (h2 : StrictMono u₂)
    (himg : Finset.univ.image u₁ = Finset.univ.image u₂) : u₁ = u₂ := by
  have hcard : ∀ (u : Fin k → Fin m), StrictMono u → ∀ r : Fin k,
      ((Finset.univ.image u).filter fun y => y < u r).card = r.val := by
    intro u hu r
    have hbij : ((Finset.univ.image u).filter fun y => y < u r).card = (Finset.range r.val).card := by
      symm
      refine Finset.card_bij (fun t ht => u ⟨t, lt_trans (Finset.mem_range.mp ht) r.isLt⟩) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hu (Fin.mk_lt_mk.mpr (Finset.mem_range.mp ht))⟩
      · intro t₁ _ t₂ _ heq
        exact congrArg Fin.val (hu.injective heq)
      · intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy.1
        exact ⟨s.val, Finset.mem_range.mpr (hu.lt_iff_lt.mp hy.2), rfl⟩
    rw [hbij, Finset.card_range]
  funext r
  have hmem : u₁ r ∈ Finset.univ.image u₂ := by
    rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
  have hrs : r.val = s.val := by
    rw [← hcard u₁ h1 r, ← hcard u₂ h2 s, himg, hs]
  rw [← hs, Fin.ext hrs]

lemma strictMono_perm_eq_id {k : ℕ} (σ : Perm k) (h : StrictMono σ) : σ = 1 := by
  ext i
  change (σ i).val = i.val
  have hge : i.val ≤ (σ i).val := strictMono_val_ge h i
  have hinv : StrictMono σ.symm := by
    intro a b hab
    by_contra hnot
    push Not at hnot
    have := h.monotone hnot
    simp only [Equiv.apply_symm_apply] at this
    exact not_lt_of_ge this hab
  have hle : (σ i).val ≤ i.val := by
    have := strictMono_val_ge hinv (σ i)
    simpa using this
  exact Nat.le_antisymm hle hge

noncomputable def rankFun {k n : ℕ} (g : Fin k → Fin n) (i : Fin k) : Fin k :=
  ⟨(Finset.univ.filter fun j : Fin k => g j < g i).card, by
    have hss : Finset.univ.filter (fun j : Fin k => g j < g i) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hmem : i ∈ Finset.univ.filter (fun j : Fin k => g j < g i) := by
        rw [heq]; exact Finset.mem_univ i
      simp at hmem
    simpa using Finset.card_lt_card hss⟩

lemma rankFun_lt_iff {k n : ℕ} {g : Fin k → Fin n} (hg : Function.Injective g) (i j : Fin k) :
    rankFun g i < rankFun g j ↔ g i < g j := by
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with heq | hgt
    · rw [hg heq] at hlt; exact lt_irrefl _ hlt
    · have hsub : Finset.univ.filter (fun x : Fin k => g x < g j) ⊆
          Finset.univ.filter (fun x : Fin k => g x < g i) := by
        intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact lt_trans hx hgt
      have hcard := Finset.card_le_card hsub
      exact not_lt_of_ge hcard hlt
  · intro hgt
    have hss : Finset.univ.filter (fun x : Fin k => g x < g i) ⊂
        Finset.univ.filter (fun x : Fin k => g x < g j) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, by simp [hgt], by simp⟩
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact lt_trans hx hgt
    exact Finset.card_lt_card hss

noncomputable def stdPerm {k n : ℕ} (g : Fin k → Fin n) (hg : Function.Injective g) : Perm k :=
  Equiv.ofBijective (rankFun g) (Finite.injective_iff_bijective.mp fun i j hij => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hg h)) with h | h
    · exact ne_of_lt ((rankFun_lt_iff hg i j).mpr h) hij
    · exact ne_of_gt ((rankFun_lt_iff hg j i).mpr h) hij)

lemma stdPerm_lt_iff {k n : ℕ} {g : Fin k → Fin n} (hg : Function.Injective g) (i j : Fin k) :
    stdPerm g hg i < stdPerm g hg j ↔ g i < g j :=
  rankFun_lt_iff hg i j

lemma stdPerm_unique {k n : ℕ} {g : Fin k → Fin n} (hg : Function.Injective g) (q : Perm k)
    (hq : ∀ i j : Fin k, q i < q j ↔ g i < g j) : q = stdPerm g hg := by
  have hsm : StrictMono (q * (stdPerm g hg)⁻¹) := by
    intro a b hab
    change q ((stdPerm g hg).symm a) < q ((stdPerm g hg).symm b)
    rw [hq, ← stdPerm_lt_iff hg]
    simpa using hab
  have h1 := strictMono_perm_eq_id (q * (stdPerm g hg)⁻¹) hsm
  calc q = q * (stdPerm g hg)⁻¹ * stdPerm g hg := by simp
    _ = 1 * stdPerm g hg := by rw [h1]
    _ = stdPerm g hg := one_mul _

noncomputable def liftPerm {k n : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) (τ : Perm k) :
    Perm n where
  toFun y := if h : ∃ i : Fin k, f i = y then f (τ h.choose) else y
  invFun y := if h : ∃ i : Fin k, f i = y then f (τ.symm h.choose) else y
  left_inv y := by
    by_cases h : ∃ i : Fin k, f i = y
    · simp only [h, dif_pos]
      have h2 : ∃ j : Fin k, f j = f (τ h.choose) := ⟨τ h.choose, rfl⟩
      simp only [h2, dif_pos]
      rw [hf h2.choose_spec, Equiv.symm_apply_apply, h.choose_spec]
    · dsimp only; rw [dif_neg h, dif_neg h]
  right_inv y := by
    by_cases h : ∃ i : Fin k, f i = y
    · simp only [h, dif_pos]
      have h2 : ∃ j : Fin k, f j = f (τ.symm h.choose) := ⟨τ.symm h.choose, rfl⟩
      simp only [h2, dif_pos]
      rw [hf h2.choose_spec, Equiv.apply_symm_apply, h.choose_spec]
    · dsimp only; rw [dif_neg h, dif_neg h]

lemma liftPerm_apply {k n : ℕ} {f : Fin k → Fin n} (hf : Function.Injective f) (τ : Perm k)
    (i : Fin k) : liftPerm f hf τ (f i) = f (τ i) := by
  dsimp [liftPerm]
  have h : ∃ j : Fin k, f j = f i := ⟨i, rfl⟩
  rw [dif_pos h, hf h.choose_spec]

lemma liftPerm_apply_of_not_mem {k n : ℕ} {f : Fin k → Fin n} (hf : Function.Injective f) (τ : Perm k)
    {x : Fin n} (hx : ¬ ∃ i : Fin k, f i = x) : liftPerm f hf τ x = x := by
  change (if h : ∃ i : Fin k, f i = x then f (τ h.choose) else x) = x
  exact dif_neg hx

lemma card_perm_matching_order {k n : ℕ} (q : Perm k) {f : Fin k → Fin n}
    (hf : Function.Injective f) :
    k.factorial * (Finset.univ.filter fun w : Perm n => ∀ i j : Fin k, q i < q j ↔ w (f i) < w (f j)).card =
      n.factorial := by
  let S (r : Perm k) : Finset (Perm n) :=
    Finset.univ.filter fun w : Perm n => stdPerm (fun i => w (f i)) (w.injective.comp hf) = r
  have hSq : S q = Finset.univ.filter fun w : Perm n => ∀ i j : Fin k, q i < q j ↔ w (f i) < w (f j) := by
    ext w
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl i j; exact stdPerm_lt_iff (g := fun i => w (f i)) (w.injective.comp hf) i j
    · intro h; exact (stdPerm_unique (g := fun i => w (f i)) (w.injective.comp hf) q h).symm
  have hcard_eq : ∀ r : Perm k, (S r).card = (S q).card := by
    intro r
    refine Finset.card_bij (fun w _ => w * liftPerm f hf (r.symm * q)) ?_ ?_ ?_
    · intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      symm
      apply stdPerm_unique
      intro i j
      simp only [Equiv.Perm.mul_apply, liftPerm_apply hf]
      rw [← stdPerm_lt_iff (g := fun x => w (f x)) (w.injective.comp hf), hw]
      simp
    · intro w₁ _ w₂ _ h
      exact mul_right_cancel h
    · intro w hw
      refine ⟨w * liftPerm f hf (q.symm * r), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        symm
        apply stdPerm_unique
        intro i j
        simp only [Equiv.Perm.mul_apply, liftPerm_apply hf]
        rw [← stdPerm_lt_iff (g := fun x => w (f x)) (w.injective.comp hf), hw]
        simp
      · ext x
        simp only [Equiv.Perm.mul_apply]
        congr 1
        by_cases hx : ∃ i : Fin k, f i = x
        · obtain ⟨i, rfl⟩ := hx
          rw [liftPerm_apply hf, liftPerm_apply hf]
          simp
        · rw [liftPerm_apply_of_not_mem hf _ hx, liftPerm_apply_of_not_mem hf _ hx]
  have hpart : ∑ r : Perm k, (S r).card = Fintype.card (Perm n) := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Perm k)) : Set (Perm k)) S := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w h1 h2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    have hunion : Finset.univ.biUnion S = Finset.univ := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨stdPerm (fun i => w (f i)) (w.injective.comp hf), by simp [S]⟩
    rw [hunion, Finset.card_univ]
  simp_rw [hcard_eq] at hpart
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin, hSq] at hpart
  exact hpart

/-- Valid position embeddings for adjacency mask `a : Finset (Fin d)`. -/
def ValidPos {d n : ℕ} (a : Finset (Fin d)) (f : Fin d → Fin n) : Prop :=
  StrictMono f ∧ ∀ i ∈ a, ∀ j : Fin d, j.val = i.val + 1 → (f j).val = (f i).val + 1

def shiftAdj {d : ℕ} (a : Finset (Fin d)) (i : Fin d) : ℕ :=
  (a.filter fun p => p.val < i.val).card

lemma shiftAdj_le {d : ℕ} (a : Finset (Fin d)) (i : Fin d) : shiftAdj a i ≤ i.val := by
  have hsub : a.filter (fun p => p.val < i.val) ⊆ Finset.univ.filter (fun p : Fin d => p.val < i.val) :=
    fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
  have hcard : (Finset.univ.filter fun p : Fin d => p.val < i.val).card = i.val := by
    have hbij : (Finset.univ.filter fun p : Fin d => p.val < i.val).card = (Finset.range i.val).card := by
      refine Finset.card_bij (fun p _ => p.val) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_range.mpr hp
      · intro p₁ _ p₂ _ h; exact Fin.ext h
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨⟨m, lt_trans hm i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)

lemma shiftAdj_step {d : ℕ} (a : Finset (Fin d)) (p q : Fin d) (hpq : q.val = p.val + 1) :
    shiftAdj a q = shiftAdj a p + if p ∈ a then 1 else 0 := by
  unfold shiftAdj
  by_cases hp : p ∈ a
  · rw [if_pos hp]
    have heq : a.filter (fun x => x.val < q.val) = insert p (a.filter fun x => x.val < p.val) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨hxa, hlt⟩
        by_cases hxp : x.val = p.val
        · exact Or.inl (Fin.ext hxp)
        · exact Or.inr ⟨hxa, by omega⟩
      · rintro (rfl | ⟨hxa, hlt⟩)
        · exact ⟨hp, by omega⟩
        · exact ⟨hxa, by omega⟩
    rw [heq, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg hp, add_zero]
    congr 1; ext x; simp only [Finset.mem_filter]
    constructor
    · intro ⟨hxa, hlt⟩
      refine ⟨hxa, ?_⟩
      by_contra hge
      have : x = p := Fin.ext (by omega)
      exact hp (this ▸ hxa)
    · intro ⟨hxa, hlt⟩; exact ⟨hxa, by omega⟩

lemma shiftAdj_last {d : ℕ} (hd : 0 < d) (a : Finset (Fin d))
    (hlast : ∀ p ∈ a, p.val + 1 < d) :
    shiftAdj a ⟨d - 1, by omega⟩ = a.card := by
  unfold shiftAdj
  congr 1; ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hp; have := hlast p hp; omega

lemma card_validPos {d n : ℕ} (hd : 0 < d) (hdn : d ≤ n) (a : Finset (Fin d))
    (hlast : ∀ p ∈ a, p.val + 1 < d) :
    (Finset.univ.filter (ValidPos (n := n) a)).card = Nat.choose (n - a.card) (d - a.card) := by
  have ha_le_d : a.card ≤ d - 1 := by
    have hsub : a ⊆ Finset.univ.filter (fun p : Fin d => p.val < d - 1) := by
      intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hlast p hp; omega
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.univ.filter fun p : Fin d => p.val < d - 1).card = d - 1 := by
      refine (Finset.card_bij (fun p _ => p.val)
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
        (Finset.card_range _)
    omega
  set k := d - a.card
  set m := n - a.card
  have hk_pos : 0 < k := by omega
  have hkm : k ≤ m := by omega
  have hshift_le_card : ∀ i : Fin d, shiftAdj a i ≤ a.card :=
    fun i => Finset.card_le_card (Finset.filter_subset _ _)
  let blk (i : Fin d) : ℕ := i.val - shiftAdj a i
  have hblk_step : ∀ (p q : Fin d), q.val = p.val + 1 →
      blk q = blk p + if p ∈ a then 0 else 1 := by
    intro p q hpq
    have h1 := shiftAdj_step a p q hpq
    have h2 := shiftAdj_le a p
    have h3 := shiftAdj_le a q
    dsimp [blk]; split_ifs at h1 ⊢ <;> omega
  have hblk_mono : ∀ i j : Fin d, i ≤ j → blk i ≤ blk j := by
    intro i j hij
    have : ∀ t : ℕ, ∀ x y : Fin d, y.val = x.val + t → blk x ≤ blk y := by
      intro t
      induction t with
      | zero => intro x y h; rw [Fin.ext h]
      | succ t ih =>
        intro x y h
        let z : Fin d := ⟨x.val + t, by omega⟩
        have h1 := ih x z rfl
        have h2 := hblk_step z y (by simp only [z]; omega)
        omega
    exact this (j.val - i.val) i j (by omega)
  have hblk_lt : ∀ i : Fin d, blk i < k := by
    intro i
    have h1 := hblk_mono i ⟨d - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    have h2 : blk ⟨d - 1, by omega⟩ = d - 1 - a.card := by
      dsimp [blk]; rw [shiftAdj_last hd a hlast]
    omega
  have hblk_surj : ∀ r < k, ∃ i : Fin d, blk i = r := by
    intro r hr
    have hex : ∀ t (ht : t < d), ∀ r ≤ blk ⟨t, ht⟩, ∃ j : Fin d, blk j = r := by
      intro t
      induction t with
      | zero =>
        intro ht r hr0
        have h0 : blk ⟨0, ht⟩ = 0 := by dsimp [blk, shiftAdj]; simp
        exact ⟨⟨0, ht⟩, by omega⟩
      | succ t ih =>
        intro ht r hr1
        have hs := hblk_step ⟨t, by omega⟩ ⟨t + 1, ht⟩ rfl
        by_cases hle : r ≤ blk ⟨t, by omega⟩
        · exact ih (by omega) r hle
        · exact ⟨⟨t + 1, ht⟩, by split_ifs at hs <;> omega⟩
    have hlast_blk : blk ⟨d - 1, by omega⟩ = k - 1 := by
      dsimp [blk]; rw [shiftAdj_last hd a hlast]; omega
    exact hex (d - 1) (by omega) r (by omega)
  rw [show Nat.choose m k = ((Finset.univ : Finset (Fin m)).powersetCard k).card by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  have hphi_lt : ∀ (f : Fin d → Fin n), ValidPos a f → ∀ i : Fin d, (f i).val - shiftAdj a i < m := by
    intro f hf i
    have hmono : ∀ (p q : Fin d), q.val = p.val + 1 →
        (f p).val - shiftAdj a p ≤ (f q).val - shiftAdj a q := by
      intro p q hpq
      have h1 := shiftAdj_step a p q hpq
      have h2 := shiftAdj_le a p
      have h3 := shiftAdj_le a q
      have hfp : p.val ≤ (f p).val := strictMono_val_ge hf.1 p
      have hfq : q.val ≤ (f q).val := strictMono_val_ge hf.1 q
      have hlt : (f p).val < (f q).val := hf.1 (Fin.mk_lt_mk.mpr (by omega))
      by_cases hp : p ∈ a
      · have heq := hf.2 p hp q hpq
        rw [if_pos hp] at h1; omega
      · rw [if_neg hp] at h1; omega
    have hstep_le : ∀ t : ℕ, ∀ x y : Fin d, y.val = x.val + t →
        (f x).val - shiftAdj a x ≤ (f y).val - shiftAdj a y := by
      intro t
      induction t with
      | zero => intro x y h; rw [Fin.ext h]
      | succ t ih =>
        intro x y h
        let z : Fin d := ⟨x.val + t, by omega⟩
        exact le_trans (ih x z rfl) (hmono z y (by simp only [z]; omega))
    have hle := hstep_le (d - 1 - i.val) i ⟨d - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)
    rw [shiftAdj_last hd a hlast] at hle
    have hfn := (f ⟨d - 1, by omega⟩).isLt
    omega
  have hphi_eq_of_blk : ∀ (f : Fin d → Fin n), ValidPos a f →
      ∀ i j : Fin d,
        (blk i = blk j → (f i).val - shiftAdj a i = (f j).val - shiftAdj a j) ∧
        (blk i < blk j → (f i).val - shiftAdj a i < (f j).val - shiftAdj a j) := by
    intro f hf
    have hstep : ∀ (p q : Fin d), q.val = p.val + 1 →
        (p ∈ a → (f q).val - shiftAdj a q = (f p).val - shiftAdj a p) ∧
        (p ∉ a → (f p).val - shiftAdj a p < (f q).val - shiftAdj a q) := by
      intro p q hpq
      have h1 := shiftAdj_step a p q hpq
      have h2 := shiftAdj_le a p
      have h3 := shiftAdj_le a q
      have hfp : p.val ≤ (f p).val := strictMono_val_ge hf.1 p
      have hfq : q.val ≤ (f q).val := strictMono_val_ge hf.1 q
      have hlt : (f p).val < (f q).val := hf.1 (Fin.mk_lt_mk.mpr (by omega))
      constructor
      · intro hp; have heq := hf.2 p hp q hpq; rw [if_pos hp] at h1; omega
      · intro hp; rw [if_neg hp] at h1; omega
    have hchain : ∀ t : ℕ, ∀ x y : Fin d, y.val = x.val + t →
        (blk x = blk y → (f x).val - shiftAdj a x = (f y).val - shiftAdj a y) ∧
        (blk x < blk y → (f x).val - shiftAdj a x < (f y).val - shiftAdj a y) := by
      intro t
      induction t with
      | zero => intro x y h; rw [Fin.ext h]; exact ⟨fun _ => rfl, fun hlt => absurd hlt (lt_irrefl _)⟩
      | succ t ih =>
        intro x y h
        let z : Fin d := ⟨x.val + t, by omega⟩
        have hxz := ih x z rfl
        have hzy := hstep z y (by simp only [z]; omega)
        have hbz := hblk_step z y (by simp only [z]; omega)
        have hbxz := hblk_mono x z (Fin.le_def.mpr (Nat.le_add_right x.val t))
        constructor
        · intro hbe
          by_cases hz : z ∈ a
          · rw [if_pos hz] at hbz
            rw [hzy.1 hz, hxz.1 (by omega)]
          · rw [if_neg hz] at hbz; omega
        · intro hbl
          by_cases hz : z ∈ a
          · rw [if_pos hz] at hbz
            rw [hzy.1 hz]; exact hxz.2 (by omega)
          · rw [if_neg hz] at hbz
            rcases eq_or_lt_of_le hbxz with heq | hlt
            · rw [hxz.1 heq]; exact hzy.2 hz
            · exact lt_trans (hxz.2 hlt) (hzy.2 hz)
    intro i j
    rcases le_total i j with hij | hji
    · exact hchain (j.val - i.val) i j (by omega)
    · have h := hchain (i.val - j.val) j i (by omega)
      constructor
      · intro heq; exact (h.1 heq.symm).symm
      · intro hlt; exact absurd (hblk_mono j i hji) (not_le_of_gt hlt)
  refine Finset.card_bij
    (fun (f : Fin d → Fin n) (hf : f ∈ Finset.univ.filter (ValidPos a)) =>
      Finset.univ.image fun i : Fin d =>
        (⟨(f i).val - shiftAdj a i, hphi_lt f (Finset.mem_filter.mp hf).2 i⟩ : Fin m))
    ?_ ?_ ?_
  · intro f hf
    have hvf : ValidPos a f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hbij : (Finset.univ.image fun i : Fin d =>
        (⟨(f i).val - shiftAdj a i, hphi_lt f hvf i⟩ : Fin m)).card = (Finset.range k).card := by
      symm
      refine Finset.card_bij
        (fun r hr =>
          let i := (hblk_surj r (Finset.mem_range.mp hr)).choose
          (⟨(f i).val - shiftAdj a i, hphi_lt f hvf i⟩ : Fin m))
        ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · intro r₁ hr₁ r₂ hr₂ heq
        have hi₁ := (hblk_surj r₁ (Finset.mem_range.mp hr₁)).choose_spec
        have hi₂ := (hblk_surj r₂ (Finset.mem_range.mp hr₂)).choose_spec
        have hval : (f (hblk_surj r₁ (Finset.mem_range.mp hr₁)).choose).val -
              shiftAdj a (hblk_surj r₁ (Finset.mem_range.mp hr₁)).choose =
            (f (hblk_surj r₂ (Finset.mem_range.mp hr₂)).choose).val -
              shiftAdj a (hblk_surj r₂ (Finset.mem_range.mp hr₂)).choose :=
          congrArg Fin.val heq
        rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
        · exact absurd hval (ne_of_lt ((hphi_eq_of_blk f hvf _ _).2 (by omega)))
        · rfl
        · exact absurd hval.symm (ne_of_lt ((hphi_eq_of_blk f hvf _ _).2 (by omega)))
      · intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        refine ⟨blk i, Finset.mem_range.mpr (hblk_lt i), ?_⟩
        ext
        exact (hphi_eq_of_blk f hvf _ _).1 (hblk_surj (blk i) (hblk_lt i)).choose_spec
    rw [hbij, Finset.card_range]
  · intro f₁ hf₁ f₂ hf₂ heq
    have hv1 := (Finset.mem_filter.mp hf₁).2
    have hv2 := (Finset.mem_filter.mp hf₂).2
    let u1 : Fin k → Fin m := fun r =>
      let i := (hblk_surj r.val r.isLt).choose
      ⟨(f₁ i).val - shiftAdj a i, hphi_lt f₁ hv1 i⟩
    let u2 : Fin k → Fin m := fun r =>
      let i := (hblk_surj r.val r.isLt).choose
      ⟨(f₂ i).val - shiftAdj a i, hphi_lt f₂ hv2 i⟩
    have hu1_sm : StrictMono u1 := fun r₁ r₂ hlt => by
      have h1 := (hblk_surj r₁.val r₁.isLt).choose_spec
      have h2 := (hblk_surj r₂.val r₂.isLt).choose_spec
      exact (hphi_eq_of_blk f₁ hv1 _ _).2 (by omega)
    have hu2_sm : StrictMono u2 := fun r₁ r₂ hlt => by
      have h1 := (hblk_surj r₁.val r₁.isLt).choose_spec
      have h2 := (hblk_surj r₂.val r₂.isLt).choose_spec
      exact (hphi_eq_of_blk f₂ hv2 _ _).2 (by omega)
    have himg1 : Finset.univ.image u1 =
        Finset.univ.image fun i : Fin d => (⟨(f₁ i).val - shiftAdj a i, hphi_lt f₁ hv1 i⟩ : Fin m) := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        refine ⟨⟨blk i, hblk_lt i⟩, ?_⟩
        ext; exact (hphi_eq_of_blk f₁ hv1 _ _).1 (hblk_surj (blk i) (hblk_lt i)).choose_spec
    have himg2 : Finset.univ.image u2 =
        Finset.univ.image fun i : Fin d => (⟨(f₂ i).val - shiftAdj a i, hphi_lt f₂ hv2 i⟩ : Fin m) := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        refine ⟨⟨blk i, hblk_lt i⟩, ?_⟩
        ext; exact (hphi_eq_of_blk f₂ hv2 _ _).1 (hblk_surj (blk i) (hblk_lt i)).choose_spec
    have hu_eq : u1 = u2 := strictMono_eq_of_image_eq hu1_sm hu2_sm (by rw [himg1, himg2, heq])
    funext i
    ext
    have h1 := (hphi_eq_of_blk f₁ hv1 i (hblk_surj (blk i) (hblk_lt i)).choose).1
      (hblk_surj (blk i) (hblk_lt i)).choose_spec.symm
    have h2 := (hphi_eq_of_blk f₂ hv2 i (hblk_surj (blk i) (hblk_lt i)).choose).1
      (hblk_surj (blk i) (hblk_lt i)).choose_spec.symm
    have h3 : (u1 ⟨blk i, hblk_lt i⟩).val = (u2 ⟨blk i, hblk_lt i⟩).val :=
      congrArg (fun fn => (fn ⟨blk i, hblk_lt i⟩).val) hu_eq
    dsimp [u1, u2] at h3
    have h4 := shiftAdj_le a i
    have h5 := strictMono_val_ge hv1.1 i
    have h6 := strictMono_val_ge hv2.1 i
    omega
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    let eS : Fin k ≃o S := S.orderIsoOfFin hS.2
    let fS : Fin d → Fin n := fun i =>
      ⟨(eS ⟨blk i, hblk_lt i⟩).val.val + shiftAdj a i, by
        have h1 := (eS ⟨blk i, hblk_lt i⟩).val.isLt
        have h2 := hshift_le_card i
        omega⟩
    have hfS_step : ∀ p q : Fin d, q.val = p.val + 1 →
        (p ∈ a → (fS q).val = (fS p).val + 1) ∧ (fS p).val < (fS q).val := by
      intro p q hpq
      have h1 := shiftAdj_step a p q hpq
      have h2 := hblk_step p q hpq
      constructor
      · intro hp
        rw [if_pos hp] at h1 h2
        have hb_eq : (⟨blk q, hblk_lt q⟩ : Fin k) = ⟨blk p, hblk_lt p⟩ := Fin.ext (by omega)
        dsimp [fS]; rw [hb_eq, h1]; omega
      · by_cases hp : p ∈ a
        · rw [if_pos hp] at h1 h2
          have hb_eq : (⟨blk q, hblk_lt q⟩ : Fin k) = ⟨blk p, hblk_lt p⟩ := Fin.ext (by omega)
          dsimp [fS]; rw [hb_eq, h1]; omega
        · rw [if_neg hp] at h1 h2
          have hb_lt : (⟨blk p, hblk_lt p⟩ : Fin k) < ⟨blk q, hblk_lt q⟩ :=
            Fin.mk_lt_mk.mpr (by omega)
          have he_lt : (eS ⟨blk p, hblk_lt p⟩).val.val < (eS ⟨blk q, hblk_lt q⟩).val.val :=
            eS.strictMono hb_lt
          dsimp [fS]; omega
    have hfS_sm : StrictMono fS := by
      have hchain : ∀ t : ℕ, ∀ x y : Fin d, y.val = x.val + t + 1 → (fS x).val < (fS y).val := by
        intro t
        induction t with
        | zero => intro x y h; exact (hfS_step x y h).2
        | succ t ih =>
          intro x y h
          let z : Fin d := ⟨x.val + t + 1, by omega⟩
          exact lt_trans (ih x z rfl) (hfS_step z y (by simp only [z]; omega)).2
      intro x y hxy
      exact hchain (y.val - x.val - 1) x y (by omega)
    have hfS_valid : ValidPos a fS := ⟨hfS_sm, fun p hp q hpq => (hfS_step p q hpq).1 hp⟩
    refine ⟨fS, by simp [hfS_valid], ?_⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have heq : (⟨(fS i).val - shiftAdj a i, hphi_lt fS hfS_valid i⟩ : Fin m) =
          (eS ⟨blk i, hblk_lt i⟩).val := by
        ext; dsimp [fS]; omega
      rw [heq]
      exact (eS ⟨blk i, hblk_lt i⟩).prop
    · intro hy
      let r : Fin k := eS.symm ⟨y, hy⟩
      obtain ⟨i, hi⟩ := hblk_surj r.val r.isLt
      refine ⟨i, ?_⟩
      ext
      have hri : (⟨blk i, hblk_lt i⟩ : Fin k) = r := Fin.ext hi
      dsimp [fS]; rw [hri]
      have : (eS r).val = y := congrArg Subtype.val (eS.apply_symm_apply ⟨y, hy⟩)
      rw [this]; omega

lemma mean_single_pattern {d n : ℕ} (hd : 0 < d) (hdn : d ≤ n) (q : Perm d)
    (a : Finset (Fin d)) (hlast : ∀ p ∈ a, p.val + 1 < d) :
    (∑ w : Perm n, ((Finset.univ.filter (fitsPattern q a w)).card : ℚ)) / (n.factorial : ℚ) =
      (Nat.choose (n - a.card) (d - a.card) : ℚ) / (d.factorial : ℚ) := by
  have hswap : ∑ w : Perm n, (Finset.univ.filter (fitsPattern q a w)).card =
      ∑ f ∈ Finset.univ.filter (ValidPos (n := n) a),
        (Finset.univ.filter fun w : Perm n => ∀ i j : Fin d, q i < q j ↔ w (f i) < w (f j)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hvf : ValidPos a f
    · rw [if_pos hvf]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hiff : fitsPattern q a w f ↔ ∀ i j : Fin d, q i < q j ↔ w (f i) < w (f j) :=
        ⟨fun h => h.2.1, fun h => ⟨hvf.1, h, hvf.2⟩⟩
      simp [hiff]
    · rw [if_neg hvf]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hnot : ¬ fitsPattern q a w f := fun h => hvf ⟨h.1, h.2.2⟩
      simp [hnot]
  have hmul_nat : d.factorial * ∑ w : Perm n, (Finset.univ.filter (fitsPattern q a w)).card =
      Nat.choose (n - a.card) (d - a.card) * n.factorial := by
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ f ∈ Finset.univ.filter (ValidPos (n := n) a),
        d.factorial * (Finset.univ.filter fun w : Perm n => ∀ i j : Fin d, q i < q j ↔ w (f i) < w (f j)).card =
        n.factorial := fun f hf => card_perm_matching_order q (Finset.mem_filter.mp hf).2.1.injective
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_validPos hd hdn a hlast]
  have hmul_q : (d.factorial : ℚ) *
      (∑ w : Perm n, ((Finset.univ.filter (fitsPattern q a w)).card : ℚ)) =
      (Nat.choose (n - a.card) (d - a.card) : ℚ) * (n.factorial : ℚ) := by
    have := congrArg (Nat.cast (R := ℚ)) hmul_nat
    push_cast at this
    exact this
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hd0 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [div_eq_div_iff hn0 hd0]
  linarith

/-! ## Section 4: Marker pattern, eligible occurrences, and cylinder pattern expansion -/

def markVal (b : ℕ) (p : Fin (6 * b + 5)) : Fin (6 * b + 5) :=
  if h1 : p.val < 6 * b ∧ p.val % 6 = 4 then
    ⟨5 * b + 5 + p.val / 6, by omega⟩
  else if h2 : p.val < 6 * b then
    ⟨5 * b + 4 - (5 * (p.val / 6) + if p.val % 6 < 4 then p.val % 6 else 4), by split_ifs <;> omega⟩
  else
    ⟨5 * b + 4 - (5 * b + (p.val - 6 * b)), by omega⟩

def markInv (b : ℕ) (v : Fin (6 * b + 5)) : Fin (6 * b + 5) :=
  if h1 : 5 * b + 5 ≤ v.val then
    ⟨6 * (v.val - (5 * b + 5)) + 4, by omega⟩
  else
    let idx := 5 * b + 4 - v.val
    let blk := idx / 5
    let rem := idx % 5
    if hblk : blk < b then
      ⟨6 * blk + if rem < 4 then rem else 5, by split_ifs <;> omega⟩
    else
      ⟨6 * b + rem, by omega⟩

def markPerm (b : ℕ) : Perm (6 * b + 5) where
  toFun := markVal b
  invFun := markInv b
  left_inv p := by
    ext
    set y := markVal b p
    by_cases h1 : p.val < 6 * b ∧ p.val % 6 = 4
    · have hy : y.val = 5 * b + 5 + p.val / 6 := by
        change (markVal b p).val = _; dsimp only [markVal]; rw [dif_pos h1]
      dsimp only [markInv]; rw [dif_pos (by omega)]; dsimp only; omega
    · by_cases h2 : p.val < 6 * b
      · have hy : y.val = 5 * b + 4 - (5 * (p.val / 6) + if p.val % 6 < 4 then p.val % 6 else 4) := by
          change (markVal b p).val = _; dsimp only [markVal]; rw [dif_neg h1, dif_pos h2]
        dsimp only [markInv]
        rw [dif_neg (by split_ifs at hy <;> omega), dif_pos (by split_ifs at hy <;> omega)]
        dsimp only; split_ifs at hy ⊢ <;> omega
      · have hy : y.val = 5 * b + 4 - (5 * b + (p.val - 6 * b)) := by
          change (markVal b p).val = _; dsimp only [markVal]; rw [dif_neg h1, dif_neg h2]
        dsimp only [markInv]
        rw [dif_neg (by omega), dif_neg (by omega)]
        dsimp only; omega
  right_inv v := by
    ext
    set x := markInv b v
    by_cases h1 : 5 * b + 5 ≤ v.val
    · have hx : x.val = 6 * (v.val - (5 * b + 5)) + 4 := by
        change (markInv b v).val = _; dsimp only [markInv]; rw [dif_pos h1]
      dsimp only [markVal]; rw [dif_pos (by omega)]; dsimp only; omega
    · by_cases hblk : (5 * b + 4 - v.val) / 5 < b
      · have hx : x.val = 6 * ((5 * b + 4 - v.val) / 5) +
            if (5 * b + 4 - v.val) % 5 < 4 then (5 * b + 4 - v.val) % 5 else 5 := by
          change (markInv b v).val = _; dsimp only [markInv]; rw [dif_neg h1, dif_pos hblk]
        dsimp only [markVal]
        rw [dif_neg (by split_ifs at hx <;> omega), dif_pos (by split_ifs at hx <;> omega)]
        dsimp only; split_ifs at hx ⊢ <;> omega
      · have hx : x.val = 6 * b + (5 * b + 4 - v.val) % 5 := by
          change (markInv b v).val = _; dsimp only [markInv]; rw [dif_neg h1, dif_neg hblk]
        dsimp only [markVal]
        rw [dif_neg (by omega), dif_neg (by omega)]
        dsimp only; omega

def markAdj (b : ℕ) : Finset (Fin (6 * b + 5)) :=
  Finset.univ.filter fun p => p.val + 1 < 6 * b + 5 ∧ p.val % 6 ≠ 5

def isEligibleMarker (b : ℕ) {n : ℕ} (w : Perm n) (f : Fin (6 * b + 5) → Fin n) : Prop :=
  fitsPattern (markPerm b) (markAdj b) w f ∧
    ∀ i : Fin b, (f ⟨6 * i.val + 5, by omega⟩).val + 1 < (f ⟨6 * (i.val + 1), by omega⟩).val

def gapBits (b : ℕ) {n : ℕ} (w : Perm n) (f : Fin (6 * b + 5) → Fin n)
    (hf : isEligibleMarker b w f) (i : Fin b) : Bool × Bool :=
  let thr := f ⟨6 * i.val + 4, by omega⟩
  let firstP : Fin n := ⟨(f ⟨6 * i.val + 5, by omega⟩).val + 1, by
    have := hf.2 i; have := (f ⟨6 * (i.val + 1), by omega⟩).isLt; omega⟩
  let lastP : Fin n := ⟨(f ⟨6 * (i.val + 1), by omega⟩).val - 1, by
    have := (f ⟨6 * (i.val + 1), by omega⟩).isLt; omega⟩
  (decide (w thr < w firstP), decide (w thr < w lastP))

noncomputable def statS {b : ℕ} (hb : 3 ≤ b) : Stat :=
  fun _ w => ∑ f ∈ Finset.univ.filter (isEligibleMarker b w),
    if hf : isEligibleMarker b w f then hbTable hb (gapBits b w f hf) else 0

def markToExt (b : ℕ) (p : Fin (6 * b + 5)) : Fin (7 * b + 5) :=
  ⟨p.val + p.val / 6, by omega⟩

lemma markToExt_strictMono (b : ℕ) : StrictMono (markToExt b) := by
  intro p q hpq
  show p.val + p.val / 6 < q.val + q.val / 6
  have : p.val < q.val := hpq
  omega

def litRightSide (lit : Fin 4) : Bool := 2 ≤ lit.val
def litHighBit (lit : Fin 4) : Bool := lit.val = 1 ∨ lit.val = 3

lemma litHolds_iff_side_bit (lit : Fin 4) (a b : Bool) :
    litHolds lit a b = true ↔ (if litRightSide lit then b else a) = litHighBit lit := by
  fin_cases lit <;> cases a <;> cases b <;> decide

def extAdj {b : ℕ} (c : Fin b → Fin 4) : Finset (Fin (7 * b + 5)) :=
  Finset.univ.filter fun p =>
    p.val + 1 < 7 * b + 5 ∧
    ((p.val % 7 < 5) ∨
     (∃ (i : Fin b), p.val = 7 * i.val + 5 ∧ litRightSide (c i) = false) ∨
     (∃ (i : Fin b), p.val = 7 * i.val + 6 ∧ litRightSide (c i) = true))

lemma extAdj_last {b : ℕ} (c : Fin b → Fin 4) :
    ∀ p ∈ extAdj c, p.val + 1 < 7 * b + 5 := by
  intro p hp; exact (Finset.mem_filter.mp hp).2.1

lemma extAdj_card {b : ℕ} (c : Fin b → Fin 4) :
    (extAdj c).card = 6 * b + 4 := by
  have hcomp : ((Finset.univ : Finset (Fin (7 * b + 5))) \ extAdj c).card = b + 1 := by
    have hbij : ((Finset.univ : Finset (Fin (7 * b + 5))) \ extAdj c).card = (Finset.range (b + 1)).card := by
      symm
      refine Finset.card_bij
        (fun i hi =>
          if h : i < b then
            if litRightSide (c ⟨i, h⟩) then ⟨7 * i + 5, by omega⟩ else ⟨7 * i + 6, by omega⟩
          else ⟨7 * b + 4, by omega⟩)
        ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_cases h : i < b
        · simp only [h, dite_true]
          by_cases hs : litRightSide (c ⟨i, h⟩) = true
          · rw [if_pos hs]
            simp only [extAdj, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_or, Fin.val_mk]
            intro _
            refine ⟨by omega, ?_, ?_⟩
            · rintro ⟨j, hj, hjs⟩
              have hij : j = ⟨i, h⟩ := Fin.ext (show j.val = i by omega)
              rw [hij] at hjs; simp [hs] at hjs
            · rintro ⟨j, hj, _⟩; omega
          · rw [if_neg hs]
            simp only [extAdj, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_or, Fin.val_mk]
            intro _
            refine ⟨by omega, ?_, ?_⟩
            · rintro ⟨j, hj, _⟩; omega
            · rintro ⟨j, hj, hjs⟩
              have hij : j = ⟨i, h⟩ := Fin.ext (show j.val = i by omega)
              rw [hij] at hjs; exact hs hjs
        · simp only [h, dite_false, extAdj, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]
          omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_range] at hi₁ hi₂
        have hval := congrArg Fin.val heq
        split_ifs at hval <;> simp only [Fin.val_mk] at hval <;> omega
      · intro p hp
        rw [Finset.mem_sdiff] at hp
        have hnot := hp.2
        simp only [extAdj, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_or] at hnot
        by_cases hlast : p.val + 1 < 7 * b + 5
        · have ⟨hmod, h5, h6⟩ := hnot hlast
          have hi : p.val / 7 < b := by omega
          refine ⟨p.val / 7, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [hi, dite_true]
          have hrem : p.val % 7 = 5 ∨ p.val % 7 = 6 := by omega
          rcases hrem with hr5 | hr6
          · have hs : litRightSide (c ⟨p.val / 7, hi⟩) = true := by
              by_contra hns
              have hns' : litRightSide (c ⟨p.val / 7, hi⟩) = false := by
                cases h : litRightSide (c ⟨p.val / 7, hi⟩) <;> simp_all
              exact h5 ⟨⟨p.val / 7, hi⟩, by simp only [Fin.val_mk]; omega, hns'⟩
            rw [if_pos hs]; ext; simp only [Fin.val_mk]; omega
          · have hs : litRightSide (c ⟨p.val / 7, hi⟩) = false := by
              by_contra hns
              have hns' : litRightSide (c ⟨p.val / 7, hi⟩) = true := by
                cases h : litRightSide (c ⟨p.val / 7, hi⟩) <;> simp_all
              exact h6 ⟨⟨p.val / 7, hi⟩, by simp only [Fin.val_mk]; omega, hns'⟩
            rw [if_neg (by simp [hs])]; ext; simp only [Fin.val_mk]; omega
        · refine ⟨b, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [lt_irrefl, dite_false]; ext; simp only [Fin.val_mk]; omega
    rw [hbij, Finset.card_range]
  have hsub : ((Finset.univ : Finset (Fin (7 * b + 5))) \ extAdj c).card =
      (Finset.univ : Finset (Fin (7 * b + 5))).card - (extAdj c).card := by
    rw [Finset.card_sdiff, Finset.inter_univ]
  rw [Finset.card_univ, Fintype.card_fin] at hsub
  have hle : (extAdj c).card ≤ 7 * b + 5 := by
    simpa using Finset.card_le_univ (extAdj c)
  omega

def isCylPerm {b : ℕ} (c : Fin b → Fin 4) (q : Perm (7 * b + 5)) : Prop :=
  (∀ p₁ p₂ : Fin (6 * b + 5), markPerm b p₁ < markPerm b p₂ ↔ q (markToExt b p₁) < q (markToExt b p₂)) ∧
  (∀ i : Fin b, (q ⟨7 * i.val + 4, by omega⟩ < q ⟨7 * i.val + 6, by omega⟩) ↔ litHighBit (c i) = true)

noncomputable def cylPatternList {b : ℕ} (c : Fin b → Fin 4) : List (Pattern (7 * b + 5)) :=
  ((Finset.univ.filter (isCylPerm c)).toList).map fun q =>
    ⟨⟨7 * b + 5, Nat.lt_succ_self _⟩, (q, extAdj c)⟩

lemma finset_sum_toList {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [Finset.sum_eq_multiset_sum]
  change (s.toList.map f).sum = (s.val.map f).sum
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

lemma eval_cylPatternList {b n : ℕ} (c : Fin b → Fin 4) (w : Perm n) :
    evaluate (cylPatternList c) w =
      (Finset.univ.filter fun f : Fin (6 * b + 5) → Fin n =>
        ∃ hf : isEligibleMarker b w f, inCylB c (gapBits b w f hf)).card := by
  unfold evaluate cylPatternList
  rw [List.map_map]
  change (((Finset.univ.filter (isCylPerm c)).toList).map fun q =>
      (Finset.univ.filter (fitsPattern q (extAdj c) w)).card).sum = _
  rw [finset_sum_toList]
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (isCylPerm c) : Set (Perm (7 * b + 5)))
      (fun q => Finset.univ.filter (fitsPattern q (extAdj c) w)) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hg_inj : Function.Injective (fun i => w (g i)) := w.injective.comp h1.1.injective
    have e1 := stdPerm_unique (g := fun i => w (g i)) hg_inj q₁ h1.2.1
    have e2 := stdPerm_unique (g := fun i => w (g i)) hg_inj q₂ h2.2.1
    exact hne (e1.trans e2.symm)
  have hsum_eq : (Finset.univ.filter (isCylPerm c)).sum
      (fun q => (Finset.univ.filter (fitsPattern q (extAdj c) w)).card) =
      (Finset.univ.filter fun g : Fin (7 * b + 5) → Fin n =>
        ∃ q, isCylPerm c q ∧ fitsPattern q (extAdj c) w g).card := by
    rw [← Finset.card_biUnion (by simpa using hdisj)]
    congr 1; ext g; simp
  rw [hsum_eq]
  symm
  refine Finset.card_bij
    (fun (f : Fin (6 * b + 5) → Fin n)
         (hf : f ∈ Finset.univ.filter fun f => ∃ hf : isEligibleMarker b w f, inCylB c (gapBits b w f hf)) =>
      fun (x : Fin (7 * b + 5)) =>
        if h6 : x.val % 7 = 6 then
          let i : Fin b := ⟨x.val / 7, by omega⟩
          if litRightSide (c i) then
            ⟨(f ⟨6 * (i.val + 1), by omega⟩).val - 1, by
              have := (f ⟨6 * (i.val + 1), by omega⟩).isLt; omega⟩
          else
            ⟨(f ⟨6 * i.val + 5, by omega⟩).val + 1, by
              have hel := (Finset.mem_filter.mp hf).2.choose
              have := hel.2 i
              have := (f ⟨6 * (i.val + 1), by omega⟩).isLt
              omega⟩
        else
          f ⟨6 * (x.val / 7) + x.val % 7, by omega⟩)
    ?_ ?_ ?_
  · intro f hf
    obtain ⟨hel, hcyl⟩ := (Finset.mem_filter.mp hf).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    set g : Fin (7 * b + 5) → Fin n := fun x =>
      if h6 : x.val % 7 = 6 then
        let i : Fin b := ⟨x.val / 7, by omega⟩
        if litRightSide (c i) then
          ⟨(f ⟨6 * (i.val + 1), by omega⟩).val - 1, by
            have := (f ⟨6 * (i.val + 1), by omega⟩).isLt; omega⟩
        else
          ⟨(f ⟨6 * i.val + 5, by omega⟩).val + 1, by
            have := hel.2 i
            have := (f ⟨6 * (i.val + 1), by omega⟩).isLt
            omega⟩
      else
        f ⟨6 * (x.val / 7) + x.val % 7, by omega⟩
    have hg_mark : ∀ p : Fin (6 * b + 5), g (markToExt b p) = f p := by
      intro p
      have hmod : (markToExt b p).val % 7 ≠ 6 := by dsimp [markToExt]; omega
      dsimp [g]; rw [dif_neg hmod]; congr 1; ext; dsimp [markToExt]; omega
    have hg_step : ∀ (x y : Fin (7 * b + 5)), y.val = x.val + 1 → (g x).val < (g y).val := by
      intro x y hxy
      by_cases hx6 : x.val % 7 = 6
      · have hy6 : y.val % 7 ≠ 6 := by omega
        dsimp [g]; rw [dif_pos hx6, dif_neg hy6]
        have hi : x.val / 7 < b := by omega
        have hel_i := hel.2 ⟨x.val / 7, hi⟩
        have hy_idx : (⟨6 * (y.val / 7) + y.val % 7, by omega⟩ : Fin (6 * b + 5)) =
            ⟨6 * (x.val / 7 + 1), by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
        rw [hy_idx]
        split_ifs <;> simp only [Fin.val_mk] at hel_i ⊢ <;> omega
      · by_cases hy6 : y.val % 7 = 6
        · dsimp [g]; rw [dif_neg hx6, dif_pos hy6]
          have hi : y.val / 7 < b := by omega
          have hel_i := hel.2 ⟨y.val / 7, hi⟩
          have hx_idx : (⟨6 * (x.val / 7) + x.val % 7, by omega⟩ : Fin (6 * b + 5)) =
              ⟨6 * (y.val / 7) + 5, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
          rw [hx_idx]
          split_ifs <;> simp only [Fin.val_mk] at hel_i ⊢ <;> omega
        · dsimp [g]; rw [dif_neg hx6, dif_neg hy6]
          exact hel.1.1 (Fin.mk_lt_mk.mpr (by omega))
    have hg_sm : StrictMono g := by
      have hchain : ∀ t : ℕ, ∀ x y : Fin (7 * b + 5), y.val = x.val + t + 1 → (g x).val < (g y).val := by
        intro t
        induction t with
        | zero => intro x y h; exact hg_step x y h
        | succ t ih =>
          intro x y h
          let z : Fin (7 * b + 5) := ⟨x.val + t + 1, by omega⟩
          exact lt_trans (ih x z rfl) (hg_step z y (by simp only [z]; omega))
      intro x y hxy
      exact hchain (y.val - x.val - 1) x y (by omega)
    have hg_adj : ∀ x ∈ extAdj c, ∀ y : Fin (7 * b + 5), y.val = x.val + 1 → (g y).val = (g x).val + 1 := by
      intro x hx y hxy
      simp only [extAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx.2 with hmod5 | ⟨i, hxi, hside⟩ | ⟨i, hxi, hside⟩
      · have hx6 : x.val % 7 ≠ 6 := by omega
        have hy6 : y.val % 7 ≠ 6 := by omega
        dsimp [g]; rw [dif_neg hx6, dif_neg hy6]
        have hmem : (⟨6 * (x.val / 7) + x.val % 7, by omega⟩ : Fin (6 * b + 5)) ∈ markAdj b := by
          simp only [markAdj, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]; omega
        exact hel.1.2.2 _ hmem ⟨6 * (y.val / 7) + y.val % 7, by omega⟩ (by simp only [Fin.val_mk]; omega)
      · have hx6 : x.val % 7 ≠ 6 := by omega
        have hy6 : y.val % 7 = 6 := by omega
        dsimp [g]; rw [dif_neg hx6, dif_pos hy6]
        have hi_eq : (⟨y.val / 7, by omega⟩ : Fin b) = i := Fin.ext (show y.val / 7 = i.val by omega)
        have hside_y : litRightSide (c ⟨y.val / 7, by omega⟩) = false := by rw [hi_eq]; exact hside
        rw [if_neg (by simp [hside_y])]
        have hx_eq : (⟨6 * (x.val / 7) + x.val % 7, by omega⟩ : Fin (6 * b + 5)) =
            ⟨6 * (y.val / 7) + 5, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hx_eq]
      · have hx6 : x.val % 7 = 6 := by omega
        have hy6 : y.val % 7 ≠ 6 := by omega
        dsimp [g]; rw [dif_pos hx6, dif_neg hy6]
        have hi_eq : (⟨x.val / 7, by omega⟩ : Fin b) = i := Fin.ext (show x.val / 7 = i.val by omega)
        have hside_x : litRightSide (c ⟨x.val / 7, by omega⟩) = true := by rw [hi_eq]; exact hside
        rw [if_pos hside_x]
        have hy_eq : (⟨6 * (y.val / 7) + y.val % 7, by omega⟩ : Fin (6 * b + 5)) =
            ⟨6 * (x.val / 7 + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hgap := hel.2 ⟨x.val / 7, by omega⟩
        rw [hy_eq]; dsimp only at hgap ⊢; omega
    let q : Perm (7 * b + 5) := stdPerm (fun x => w (g x)) (w.injective.comp hg_sm.injective)
    refine ⟨q, ⟨?_, ?_⟩, hg_sm, fun x y => stdPerm_lt_iff (g := fun z => w (g z)) (w.injective.comp hg_sm.injective) x y, hg_adj⟩
    · intro p₁ p₂
      rw [stdPerm_lt_iff (g := fun z => w (g z)) (w.injective.comp hg_sm.injective), hg_mark, hg_mark]
      exact hel.1.2.1 p₁ p₂
    · intro i
      rw [stdPerm_lt_iff (g := fun z => w (g z)) (w.injective.comp hg_sm.injective)]
      have hthr : g ⟨7 * i.val + 4, by omega⟩ = f ⟨6 * i.val + 4, by omega⟩ := by
        have h4 : (7 * i.val + 4) % 7 ≠ 6 := by omega
        dsimp [g]; rw [dif_neg h4]; congr 1; ext; simp only [Fin.val_mk]; omega
      have hfil : g ⟨7 * i.val + 6, by omega⟩ =
          if litRightSide (c i) then
            ⟨(f ⟨6 * (i.val + 1), by omega⟩).val - 1, by
              have := (f ⟨6 * (i.val + 1), by omega⟩).isLt; omega⟩
          else
            ⟨(f ⟨6 * i.val + 5, by omega⟩).val + 1, by
              have := hel.2 i; have := (f ⟨6 * (i.val + 1), by omega⟩).isLt; omega⟩ := by
        have h6 : (7 * i.val + 6) % 7 = 6 := by omega
        dsimp [g]; rw [dif_pos h6]
        have hi_eq : (⟨(7 * i.val + 6) / 7, by omega⟩ : Fin b) = i := Fin.ext (by dsimp only; omega)
        have h61 : (⟨6 * ((7 * i.val + 6) / 7 + 1), by omega⟩ : Fin (6 * b + 5)) = ⟨6 * (i.val + 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h65 : (⟨6 * ((7 * i.val + 6) / 7) + 5, by omega⟩ : Fin (6 * b + 5)) = ⟨6 * i.val + 5, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        by_cases hs : litRightSide (c i) = true
        · have hs' : litRightSide (c ⟨(7 * i.val + 6) / 7, by omega⟩) = true := by rw [hi_eq]; exact hs
          rw [if_pos hs', if_pos hs]; ext; simp only [h61]
        · have hs' : ¬ litRightSide (c ⟨(7 * i.val + 6) / 7, by omega⟩) = true := by rw [hi_eq]; exact hs
          rw [if_neg hs', if_neg hs]; ext; simp only [h65]
      rw [hthr, hfil]
      have hc_i := (litHolds_iff_side_bit (c i) (gapBits b w f hel i).1 (gapBits b w f hel i).2).mp (hcyl i)
      dsimp [gapBits] at hc_i
      by_cases hs : litRightSide (c i) = true
      · rw [if_pos hs] at hc_i ⊢
        rw [← hc_i]; simp
      · rw [if_neg hs] at hc_i ⊢
        rw [← hc_i]; simp
  · intro f₁ _ f₂ _ heq
    funext p
    have hp := congrFun heq (markToExt b p)
    have hmod : (markToExt b p).val % 7 ≠ 6 := by dsimp [markToExt]; omega
    simp only [hmod, dite_false] at hp
    have hidx : (⟨6 * ((markToExt b p).val / 7) + (markToExt b p).val % 7, by omega⟩ : Fin (6 * b + 5)) = p :=
      Fin.ext (by dsimp [markToExt]; omega)
    simpa [hidx] using hp
  · intro g hg
    obtain ⟨q, hqc, hfit⟩ := (Finset.mem_filter.mp hg).2
    let f : Fin (6 * b + 5) → Fin n := fun p => g (markToExt b p)
    have hel : isEligibleMarker b w f := by
      refine ⟨⟨hfit.1.comp (markToExt_strictMono b), fun p₁ p₂ => ?_, fun p hp p' hpp' => ?_⟩, ?_⟩
      · exact (hqc.1 p₁ p₂).trans (hfit.2.1 _ _)
      · simp only [markAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hmem : markToExt b p ∈ extAdj c := by
          simp only [extAdj, Finset.mem_filter, Finset.mem_univ, true_and, markToExt, Fin.val_mk]; omega
        exact hfit.2.2 (markToExt b p) hmem (markToExt b p') (by dsimp [markToExt]; omega)
      · intro i
        have h1 : (g ⟨7 * i.val + 5, by omega⟩).val < (g ⟨7 * i.val + 6, by omega⟩).val :=
          hfit.1 (Fin.mk_lt_mk.mpr (by omega))
        have h2 : (g ⟨7 * i.val + 6, by omega⟩).val < (g ⟨7 * (i.val + 1), by omega⟩).val :=
          hfit.1 (Fin.mk_lt_mk.mpr (by omega))
        have he1 : markToExt b ⟨6 * i.val + 5, by omega⟩ = ⟨7 * i.val + 5, by omega⟩ :=
          Fin.ext (by dsimp [markToExt]; omega)
        have he2 : markToExt b ⟨6 * (i.val + 1), by omega⟩ = ⟨7 * (i.val + 1), by omega⟩ :=
          Fin.ext (by dsimp [markToExt]; omega)
        dsimp [f]; rw [he1, he2]; omega
    have hg_fil : ∀ i : Fin b,
        g ⟨7 * i.val + 6, by omega⟩ =
          if litRightSide (c i) then
            ⟨(f ⟨6 * (i.val + 1), by omega⟩).val - 1, by
              have := (f ⟨6 * (i.val + 1), by omega⟩).isLt; omega⟩
          else
            ⟨(f ⟨6 * i.val + 5, by omega⟩).val + 1, by
              have := hel.2 i; have := (f ⟨6 * (i.val + 1), by omega⟩).isLt; omega⟩ := by
      intro i
      ext
      by_cases hs : litRightSide (c i) = true
      · rw [if_pos hs]
        have hmem : (⟨7 * i.val + 6, by omega⟩ : Fin (7 * b + 5)) ∈ extAdj c := by
          simp only [extAdj, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]
          exact ⟨by omega, Or.inr (Or.inr ⟨i, rfl, hs⟩)⟩
        have hadj := hfit.2.2 ⟨7 * i.val + 6, by omega⟩ hmem ⟨7 * (i.val + 1), by omega⟩ (by dsimp only; omega)
        have he2 : markToExt b ⟨6 * (i.val + 1), by omega⟩ = ⟨7 * (i.val + 1), by omega⟩ :=
          Fin.ext (by dsimp [markToExt]; omega)
        dsimp [f]; rw [he2]; omega
      · rw [if_neg hs]
        have hsf : litRightSide (c i) = false := by cases h : litRightSide (c i) <;> simp_all
        have hmem : (⟨7 * i.val + 5, by omega⟩ : Fin (7 * b + 5)) ∈ extAdj c := by
          simp only [extAdj, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]
          exact ⟨by omega, Or.inr (Or.inl ⟨i, rfl, hsf⟩)⟩
        have hadj := hfit.2.2 ⟨7 * i.val + 5, by omega⟩ hmem ⟨7 * i.val + 6, by omega⟩ rfl
        have he1 : markToExt b ⟨6 * i.val + 5, by omega⟩ = ⟨7 * i.val + 5, by omega⟩ :=
          Fin.ext (by dsimp [markToExt]; omega)
        dsimp [f]; rw [he1]; exact hadj
    have hcyl : inCylB c (gapBits b w f hel) := by
      intro i
      rw [litHolds_iff_side_bit]
      have hq_i := hqc.2 i
      rw [hfit.2.1] at hq_i
      have hthr : g ⟨7 * i.val + 4, by omega⟩ = f ⟨6 * i.val + 4, by omega⟩ := by
        have he4 : markToExt b ⟨6 * i.val + 4, by omega⟩ = ⟨7 * i.val + 4, by omega⟩ :=
          Fin.ext (by dsimp [markToExt]; omega)
        dsimp [f]; rw [he4]
      rw [hthr, hg_fil i] at hq_i
      dsimp [gapBits]
      by_cases hs : litRightSide (c i) = true
      · rw [if_pos hs] at hq_i ⊢
        cases hhb : litHighBit (c i) <;> simp_all
      · rw [if_neg hs] at hq_i ⊢
        cases hhb : litHighBit (c i) <;> simp_all
    refine ⟨f, by simp [hel, hcyl], ?_⟩
    funext x
    by_cases h6 : x.val % 7 = 6
    · rw [dif_pos h6]
      have hxi : x = ⟨7 * (x.val / 7) + 6, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
      conv_rhs => rw [hxi]
      exact (hg_fil ⟨x.val / 7, by omega⟩).symm
    · rw [dif_neg h6]
      dsimp [f]; congr 1; ext; dsimp [markToExt]; omega

noncomputable def fullPatternList (b : ℕ) : List (Pattern (7 * b + 5)) :=
  (C16.map fun c₀ => cylPatternList (extCyl (b := b) c₀)).flatten

lemma evaluate_append {n d : ℕ} (l₁ l₂ : List (Pattern d)) (w : Perm n) :
    evaluate (l₁ ++ l₂) w = evaluate l₁ w + evaluate l₂ w := by
  simp [evaluate]

lemma evaluate_flatten {n d : ℕ} (ls : List (List (Pattern d))) (w : Perm n) :
    evaluate ls.flatten w = (ls.map fun l => evaluate l w).sum := by
  induction ls with
  | nil => simp [evaluate]
  | cons a t ih => simp [evaluate_append, ih]

lemma evaluate_fullPatternList {b : ℕ} (hb : 3 ≤ b) (n : ℕ) (w : Perm n) :
    evaluate (fullPatternList b) w = 2 * statS hb n w := by
  unfold fullPatternList
  rw [evaluate_flatten, List.map_map]
  dsimp only [Function.comp_def]
  have hterm : (C16.map fun c₀ => evaluate (cylPatternList (extCyl (b := b) c₀)) w).sum =
      ∑ f ∈ Finset.univ.filter (isEligibleMarker b w),
        (C16.map fun c₀ => if hf : isEligibleMarker b w f then
          if inCylB (extCyl (b := b) c₀) (gapBits b w f hf) then 1 else 0 else 0).sum := by
    have h1 : ∀ c₀ : Fin 64,
        evaluate (cylPatternList (extCyl (b := b) c₀)) w =
        ∑ f ∈ Finset.univ.filter (isEligibleMarker b w),
          if hf : isEligibleMarker b w f then
            if inCylB (extCyl (b := b) c₀) (gapBits b w f hf) then 1 else 0
          else 0 := by
      intro c₀
      rw [eval_cylPatternList, Finset.card_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : isEligibleMarker b w f <;> simp [hf]
    simp_rw [h1]
    clear h1
    induction C16 with
    | nil => simp
    | cons c₀ t ih => simp [ih, Finset.sum_add_distrib]
  rw [hterm]
  unfold statS
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hel : isEligibleMarker b w f := (Finset.mem_filter.mp hf).2
  simp only [hel, dite_true]
  exact two_mul_hbTable hb (gapBits b w f hel)

/-! ## Section 5: Test permutations, marker uniqueness, and non-representability -/

def bandOrder (a b : Bool) (r : Fin 3) : Fin 3 :=
  match a, b, r.val with
  | false, false, 0 => 2
  | false, false, 1 => 0
  | false, false, _ => 1
  | false, true,  0 => 1
  | false, true,  1 => 0
  | false, true,  _ => 2
  | true,  false, 0 => 1
  | true,  false, 1 => 2
  | true,  false, _ => 0
  | true,  true,  0 => 0
  | true,  true,  1 => 1
  | true,  true,  _ => 2

def bandInv (a b : Bool) (v : Fin 3) : Fin 3 :=
  match a, b, v.val with
  | false, false, 0 => 1
  | false, false, 1 => 2
  | false, false, _ => 0
  | false, true,  0 => 1
  | false, true,  1 => 0
  | false, true,  _ => 2
  | true,  false, 0 => 2
  | true,  false, 1 => 0
  | true,  false, _ => 1
  | true,  true,  0 => 0
  | true,  true,  1 => 1
  | true,  true,  _ => 2

lemma bandInv_left (a b : Bool) (r : Fin 3) : bandInv a b (bandOrder a b r) = r := by
  cases a <;> cases b <;> fin_cases r <;> decide

lemma bandInv_right (a b : Bool) (v : Fin 3) : bandOrder a b (bandInv a b v) = v := by
  cases a <;> cases b <;> fin_cases v <;> decide

lemma bandOrder_lt_fillL (a b : Bool) : (bandOrder a b 0 < bandOrder a b 1) ↔ a = true := by
  cases a <;> cases b <;> decide

lemma bandOrder_lt_fillR (a b : Bool) : (bandOrder a b 0 < bandOrder a b 2) ↔ b = true := by
  cases a <;> cases b <;> decide

def isHighPos (b : ℕ) (x : Fin (8 * b + 5)) : Prop :=
  x.val < 8 * b ∧ (x.val % 8 = 4 ∨ x.val % 8 = 6 ∨ x.val % 8 = 7)

noncomputable def testVal {b : ℕ} (α : Fin b → Bool × Bool) (x : Fin (8 * b + 5)) : Fin (8 * b + 5) :=
  if h : isHighPos b x then
    let i : Fin b := ⟨x.val / 8, by have := h.1; omega⟩
    let r : Fin 3 := if x.val % 8 = 4 then 0 else if x.val % 8 = 6 then 1 else 2
    ⟨5 * b + 5 + 3 * i.val + (bandOrder (α i).1 (α i).2 r).val, by
      have := h.1; have := (bandOrder (α i).1 (α i).2 r).isLt; simp only [i]; omega⟩
  else if x.val < 8 * b then
    ⟨5 * b + 4 - (5 * (x.val / 8) + if x.val % 8 < 4 then x.val % 8 else 4), by split_ifs <;> omega⟩
  else
    ⟨5 * b + 4 - (5 * b + (x.val - 8 * b)), by omega⟩

def testInv {b : ℕ} (α : Fin b → Bool × Bool) (v : Fin (8 * b + 5)) : Fin (8 * b + 5) :=
  if h : 5 * b + 5 ≤ v.val then
    let off := v.val - (5 * b + 5)
    let i : Fin b := ⟨off / 3, by omega⟩
    let r := bandInv (α i).1 (α i).2 ⟨off % 3, Nat.mod_lt _ (by decide)⟩
    ⟨8 * i.val + (if r.val = 0 then 4 else if r.val = 1 then 6 else 7), by
      have := i.isLt; split_ifs <;> omega⟩
  else
    let idx := 5 * b + 4 - v.val
    let blk := idx / 5
    let rem := idx % 5
    if hblk : blk < b then
      ⟨8 * blk + if rem < 4 then rem else 5, by split_ifs <;> omega⟩
    else
      ⟨8 * b + rem, by omega⟩

noncomputable def testPerm {b : ℕ} (α : Fin b → Bool × Bool) : Perm (8 * b + 5) where
  toFun := testVal α
  invFun := testInv α
  left_inv x := by
    ext
    set y := testVal α x
    by_cases h1 : isHighPos b x
    · let i : Fin b := ⟨x.val / 8, by have := h1.1; omega⟩
      let r : Fin 3 := if x.val % 8 = 4 then 0 else if x.val % 8 = 6 then 1 else 2
      have hy : y.val = 5 * b + 5 + 3 * i.val + (bandOrder (α i).1 (α i).2 r).val := by
        change (testVal α x).val = _; dsimp only [testVal]; rw [dif_pos h1]
      dsimp only [testInv]
      rw [dif_pos (by omega)]
      dsimp only
      have hbo := (bandOrder (α i).1 (α i).2 r).isLt
      have hi_eq : (⟨(y.val - (5 * b + 5)) / 3, by omega⟩ : Fin b) = i := Fin.ext (by dsimp only; omega)
      have hv_eq : (⟨(y.val - (5 * b + 5)) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
          bandOrder (α i).1 (α i).2 r := Fin.ext (by dsimp only; omega)
      have hband : bandInv (α ⟨(y.val - (5 * b + 5)) / 3, by omega⟩).1
          (α ⟨(y.val - (5 * b + 5)) / 3, by omega⟩).2
          ⟨(y.val - (5 * b + 5)) % 3, Nat.mod_lt _ (by decide)⟩ = r := by
        rw [hi_eq, hv_eq, bandInv_left]
      rw [hband]
      have hydiv : (y.val - (5 * b + 5)) / 3 = i.val := by omega
      rw [hydiv]
      dsimp only [r, i]
      rcases h1.2 with h4 | h6 | h7
      · simp [h4]; omega
      · simp [h6]; omega
      · simp [h7]; omega
    · have hy : y.val = if x.val < 8 * b then
          5 * b + 4 - (5 * (x.val / 8) + if x.val % 8 < 4 then x.val % 8 else 4)
        else 5 * b + 4 - (5 * b + (x.val - 8 * b)) := by
        change (testVal α x).val = _; dsimp only [testVal]; rw [dif_neg h1]; split_ifs <;> rfl
      dsimp [isHighPos] at h1
      dsimp only [testInv]
      by_cases h8 : x.val < 8 * b
      · rw [if_pos h8] at hy
        rw [dif_neg (by split_ifs at hy <;> omega), dif_pos (by split_ifs at hy <;> omega)]
        dsimp only; split_ifs at hy ⊢ <;> omega
      · rw [if_neg h8] at hy
        rw [dif_neg (by omega), dif_neg (by omega)]
        dsimp only; omega
  right_inv v := by
    ext
    set x := testInv α v
    by_cases h1 : 5 * b + 5 ≤ v.val
    · let off := v.val - (5 * b + 5)
      let i : Fin b := ⟨off / 3, by omega⟩
      let r := bandInv (α i).1 (α i).2 ⟨off % 3, Nat.mod_lt _ (by decide)⟩
      have hrlt := r.isLt
      have hx : x.val = 8 * i.val + (if r.val = 0 then 4 else if r.val = 1 then 6 else 7) := by
        change (testInv α v).val = _; dsimp only [testInv]; rw [dif_pos h1]
      have hcond : isHighPos b x := by
        dsimp [isHighPos]; have := i.isLt; split_ifs at hx <;> omega
      dsimp only [testVal]
      rw [dif_pos hcond]
      dsimp only
      have hi_eq : (⟨x.val / 8, by have := hcond.1; omega⟩ : Fin b) = i :=
        Fin.ext (by dsimp only; split_ifs at hx <;> omega)
      have hr_eq : (if x.val % 8 = 4 then (0 : Fin 3) else if x.val % 8 = 6 then 1 else 2) = r := by
        ext; split_ifs at hx ⊢ <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two] <;> omega
      have hband : bandOrder (α ⟨x.val / 8, by have := hcond.1; omega⟩).1
          (α ⟨x.val / 8, by have := hcond.1; omega⟩).2
          (if x.val % 8 = 4 then 0 else if x.val % 8 = 6 then 1 else 2) =
          ⟨off % 3, Nat.mod_lt _ (by decide)⟩ := by
        rw [hi_eq, hr_eq]; exact bandInv_right (α i).1 (α i).2 _
      rw [hband]
      have hxdiv : x.val / 8 = i.val := by split_ifs at hx <;> omega
      rw [hxdiv]; dsimp only [i, off]; omega
    · dsimp only [testVal]
      by_cases hblk : (5 * b + 4 - v.val) / 5 < b
      · have hx : x.val = 8 * ((5 * b + 4 - v.val) / 5) +
            if (5 * b + 4 - v.val) % 5 < 4 then (5 * b + 4 - v.val) % 5 else 5 := by
          change (testInv α v).val = _; dsimp only [testInv]; rw [dif_neg h1, dif_pos hblk]
        have hcond : ¬ isHighPos b x := by dsimp [isHighPos]; split_ifs at hx <;> omega
        rw [dif_neg hcond, if_pos (by split_ifs at hx <;> omega)]
        dsimp only; split_ifs at hx ⊢ <;> omega
      · have hx : x.val = 8 * b + (5 * b + 4 - v.val) % 5 := by
          change (testInv α v).val = _; dsimp only [testInv]; rw [dif_neg h1, dif_neg hblk]
        have hcond : ¬ isHighPos b x := by dsimp [isHighPos]; omega
        rw [dif_neg hcond, if_neg (by omega)]
        dsimp only; omega

def canonMark (b : ℕ) (p : Fin (6 * b + 5)) : Fin (8 * b + 5) :=
  ⟨p.val + 2 * (p.val / 6), by omega⟩

lemma canonMark_strictMono (b : ℕ) : StrictMono (canonMark b) := by
  intro p q hpq
  show p.val + 2 * (p.val / 6) < q.val + 2 * (q.val / 6)
  have : p.val < q.val := hpq
  omega

lemma testPerm_ge_D_iff {b : ℕ} (α : Fin b → Bool × Bool) (x : Fin (8 * b + 5)) :
    5 * b + 5 ≤ (testPerm α x).val ↔ isHighPos b x := by
  change 5 * b + 5 ≤ (testVal α x).val ↔ isHighPos b x
  dsimp only [testVal]
  by_cases h : isHighPos b x
  · rw [dif_pos h]; simp only [h, iff_true]; omega
  · rw [dif_neg h]; simp only [h, iff_false]; split_ifs <;> (try simp only) <;> omega

lemma testPerm_band_lt {b : ℕ} (α : Fin b → Bool × Bool) (x y : Fin (8 * b + 5))
    (hx : isHighPos b x) (hy : isHighPos b y) (hlt : x.val / 8 < y.val / 8) :
    testPerm α x < testPerm α y := by
  change (testVal α x).val < (testVal α y).val
  dsimp only [testVal]
  rw [dif_pos hx, dif_pos hy]
  simp only [Fin.val_mk]
  have h1 := (bandOrder (α ⟨x.val / 8, by have := hx.1; omega⟩).1
    (α ⟨x.val / 8, by have := hx.1; omega⟩).2
    (if x.val % 8 = 4 then 0 else if x.val % 8 = 6 then 1 else 2)).isLt
  omega

lemma card_lowPos (b : ℕ) :
    (Finset.univ.filter fun x : Fin (8 * b + 5) => ¬ isHighPos b x).card = 5 * b + 5 := by
  have hbij : (Finset.univ.filter fun x : Fin (8 * b + 5) => ¬ isHighPos b x).card =
      (Finset.range (5 * b + 5)).card := by
    symm
    refine Finset.card_bij
      (fun k hk =>
        if hk5 : k < 5 * b then ⟨8 * (k / 5) + if k % 5 < 4 then k % 5 else 5, by split_ifs <;> omega⟩
        else ⟨8 * b + (k - 5 * b), by rw [Finset.mem_range] at hk; omega⟩)
      ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [isHighPos]
      split_ifs <;> simp only [Fin.val_mk] <;> omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_range] at hk₁ hk₂
      have hval := congrArg Fin.val heq
      by_cases h1 : k₁ < 5 * b <;> by_cases h2 : k₂ < 5 * b
      · simp only [h1, h2, dite_true] at hval; split_ifs at hval <;> omega
      · simp only [h1, h2, dite_true, dite_false] at hval; split_ifs at hval <;> omega
      · simp only [h1, h2, dite_true, dite_false] at hval; split_ifs at hval <;> omega
      · simp only [h1, h2, dite_false] at hval; omega
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hnh := hx.2
      dsimp only [isHighPos] at hnh
      by_cases h8 : x.val < 8 * b
      · refine ⟨5 * (x.val / 8) + if x.val % 8 < 4 then x.val % 8 else 4,
          Finset.mem_range.mpr (by split_ifs <;> omega), ?_⟩
        ext; split_ifs <;> simp only [Fin.val_mk] <;> omega
      · refine ⟨5 * b + (x.val - 8 * b), Finset.mem_range.mpr (by omega), ?_⟩
        ext; split_ifs <;> simp only [Fin.val_mk] <;> omega
  rw [hbij, Finset.card_range]

lemma dec_subseq_all_low {b : ℕ} (α : Fin b → Bool × Bool)
    (u : Fin (5 * b + 5) → Fin (8 * b + 5)) (hu_sm : StrictMono u)
    (hu_dec : ∀ r s : Fin (5 * b + 5), r < s → testPerm α (u s) < testPerm α (u r)) :
    ∀ r : Fin (5 * b + 5), ¬ isHighPos b (u r) := by
  by_contra hex
  push Not at hex
  let H : Finset (Fin (5 * b + 5)) := Finset.univ.filter fun r => isHighPos b (u r)
  have hH_ne : H.Nonempty := by
    obtain ⟨r, hr⟩ := hex
    exact ⟨r, by simp [H, hr]⟩
  let r₀ := H.min' hH_ne
  have hr₀_mem : r₀ ∈ H := Finset.min'_mem H hH_ne
  have hr₀_high : isHighPos b (u r₀) := (Finset.mem_filter.mp hr₀_mem).2
  set band₀ := (u r₀).val / 8
  have hband₀_lt : band₀ < b := by have := hr₀_high.1; omega
  have hH_band : ∀ r ∈ H, (u r).val / 8 = band₀ := by
    intro r hr
    have hr_high : isHighPos b (u r) := (Finset.mem_filter.mp hr).2
    have hr_ge : r₀ ≤ r := Finset.min'_le H r hr
    rcases eq_or_lt_of_le hr_ge with rfl | hlt
    · rfl
    · have hu_lt : (u r₀).val < (u r).val := hu_sm hlt
      have hdiv_le : band₀ ≤ (u r).val / 8 := Nat.div_le_div_right hu_lt.le
      by_contra hne
      have hdiv_lt : band₀ < (u r).val / 8 := by omega
      have h1 := testPerm_band_lt α (u r₀) (u r) hr₀_high hr_high hdiv_lt
      have h2 := hu_dec r₀ r hlt
      exact not_lt_of_gt h1 h2
  have hH_card : H.card ≤ 3 := by
    have hinj : (H.image u).card = H.card := Finset.card_image_of_injective H hu_sm.injective
    have hsub : H.image u ⊆ {⟨8 * band₀ + 4, by omega⟩, ⟨8 * band₀ + 6, by omega⟩, ⟨8 * band₀ + 7, by omega⟩} := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      have hh := (Finset.mem_filter.mp hr).2
      have hb := hH_band r hr
      have hh2 := hh.2
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_mk]
      omega
    have h3 : ({⟨8 * band₀ + 4, by omega⟩, ⟨8 * band₀ + 6, by omega⟩,
        ⟨8 * band₀ + 7, by omega⟩} : Finset (Fin (8 * b + 5))).card ≤ 3 := by
      calc ({⟨8 * band₀ + 4, by omega⟩, ⟨8 * band₀ + 6, by omega⟩,
              ⟨8 * band₀ + 7, by omega⟩} : Finset (Fin (8 * b + 5))).card
          ≤ ({⟨8 * band₀ + 6, by omega⟩, ⟨8 * band₀ + 7, by omega⟩} : Finset (Fin (8 * b + 5))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({⟨8 * band₀ + 7, by omega⟩} : Finset (Fin (8 * b + 5))).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    have := Finset.card_le_card hsub
    omega
  let L := Finset.univ.filter fun r : Fin (5 * b + 5) => ¬ isHighPos b (u r)
  let F4 : Finset (Fin (8 * b + 5)) :=
    {⟨8 * band₀, by omega⟩, ⟨8 * band₀ + 1, by omega⟩, ⟨8 * band₀ + 2, by omega⟩, ⟨8 * band₀ + 3, by omega⟩}
  have hF4_card : F4.card = 4 := by
    have h1 : (⟨8 * band₀, by omega⟩ : Fin (8 * b + 5)) ∉
        ({⟨8 * band₀ + 1, by omega⟩, ⟨8 * band₀ + 2, by omega⟩, ⟨8 * band₀ + 3, by omega⟩} : Finset _) := by
      simp [Fin.ext_iff]
    have h2 : (⟨8 * band₀ + 1, by omega⟩ : Fin (8 * b + 5)) ∉
        ({⟨8 * band₀ + 2, by omega⟩, ⟨8 * band₀ + 3, by omega⟩} : Finset _) := by
      simp [Fin.ext_iff]
    have h3 : (⟨8 * band₀ + 2, by omega⟩ : Fin (8 * b + 5)) ∉
        ({⟨8 * band₀ + 3, by omega⟩} : Finset _) := by
      simp [Fin.ext_iff]
    dsimp [F4]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hL_disj : Disjoint (L.image u) F4 := by
    rw [Finset.disjoint_left]
    intro x hxL hxF
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxL
    have hu_lt : u r < u r₀ := by
      simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hxF
      have hge4 : 8 * band₀ + 4 ≤ (u r₀).val := by have := hr₀_high.2; omega
      rcases hxF with h | h | h | h <;> (rw [h]; exact Fin.mk_lt_mk.mpr (by omega))
    have hr_lt : r < r₀ := hu_sm.lt_iff_lt.mp hu_lt
    have hval_gt : testPerm α (u r₀) < testPerm α (u r) := hu_dec r r₀ hr_lt
    have hhigh_ge : 5 * b + 5 ≤ (testPerm α (u r₀)).val := (testPerm_ge_D_iff α (u r₀)).mpr hr₀_high
    have hlow_lt : (testPerm α (u r)).val < 5 * b + 5 := by
      by_contra hge
      have hh : isHighPos b (u r) := (testPerm_ge_D_iff α (u r)).mp (by omega)
      simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hxF
      rcases hxF with h | h | h | h <;> (rw [h] at hh; dsimp [isHighPos] at hh; omega)
    exact not_lt_of_ge (le_trans hlow_lt.le hhigh_ge) hval_gt
  have hL_sub : L.image u ∪ F4 ⊆ Finset.univ.filter fun x : Fin (8 * b + 5) => ¬ isHighPos b x := by
    intro x hx
    rw [Finset.mem_union] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with hxL | hxF
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxL
      exact (Finset.mem_filter.mp hr).2
    · simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hxF
      rcases hxF with rfl | rfl | rfl | rfl <;> (dsimp [isHighPos]; omega)
  have hL_card : L.card + 4 ≤ 5 * b + 5 := by
    have h1 := Finset.card_le_card hL_sub
    rw [Finset.card_union_of_disjoint hL_disj, Finset.card_image_of_injective L hu_sm.injective,
      hF4_card, card_lowPos] at h1
    exact h1
  have hHL : H.card + L.card = 5 * b + 5 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (5 * b + 5))))
      (p := fun r => isHighPos b (u r))
    simpa [H, L] using this
  omega

lemma marker_unique_in_testPerm {b : ℕ} (α : Fin b → Bool × Bool)
    (f : Fin (6 * b + 5) → Fin (8 * b + 5)) (hf_sm : StrictMono f)
    (hf_ord : ∀ p q : Fin (6 * b + 5), markPerm b p < markPerm b q ↔ testPerm α (f p) < testPerm α (f q)) :
    f = canonMark b := by
  let lowIdx : Fin (5 * b + 5) → Fin (6 * b + 5) := fun r =>
    if hr : r.val < 5 * b then ⟨6 * (r.val / 5) + if r.val % 5 < 4 then r.val % 5 else 5, by split_ifs <;> omega⟩
    else ⟨6 * b + (r.val - 5 * b), by omega⟩
  have hlow_val : ∀ t : Fin (5 * b + 5), (lowIdx t).val =
      if t.val < 5 * b then 6 * (t.val / 5) + if t.val % 5 < 4 then t.val % 5 else 5
      else 6 * b + (t.val - 5 * b) := by
    intro t; dsimp only [lowIdx]; by_cases h : t.val < 5 * b <;> simp [h]
  have hlow_sm : StrictMono lowIdx := by
    intro r s hrs; show (lowIdx r).val < (lowIdx s).val
    rw [hlow_val r, hlow_val s]; have : r.val < s.val := hrs; split_ifs <;> omega
  have hlow_dec : ∀ r s : Fin (5 * b + 5), r < s → markPerm b (lowIdx s) < markPerm b (lowIdx r) := by
    intro r s hrs
    change (markVal b (lowIdx s)).val < (markVal b (lowIdx r)).val
    have hval_low : ∀ t : Fin (5 * b + 5), (markVal b (lowIdx t)).val = 5 * b + 4 - t.val := by
      intro t
      set x := lowIdx t
      by_cases ht : t.val < 5 * b
      · have hx : x.val = 6 * (t.val / 5) + if t.val % 5 < 4 then t.val % 5 else 5 := by
          dsimp only [x, lowIdx]; rw [dif_pos ht]
        dsimp only [markVal]
        rw [dif_neg (by split_ifs at hx <;> omega), dif_pos (by split_ifs at hx <;> omega)]
        dsimp only; split_ifs at hx ⊢ <;> omega
      · have hx : x.val = 6 * b + (t.val - 5 * b) := by
          dsimp only [x, lowIdx]; rw [dif_neg ht]
        dsimp only [markVal]
        rw [dif_neg (by omega), dif_neg (by omega)]
        dsimp only; omega
    rw [hval_low s, hval_low r]
    have : r.val < s.val := hrs
    omega
  have hall_low : ∀ r : Fin (5 * b + 5), ¬ isHighPos b (f (lowIdx r)) :=
    dec_subseq_all_low α (fun r => f (lowIdx r)) (hf_sm.comp hlow_sm)
      (fun r s hrs => (hf_ord _ _).mp (hlow_dec r s hrs))
  let lowPos : Fin (5 * b + 5) → Fin (8 * b + 5) := fun r =>
    if hr : r.val < 5 * b then ⟨8 * (r.val / 5) + if r.val % 5 < 4 then r.val % 5 else 5, by split_ifs <;> omega⟩
    else ⟨8 * b + (r.val - 5 * b), by omega⟩
  have hlowPos_val : ∀ t : Fin (5 * b + 5), (lowPos t).val =
      if t.val < 5 * b then 8 * (t.val / 5) + if t.val % 5 < 4 then t.val % 5 else 5
      else 8 * b + (t.val - 5 * b) := by
    intro t; dsimp only [lowPos]; by_cases h : t.val < 5 * b <;> simp [h]
  have hlowPos_sm : StrictMono lowPos := by
    intro r s hrs; show (lowPos r).val < (lowPos s).val
    rw [hlowPos_val r, hlowPos_val s]; have : r.val < s.val := hrs; split_ifs <;> omega
  have himg_eq : Finset.univ.image (f ∘ lowIdx) = Finset.univ.image lowPos := by
    have hsub1 : Finset.univ.image (f ∘ lowIdx) ⊆
        Finset.univ.filter fun x : Fin (8 * b + 5) => ¬ isHighPos b x := by
      intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      simp [hall_low r]
    have hsub2 : Finset.univ.image lowPos ⊆
        Finset.univ.filter fun x : Fin (8 * b + 5) => ¬ isHighPos b x := by
      intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [isHighPos, lowPos]; split_ifs <;> simp only [Fin.val_mk] <;> omega
    have hc1 : (Finset.univ.image (f ∘ lowIdx)).card = 5 * b + 5 := by
      rw [Finset.card_image_of_injective _ (hf_sm.comp hlow_sm).injective]; simp
    have hc2 : (Finset.univ.image lowPos).card = 5 * b + 5 := by
      rw [Finset.card_image_of_injective _ hlowPos_sm.injective]; simp
    have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [card_lowPos, hc1])
    have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [card_lowPos, hc2])
    exact heq1.trans heq2.symm
  have hlow_eq : ∀ r : Fin (5 * b + 5), f (lowIdx r) = lowPos r :=
    congrFun (strictMono_eq_of_image_eq (hf_sm.comp hlow_sm) hlowPos_sm himg_eq)
  funext p
  by_cases hp : p.val < 6 * b ∧ p.val % 6 = 4
  · set i := p.val / 6
    have hi : i < b := by omega
    have hlt1 : lowIdx ⟨5 * i + 3, by omega⟩ < p := by
      show (lowIdx ⟨5 * i + 3, by omega⟩).val < p.val
      dsimp only [lowIdx]; split_ifs <;> simp only [Fin.val_mk] <;> omega
    have hlt2 : p < lowIdx ⟨5 * i + 4, by omega⟩ := by
      show p.val < (lowIdx ⟨5 * i + 4, by omega⟩).val
      dsimp only [lowIdx]; split_ifs <;> simp only [Fin.val_mk] <;> omega
    have hf1 : (f (lowIdx ⟨5 * i + 3, by omega⟩)).val < (f p).val := hf_sm hlt1
    have hf2 : (f p).val < (f (lowIdx ⟨5 * i + 4, by omega⟩)).val := hf_sm hlt2
    rw [hlow_eq] at hf1
    rw [hlow_eq] at hf2
    ext; dsimp only [lowPos, canonMark] at hf1 hf2 ⊢
    rw [dif_pos (by omega)] at hf1
    rw [dif_pos (by omega)] at hf2
    simp only at hf1 hf2
    split_ifs at hf1 hf2 <;> omega
  · by_cases hp2 : p.val < 6 * b
    · set r : Fin (5 * b + 5) := ⟨5 * (p.val / 6) + if p.val % 6 < 4 then p.val % 6 else 4, by split_ifs <;> omega⟩
      have hrval : r.val = 5 * (p.val / 6) + if p.val % 6 < 4 then p.val % 6 else 4 := rfl
      have hpr : lowIdx r = p := by
        ext; dsimp only [lowIdx]; rw [dif_pos (by split_ifs at hrval <;> omega)]
        dsimp only; split_ifs at hrval ⊢ <;> omega
      calc f p = f (lowIdx r) := by rw [hpr]
        _ = lowPos r := hlow_eq r
        _ = canonMark b p := by
          ext; dsimp only [lowPos, canonMark]; rw [dif_pos (by split_ifs at hrval <;> omega)]
          dsimp only; split_ifs at hrval ⊢ <;> omega
    · set r : Fin (5 * b + 5) := ⟨5 * b + (p.val - 6 * b), by omega⟩
      have hrval : r.val = 5 * b + (p.val - 6 * b) := rfl
      have hpr : lowIdx r = p := by
        ext; dsimp only [lowIdx]; rw [dif_neg (by omega)]; dsimp only; omega
      calc f p = f (lowIdx r) := by rw [hpr]
        _ = lowPos r := hlow_eq r
        _ = canonMark b p := by
          ext; dsimp only [lowPos, canonMark]; rw [dif_neg (by omega)]; dsimp only; omega

lemma testVal_canonMark_low {b : ℕ} (α : Fin b → Bool × Bool) (p : Fin (6 * b + 5))
    (hp : ¬ (p.val < 6 * b ∧ p.val % 6 = 4)) :
    (testVal α (canonMark b p)).val = (markVal b p).val := by
  have hnh : ¬ isHighPos b (canonMark b p) := by dsimp [isHighPos, canonMark]; omega
  dsimp only [testVal, markVal]
  rw [dif_neg hnh, dif_neg hp]
  have hcm : (canonMark b p).val = p.val + 2 * (p.val / 6) := rfl
  simp only [hcm]
  by_cases h6 : p.val < 6 * b
  · have h8 : p.val + 2 * (p.val / 6) < 8 * b := by omega
    simp only [h8, ite_true, h6, dite_true]
    by_cases hm : p.val % 6 < 4
    · have hm8 : (p.val + 2 * (p.val / 6)) % 8 < 4 := by omega
      simp only [hm8, hm, ite_true]; omega
    · have hm8 : ¬ (p.val + 2 * (p.val / 6)) % 8 < 4 := by omega
      simp only [hm8, hm, ite_false]; omega
  · have h8 : ¬ p.val + 2 * (p.val / 6) < 8 * b := by omega
    simp only [h8, ite_false, h6, dite_false]; omega

lemma markVal_lt_D_of_not_high {b : ℕ} (p : Fin (6 * b + 5))
    (hp : ¬ (p.val < 6 * b ∧ p.val % 6 = 4)) :
    (markVal b p).val < 5 * b + 5 := by
  dsimp only [markVal]; rw [dif_neg hp]; split_ifs <;> dsimp only <;> omega

lemma canonMark_eligible {b : ℕ} (α : Fin b → Bool × Bool) :
    isEligibleMarker b (testPerm α) (canonMark b) := by
  refine ⟨⟨canonMark_strictMono b, fun p q => ?_, fun p hp q hpq => ?_⟩, fun i => ?_⟩
  · change (markVal b p).val < (markVal b q).val ↔ (testVal α (canonMark b p)).val < (testVal α (canonMark b q)).val
    by_cases hp1 : p.val < 6 * b ∧ p.val % 6 = 4 <;> by_cases hq1 : q.val < 6 * b ∧ q.val % 6 = 4
    · dsimp only [markVal, testVal, canonMark]
      have hp' : isHighPos b ⟨p.val + 2 * (p.val / 6), by omega⟩ := by dsimp [isHighPos]; omega
      have hq' : isHighPos b ⟨q.val + 2 * (q.val / 6), by omega⟩ := by dsimp [isHighPos]; omega
      rw [dif_pos hp1, dif_pos hq1, dif_pos hp', dif_pos hq']
      dsimp only
      have h1 := (bandOrder (α ⟨(p.val + 2 * (p.val / 6)) / 8, by omega⟩).1
        (α ⟨(p.val + 2 * (p.val / 6)) / 8, by omega⟩).2
        (if (p.val + 2 * (p.val / 6)) % 8 = 4 then 0 else if (p.val + 2 * (p.val / 6)) % 8 = 6 then 1 else 2)).isLt
      have h2 := (bandOrder (α ⟨(q.val + 2 * (q.val / 6)) / 8, by omega⟩).1
        (α ⟨(q.val + 2 * (q.val / 6)) / 8, by omega⟩).2
        (if (q.val + 2 * (q.val / 6)) % 8 = 4 then 0 else if (q.val + 2 * (q.val / 6)) % 8 = 6 then 1 else 2)).isLt
      have hd1 : (p.val + 2 * (p.val / 6)) / 8 = p.val / 6 := by omega
      have hd2 : (q.val + 2 * (q.val / 6)) / 8 = q.val / 6 := by omega
      by_cases heq : p.val / 6 = q.val / 6
      · have hpq : p = q := Fin.ext (by omega)
        subst hpq; simp
      · omega
    · rw [testVal_canonMark_low α q hq1]
      have hqlt := markVal_lt_D_of_not_high q hq1
      have hp_m : 5 * b + 5 ≤ (markVal b p).val := by
        dsimp only [markVal]; rw [dif_pos hp1]; dsimp only; omega
      have hp_t : 5 * b + 5 ≤ (testVal α (canonMark b p)).val :=
        (testPerm_ge_D_iff α (canonMark b p)).mpr (by dsimp [isHighPos, canonMark]; omega)
      omega
    · rw [testVal_canonMark_low α p hp1]
      have hplt := markVal_lt_D_of_not_high p hp1
      have hq_m : 5 * b + 5 ≤ (markVal b q).val := by
        dsimp only [markVal]; rw [dif_pos hq1]; dsimp only; omega
      have hq_t : 5 * b + 5 ≤ (testVal α (canonMark b q)).val :=
        (testPerm_ge_D_iff α (canonMark b q)).mpr (by dsimp [isHighPos, canonMark]; omega)
      omega
    · rw [testVal_canonMark_low α p hp1, testVal_canonMark_low α q hq1]
  · simp only [markAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp [canonMark]; omega
  · dsimp [canonMark]; omega

lemma testPerm_val_high {b : ℕ} (α : Fin b → Bool × Bool) (i : Fin b) (x : Fin (8 * b + 5)) :
    (x.val = 8 * i.val + 4 → (testPerm α x).val = 5 * b + 5 + 3 * i.val + (bandOrder (α i).1 (α i).2 0).val) ∧
    (x.val = 8 * i.val + 6 → (testPerm α x).val = 5 * b + 5 + 3 * i.val + (bandOrder (α i).1 (α i).2 1).val) ∧
    (x.val = 8 * i.val + 7 → (testPerm α x).val = 5 * b + 5 + 3 * i.val + (bandOrder (α i).1 (α i).2 2).val) := by
  have hbase : ∀ (r : Fin 3) (off : ℕ),
      (r = 0 ∧ off = 4 ∨ r = 1 ∧ off = 6 ∨ r = 2 ∧ off = 7) →
      x.val = 8 * i.val + off →
      (testPerm α x).val = 5 * b + 5 + 3 * i.val + (bandOrder (α i).1 (α i).2 r).val := by
    intro r off hro hx
    change (testVal α x).val = _
    dsimp only [testVal]
    have hcond : isHighPos b x := by
      dsimp [isHighPos]; rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [dif_pos hcond]
    dsimp only
    have hi : (⟨x.val / 8, by have := hcond.1; omega⟩ : Fin b) = i :=
      Fin.ext (show x.val / 8 = i.val by rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    have hr : (if x.val % 8 = 4 then (0 : Fin 3) else if x.val % 8 = 6 then 1 else 2) = r := by
      rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [if_pos (by omega)]
      · rw [if_neg (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]
    have hxdiv : x.val / 8 = i.val := by rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [hi, hr, hxdiv]
  exact ⟨hbase 0 4 (Or.inl ⟨rfl, rfl⟩), hbase 1 6 (Or.inr (Or.inl ⟨rfl, rfl⟩)), hbase 2 7 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

lemma gapBits_testPerm {b : ℕ} (α : Fin b → Bool × Bool) :
    gapBits b (testPerm α) (canonMark b) (canonMark_eligible α) = α := by
  funext i
  have hthr := (testPerm_val_high α i (canonMark b ⟨6 * i.val + 4, by omega⟩)).1 (by dsimp [canonMark]; omega)
  have hfirst := (testPerm_val_high α i ⟨(canonMark b ⟨6 * i.val + 5, by omega⟩).val + 1, by
    have := (canonMark_eligible α).2 i; have := (canonMark b ⟨6 * (i.val + 1), by omega⟩).isLt; omega⟩).2.1
    (by dsimp [canonMark]; omega)
  have hlast := (testPerm_val_high α i ⟨(canonMark b ⟨6 * (i.val + 1), by omega⟩).val - 1, by
    have := (canonMark b ⟨6 * (i.val + 1), by omega⟩).isLt; omega⟩).2.2
    (by dsimp [canonMark]; omega)
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [gapBits, decide_eq_true_iff, Fin.lt_def]
    rw [hthr, hfirst, Nat.add_lt_add_iff_left]
    exact bandOrder_lt_fillL (α i).1 (α i).2
  · apply Bool.eq_iff_iff.mpr
    simp only [gapBits, decide_eq_true_iff, Fin.lt_def]
    rw [hthr, hlast, Nat.add_lt_add_iff_left]
    exact bandOrder_lt_fillR (α i).1 (α i).2

lemma statS_testPerm {b : ℕ} (hb : 3 ≤ b) (α : Fin b → Bool × Bool) :
    statS hb (8 * b + 5) (testPerm α) = hbTable hb α := by
  unfold statS
  have hfilt : Finset.univ.filter (isEligibleMarker b (testPerm α)) = {canonMark b} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hf; exact marker_unique_in_testPerm α f hf.1.1 hf.1.2.1
    · rintro rfl; exact canonMark_eligible α
  rw [hfilt, Finset.sum_singleton, dif_pos (canonMark_eligible α), gapBits_testPerm]

lemma statS_zero_of_lt {b : ℕ} (hb : 3 ≤ b) {n : ℕ} (hn : n < 7 * b + 5) (w : Perm n) :
    statS hb n w = 0 := by
  unfold statS
  refine Finset.sum_eq_zero fun f hf => ?_
  exfalso
  have hel : isEligibleMarker b w f := (Finset.mem_filter.mp hf).2
  have hlb : ∀ m (hm : m < 6 * b + 5), m + m / 6 ≤ (f ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hsm : (f ⟨m, by omega⟩).val < (f ⟨m + 1, hm⟩).val := hel.1.1 (Fin.mk_lt_mk.mpr (by omega))
      by_cases h5 : m % 6 = 5
      · have hi : m / 6 < b := by omega
        have hel_i := hel.2 ⟨m / 6, hi⟩
        have e1 : (⟨6 * (m / 6) + 5, by omega⟩ : Fin (6 * b + 5)) = ⟨m, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_mk]; omega)
        have e2 : (⟨6 * (m / 6 + 1), by omega⟩ : Fin (6 * b + 5)) = ⟨m + 1, hm⟩ :=
          Fin.ext (by simp only [Fin.val_mk]; omega)
        rw [e1, e2] at hel_i
        omega
      · omega
  have hlast := hlb (6 * b + 4) (by omega)
  have hlt := (f ⟨6 * b + 4, by omega⟩).isLt
  omega

def choosePos {b : ℕ} (σ : Fin b → Bool) (x : Fin (7 * b + 5)) : Fin (8 * b + 5) :=
  if h6 : x.val % 7 = 6 then
    let i : Fin b := ⟨x.val / 7, by omega⟩
    ⟨8 * i.val + if σ i then 7 else 6, by have := i.isLt; split_ifs <;> omega⟩
  else
    ⟨8 * (x.val / 7) + x.val % 7, by omega⟩

lemma choosePos_strictMono {b : ℕ} (σ : Fin b → Bool) : StrictMono (choosePos σ) := by
  intro x y hxy
  show (choosePos σ x).val < (choosePos σ y).val
  have : x.val < y.val := hxy
  dsimp only [choosePos]
  by_cases hx : x.val % 7 = 6 <;> by_cases hy : y.val % 7 = 6
  · rw [dif_pos hx, dif_pos hy]; dsimp only; split_ifs <;> omega
  · rw [dif_pos hx, dif_neg hy]; dsimp only; split_ifs <;> omega
  · rw [dif_neg hx, dif_pos hy]; dsimp only; split_ifs <;> omega
  · rw [dif_neg hx, dif_neg hy]; dsimp only; omega

lemma choosePos_injective {b : ℕ} : Function.Injective (choosePos (b := b)) := by
  intro σ₁ σ₂ heq
  funext i
  have hx := congrArg Fin.val (congrFun heq ⟨7 * i.val + 6, by omega⟩)
  have h6 : (7 * i.val + 6) % 7 = 6 := by omega
  have hi : (⟨(7 * i.val + 6) / 7, by omega⟩ : Fin b) = i := Fin.ext (by simp only [Fin.val_mk]; omega)
  dsimp only [choosePos] at hx
  rw [dif_pos h6, dif_pos h6] at hx
  simp only [Fin.val_mk] at hx
  rw [hi] at hx
  cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all

def mkCyl {b : ℕ} (σ β : Fin b → Bool) : Fin b → Fin 4 :=
  fun i =>
    match σ i, β i with
    | false, false => 0
    | false, true  => 1
    | true,  false => 2
    | true,  true  => 3

lemma inCylB_mkCyl_iff {b : ℕ} (σ β : Fin b → Bool) (α : Fin b → Bool × Bool) :
    inCylB (mkCyl σ β) α ↔ ∀ i : Fin b, (if σ i then (α i).2 else (α i).1) = β i := by
  constructor
  · intro h i
    have hi := h i
    dsimp [mkCyl] at hi
    cases hσ : σ i <;> cases hβ : β i <;> cases ha : (α i).1 <;> cases hb : (α i).2 <;>
      simp_all [litHolds]
  · intro h i
    have hi := h i
    dsimp [mkCyl]
    cases hσ : σ i <;> cases hβ : β i <;> cases ha : (α i).1 <;> cases hb : (α i).2 <;>
      simp_all [litHolds]

def selOrderPerm {b : ℕ} (β : Fin b → Bool) (x y : Fin (7 * b + 5)) : Prop :=
  if hx : x.val < 7 * b ∧ (x.val % 7 = 4 ∨ x.val % 7 = 6) then
    if hy : y.val < 7 * b ∧ (y.val % 7 = 4 ∨ y.val % 7 = 6) then
      if x.val / 7 = y.val / 7 then
        (x.val % 7 = 4 ∧ y.val % 7 = 6 ∧ β ⟨x.val / 7, by omega⟩ = true) ∨
        (x.val % 7 = 6 ∧ y.val % 7 = 4 ∧ β ⟨x.val / 7, by omega⟩ = false)
      else
        x.val / 7 < y.val / 7
    else False
  else
    if hy : y.val < 7 * b ∧ (y.val % 7 = 4 ∨ y.val % 7 = 6) then
      True
    else
      y.val < x.val

lemma testPerm_choosePos_lt_iff {b : ℕ} (α : Fin b → Bool × Bool) (σ : Fin b → Bool)
    (x y : Fin (7 * b + 5)) :
    testPerm α (choosePos σ x) < testPerm α (choosePos σ y) ↔
      selOrderPerm (fun i => if σ i then (α i).2 else (α i).1) x y := by
  change (testVal α (choosePos σ x)).val < (testVal α (choosePos σ y)).val ↔ _
  dsimp only [selOrderPerm]
  by_cases hx : x.val < 7 * b ∧ (x.val % 7 = 4 ∨ x.val % 7 = 6) <;>
    by_cases hy : y.val < 7 * b ∧ (y.val % 7 = 4 ∨ y.val % 7 = 6)
  · rw [dif_pos hx, dif_pos hy]
    have hx_high : isHighPos b (choosePos σ x) := by
      dsimp only [isHighPos, choosePos]; split_ifs <;> simp only [Fin.val_mk] <;> omega
    have hy_high : isHighPos b (choosePos σ y) := by
      dsimp only [isHighPos, choosePos]; split_ifs <;> simp only [Fin.val_mk] <;> omega
    have hx_div : (choosePos σ x).val / 8 = x.val / 7 := by
      dsimp only [choosePos]; split_ifs <;> simp only [Fin.val_mk] <;> omega
    have hy_div : (choosePos σ y).val / 8 = y.val / 7 := by
      dsimp only [choosePos]; split_ifs <;> simp only [Fin.val_mk] <;> omega
    by_cases hband : x.val / 7 = y.val / 7
    · rw [if_pos hband]
      set i : Fin b := ⟨x.val / 7, by omega⟩
      dsimp only [testVal]
      rw [dif_pos hx_high, dif_pos hy_high]
      simp only [Fin.val_mk]
      have hi1 : (⟨(choosePos σ x).val / 8, by have := hx_high.1; omega⟩ : Fin b) = i := Fin.ext hx_div
      have hi2 : (⟨(choosePos σ y).val / 8, by have := hy_high.1; omega⟩ : Fin b) = i :=
        Fin.ext (hy_div.trans hband.symm)
      rw [hi1, hi2, hx_div, hy_div, hband, Nat.add_lt_add_iff_left]
      rcases hx.2 with hx4 | hx6 <;> rcases hy.2 with hy4 | hy6
      · have hxy : x = y := Fin.ext (by omega)
        subst hxy; simp [hx4]
      · have hr1 : (if (choosePos σ x).val % 8 = 4 then (0 : Fin 3)
            else if (choosePos σ x).val % 8 = 6 then 1 else 2) = 0 := by
          have : (choosePos σ x).val % 8 = 4 := by
            dsimp only [choosePos]; rw [dif_neg (by omega)]; dsimp only; omega
          rw [if_pos this]
        rw [hr1]
        simp [hx4, hy6]
        have hi_y : (⟨y.val / 7, by omega⟩ : Fin b) = i := Fin.ext hband.symm
        cases hσ : σ i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hr2 : (if (choosePos σ y).val % 8 = 4 then (0 : Fin 3)
              else if (choosePos σ y).val % 8 = 6 then 1 else 2) = 1 := by
            have : (choosePos σ y).val % 8 = 6 := by
              dsimp only [choosePos]; rw [dif_pos hy6]; dsimp only; rw [hi_y, hσ]; simp
            rw [if_neg (by omega), if_pos this]
          rw [hr2]; exact bandOrder_lt_fillL (α i).1 (α i).2
        · simp only [↓reduceIte]
          have hr2 : (if (choosePos σ y).val % 8 = 4 then (0 : Fin 3)
              else if (choosePos σ y).val % 8 = 6 then 1 else 2) = 2 := by
            have : (choosePos σ y).val % 8 = 7 := by
              dsimp only [choosePos]; rw [dif_pos hy6]; dsimp only; rw [hi_y, hσ]; simp
            rw [if_neg (by omega), if_neg (by omega)]
          rw [hr2]; exact bandOrder_lt_fillR (α i).1 (α i).2
      · have hr2 : (if (choosePos σ y).val % 8 = 4 then (0 : Fin 3)
            else if (choosePos σ y).val % 8 = 6 then 1 else 2) = 0 := by
          have : (choosePos σ y).val % 8 = 4 := by
            dsimp only [choosePos]; rw [dif_neg (by omega)]; dsimp only; omega
          rw [if_pos this]
        rw [hr2]
        simp [hx6, hy4]
        have hi_x : (⟨x.val / 7, by omega⟩ : Fin b) = i := rfl
        cases hσ : σ i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hr1 : (if (choosePos σ x).val % 8 = 4 then (0 : Fin 3)
              else if (choosePos σ x).val % 8 = 6 then 1 else 2) = 1 := by
            have : (choosePos σ x).val % 8 = 6 := by
              dsimp only [choosePos]; rw [dif_pos hx6]; dsimp only; rw [hi_x, hσ]; simp
            rw [if_neg (by omega), if_pos this]
          rw [hr1]; cases (α i).1 <;> cases (α i).2 <;> decide
        · simp only [↓reduceIte]
          have hr1 : (if (choosePos σ x).val % 8 = 4 then (0 : Fin 3)
              else if (choosePos σ x).val % 8 = 6 then 1 else 2) = 2 := by
            have : (choosePos σ x).val % 8 = 7 := by
              dsimp only [choosePos]; rw [dif_pos hx6]; dsimp only; rw [hi_x, hσ]; simp
            rw [if_neg (by omega), if_neg (by omega)]
          rw [hr1]; cases (α i).1 <;> cases (α i).2 <;> decide
      · have hxy : x = y := Fin.ext (by omega)
        subst hxy; simp [hx6]
    · rw [if_neg hband]
      have h1 : x.val / 7 < y.val / 7 ∨ y.val / 7 < x.val / 7 := by omega
      rcases h1 with hlt | hgt
      · simp only [hlt, iff_true]
        exact testPerm_band_lt α (choosePos σ x) (choosePos σ y) hx_high hy_high (by omega)
      · simp only [not_lt_of_gt hgt, iff_false]
        exact not_lt_of_gt (testPerm_band_lt α (choosePos σ y) (choosePos σ x) hy_high hx_high (by omega))
  · rw [dif_pos hx, dif_neg hy, iff_false]
    have hx_high : isHighPos b (choosePos σ x) := by
      dsimp only [isHighPos, choosePos]; split_ifs <;> simp only [Fin.val_mk] <;> omega
    have hy_low : ¬ isHighPos b (choosePos σ y) := by
      dsimp only [isHighPos, choosePos]; split_ifs <;> simp only [Fin.val_mk] <;> omega
    have h1 : 5 * b + 5 ≤ (testPerm α (choosePos σ x)).val := (testPerm_ge_D_iff α (choosePos σ x)).mpr hx_high
    have h2 : (testPerm α (choosePos σ y)).val < 5 * b + 5 := by
      by_contra hge; exact hy_low ((testPerm_ge_D_iff α (choosePos σ y)).mp (by omega))
    change ¬ ((testPerm α (choosePos σ x)).val < (testPerm α (choosePos σ y)).val)
    omega
  · rw [dif_neg hx, dif_pos hy, iff_true]
    have hx_low : ¬ isHighPos b (choosePos σ x) := by
      dsimp only [isHighPos, choosePos]; split_ifs <;> simp only [Fin.val_mk] <;> omega
    have hy_high : isHighPos b (choosePos σ y) := by
      dsimp only [isHighPos, choosePos]; split_ifs <;> simp only [Fin.val_mk] <;> omega
    have h1 : (testPerm α (choosePos σ x)).val < 5 * b + 5 := by
      by_contra hge; exact hx_low ((testPerm_ge_D_iff α (choosePos σ x)).mp (by omega))
    have h2 : 5 * b + 5 ≤ (testPerm α (choosePos σ y)).val := (testPerm_ge_D_iff α (choosePos σ y)).mpr hy_high
    change (testPerm α (choosePos σ x)).val < (testPerm α (choosePos σ y)).val
    omega
  · rw [dif_neg hx, dif_neg hy]
    have hx6 : x.val % 7 ≠ 6 := by omega
    have hy6 : y.val % 7 ≠ 6 := by omega
    have hx_low : ¬ isHighPos b (choosePos σ x) := by
      dsimp only [isHighPos, choosePos]; rw [dif_neg hx6]; simp only [Fin.val_mk]; omega
    have hy_low : ¬ isHighPos b (choosePos σ y) := by
      dsimp only [isHighPos, choosePos]; rw [dif_neg hy6]; simp only [Fin.val_mk]; omega
    have hxval : (choosePos σ x).val = 8 * (x.val / 7) + x.val % 7 := by
      dsimp only [choosePos]; rw [dif_neg hx6]
    have hyval : (choosePos σ y).val = 8 * (y.val / 7) + y.val % 7 := by
      dsimp only [choosePos]; rw [dif_neg hy6]
    have hx4 : x.val < 7 * b → x.val % 7 ≠ 4 := fun h h4 => hx ⟨h, Or.inl h4⟩
    have hy4 : y.val < 7 * b → y.val % 7 ≠ 4 := fun h h4 => hy ⟨h, Or.inl h4⟩
    have hxdiv : (8 * (x.val / 7) + x.val % 7) / 8 = x.val / 7 := by omega
    have hxmod : (8 * (x.val / 7) + x.val % 7) % 8 = x.val % 7 := by omega
    have hydiv : (8 * (y.val / 7) + y.val % 7) / 8 = y.val / 7 := by omega
    have hymod : (8 * (y.val / 7) + y.val % 7) % 8 = y.val % 7 := by omega
    dsimp only [testVal]
    rw [dif_neg hx_low, dif_neg hy_low]
    simp only [hxval, hyval]
    by_cases hx8 : 8 * (x.val / 7) + x.val % 7 < 8 * b <;> by_cases hy8 : 8 * (y.val / 7) + y.val % 7 < 8 * b
    · simp only [hx8, hy8, ite_true, hxdiv, hxmod, hydiv, hymod]
      have := hx4 (by omega); have := hy4 (by omega)
      split_ifs <;> omega
    · simp only [hx8, hy8, ite_true, ite_false, hxdiv, hxmod]
      have := hx4 (by omega)
      split_ifs <;> omega
    · simp only [hx8, hy8, ite_true, ite_false, hydiv, hymod]
      have := hy4 (by omega)
      split_ifs <;> omega
    · simp only [hx8, hy8, ite_false]; omega

lemma no_nat_pattern_expr {b : ℕ} (hb : 3 ≤ b) :
    ¬ ∃ l' : List (Pattern (7 * b + 5)), ∀ n (w : Perm n), evaluate l' w = statS hb n w := by
  rintro ⟨l', hl'⟩
  have hall_len : ∀ P ∈ l', P.1.val = 7 * b + 5 := by
    intro P hP
    by_contra hne
    have hlt : P.1.val < 7 * b + 5 := by have := P.1.isLt; omega
    have hev := hl' P.1.val P.2.1
    rw [statS_zero_of_lt hb hlt] at hev
    have hpos : 0 < evaluate l' P.2.1 := by
      unfold evaluate
      have hmem_map : (Finset.univ.filter (fitsPattern P.2.1 P.2.2 P.2.1)).card ∈
          l'.map (fun p => (Finset.univ.filter (fitsPattern p.2.1 p.2.2 P.2.1)).card) :=
        List.mem_map_of_mem hP
      have hle := List.le_sum_of_mem hmem_map
      have hid : fitsPattern P.2.1 P.2.2 P.2.1 id := ⟨strictMono_id, fun _ _ => Iff.rfl, fun _ _ _ h => h⟩
      have hcard_pos : 0 < (Finset.univ.filter (fitsPattern P.2.1 P.2.2 P.2.1)).card :=
        Finset.card_pos.mpr ⟨id, by simp [hid]⟩
      omega
    omega
  have hocc_eq_choosePos : ∀ (P : Pattern (7 * b + 5)), P ∈ l' →
      ∀ (q : Perm (7 * b + 5)) (a : Finset (Fin (7 * b + 5))),
      P = ⟨⟨7 * b + 5, Nat.lt_succ_self _⟩, (q, a)⟩ →
      ∀ (α : Fin b → Bool × Bool) (g : Fin (7 * b + 5) → Fin (8 * b + 5)),
      fitsPattern q a (testPerm α) g → ∃ σ : Fin b → Bool, g = choosePos σ := by
    intro P hP q a hPeq α g hfit
    let w₀ : Perm (7 * b + 5) := stdPerm (fun x => testPerm α (g x)) ((testPerm α).injective.comp hfit.1.injective)
    have hq_eq_w₀ : q = w₀ := stdPerm_unique (g := fun x => testPerm α (g x))
      ((testPerm α).injective.comp hfit.1.injective) q hfit.2.1
    have hfit_w₀ : fitsPattern q a w₀ id := by
      refine ⟨strictMono_id, fun x y => by rw [hq_eq_w₀]; rfl, fun _ _ _ h => h⟩
    have hcard_pos : 0 < (Finset.univ.filter (fitsPattern q a w₀)).card :=
      Finset.card_pos.mpr ⟨id, by simp [hfit_w₀]⟩
    have hev_pos : 0 < statS hb (7 * b + 5) w₀ := by
      rw [← hl' (7 * b + 5) w₀]
      unfold evaluate
      subst hPeq
      have hmem_map : (Finset.univ.filter (fitsPattern q a w₀)).card ∈
          l'.map (fun p => (Finset.univ.filter (fitsPattern p.2.1 p.2.2 w₀)).card) :=
        List.mem_map_of_mem (f := fun p : Pattern (7 * b + 5) =>
          (Finset.univ.filter (fitsPattern p.2.1 p.2.2 w₀)).card) hP
      have := List.le_sum_of_mem hmem_map
      omega
    have hex_el : ∃ f₀ : Fin (6 * b + 5) → Fin (7 * b + 5), isEligibleMarker b w₀ f₀ := by
      by_contra hnone
      push Not at hnone
      have h0 : statS hb (7 * b + 5) w₀ = 0 := by
        unfold statS
        refine Finset.sum_eq_zero fun f₀ hf₀ => absurd (Finset.mem_filter.mp hf₀).2 (hnone f₀)
      omega
    obtain ⟨f₀, hf₀⟩ := hex_el
    have hgf : (fun p => g (f₀ p)) = canonMark b := by
      apply marker_unique_in_testPerm α (fun p => g (f₀ p)) (hfit.1.comp hf₀.1.1)
      intro p₁ p₂
      exact (hf₀.1.2.1 p₁ p₂).trans
        (stdPerm_lt_iff (g := fun x => testPerm α (g x)) ((testPerm α).injective.comp hfit.1.injective) _ _)
    have hf₀_eq : f₀ = markToExt b := by
      have hlb : ∀ m (hm : m < 6 * b + 5), m + m / 6 ≤ (f₀ ⟨m, hm⟩).val := by
        intro m
        induction m with
        | zero => intro _; exact Nat.zero_le _
        | succ m ih =>
          intro hm
          have hih := ih (by omega)
          have hsm : (f₀ ⟨m, by omega⟩).val < (f₀ ⟨m + 1, hm⟩).val := hf₀.1.1 (Fin.mk_lt_mk.mpr (by omega))
          by_cases h5 : m % 6 = 5
          · have hi : m / 6 < b := by omega
            have hel_i := hf₀.2 ⟨m / 6, hi⟩
            have e1 : (⟨6 * (m / 6) + 5, by omega⟩ : Fin (6 * b + 5)) = ⟨m, by omega⟩ :=
              Fin.ext (by simp only [Fin.val_mk]; omega)
            have e2 : (⟨6 * (m / 6 + 1), by omega⟩ : Fin (6 * b + 5)) = ⟨m + 1, hm⟩ :=
              Fin.ext (by simp only [Fin.val_mk]; omega)
            rw [e1, e2] at hel_i
            omega
          · omega
      have hub : ∀ p : Fin (6 * b + 5), (f₀ p).val ≤ p.val + p.val / 6 := by
        intro p
        have hstep : ∀ t : ℕ, ∀ x y : Fin (6 * b + 5), y.val = x.val + t →
            (f₀ x).val + (y.val + y.val / 6 - (x.val + x.val / 6)) ≤ (f₀ y).val := by
          intro t
          induction t with
          | zero => intro x y h; rw [Fin.ext h]; omega
          | succ t ih =>
            intro x y h
            let z : Fin (6 * b + 5) := ⟨x.val + t, by omega⟩
            have hz : z.val = x.val + t := rfl
            have h1 := ih x z rfl
            have hsm : (f₀ z).val < (f₀ y).val := hf₀.1.1 (Fin.mk_lt_mk.mpr (by omega))
            by_cases h5 : z.val % 6 = 5
            · have hi : z.val / 6 < b := by omega
              have hel_i := hf₀.2 ⟨z.val / 6, hi⟩
              have e1 : (⟨6 * (z.val / 6) + 5, by omega⟩ : Fin (6 * b + 5)) = z :=
                Fin.ext (by dsimp only; omega)
              have e2 : (⟨6 * (z.val / 6 + 1), by omega⟩ : Fin (6 * b + 5)) = y :=
                Fin.ext (by dsimp only; omega)
              rw [e1, e2] at hel_i
              omega
            · omega
        have h1 := hstep (6 * b + 4 - p.val) p ⟨6 * b + 4, by omega⟩ (by dsimp only; omega)
        have hlt := (f₀ ⟨6 * b + 4, by omega⟩).isLt
        dsimp only at h1
        omega
      funext p; ext; dsimp [markToExt]
      have h1 := hlb p.val p.isLt; rw [Fin.eta] at h1
      have h2 := hub p; omega
    have hg_mark : ∀ p : Fin (6 * b + 5), g (markToExt b p) = canonMark b p := by
      intro p; rw [← hf₀_eq]; exact congrFun hgf p
    have hg_gap : ∀ i : Fin b, (g ⟨7 * i.val + 6, by omega⟩).val = 8 * i.val + 6 ∨
        (g ⟨7 * i.val + 6, by omega⟩).val = 8 * i.val + 7 := by
      intro i
      have h1 : (g ⟨7 * i.val + 5, by omega⟩).val < (g ⟨7 * i.val + 6, by omega⟩).val :=
        hfit.1 (Fin.mk_lt_mk.mpr (by omega))
      have h2 : (g ⟨7 * i.val + 6, by omega⟩).val < (g ⟨7 * (i.val + 1), by omega⟩).val :=
        hfit.1 (Fin.mk_lt_mk.mpr (by omega))
      have e1 : markToExt b ⟨6 * i.val + 5, by omega⟩ = ⟨7 * i.val + 5, by omega⟩ :=
        Fin.ext (by dsimp [markToExt]; omega)
      have e2 : markToExt b ⟨6 * (i.val + 1), by omega⟩ = ⟨7 * (i.val + 1), by omega⟩ :=
        Fin.ext (by dsimp [markToExt]; omega)
      rw [← e1, hg_mark] at h1
      rw [← e2, hg_mark] at h2
      dsimp [canonMark] at h1 h2; omega
    refine ⟨fun i => decide ((g ⟨7 * i.val + 6, by omega⟩).val = 8 * i.val + 7), ?_⟩
    funext x
    by_cases h6 : x.val % 7 = 6
    · ext; dsimp only [choosePos]; rw [dif_pos h6]
      have hx_eq : x = ⟨7 * (x.val / 7) + 6, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hgx : (g x).val = (g ⟨7 * (x.val / 7) + 6, by omega⟩).val :=
        congrArg (fun u => (g u).val) hx_eq
      rcases hg_gap ⟨x.val / 7, by omega⟩ with hlo | hhi
      · simp [hgx, hlo]
      · simp [hgx, hhi]
    · have hp_lt : 6 * (x.val / 7) + x.val % 7 < 6 * b + 5 := by omega
      have hmx : markToExt b ⟨6 * (x.val / 7) + x.val % 7, hp_lt⟩ = x :=
        Fin.ext (by dsimp [markToExt]; omega)
      calc g x = g (markToExt b ⟨6 * (x.val / 7) + x.val % 7, hp_lt⟩) := by rw [hmx]
        _ = canonMark b ⟨6 * (x.val / 7) + x.val % 7, hp_lt⟩ := hg_mark _
        _ = choosePos _ x := by
          ext; dsimp only [canonMark, choosePos]; rw [dif_neg h6]; dsimp only; omega
  have hsingle_cyl : ∀ P ∈ l', ∃ coeffP : (Fin b → Fin 4) → ℕ,
      ∀ α : Fin b → Bool × Bool,
        (Finset.univ.filter (fitsPattern P.2.1 P.2.2 (testPerm α))).card =
          ∑ c : Fin b → Fin 4, if inCylB c α then coeffP c else 0 := by
    intro P hP
    have hlen : P.1.val = 7 * b + 5 := hall_len P hP
    rcases P with ⟨⟨k, hk⟩, ⟨q, a⟩⟩
    dsimp only at hlen
    subst hlen
    let goodPair (σ β : Fin b → Bool) : Prop :=
      ValidPos a (choosePos σ) ∧ ∀ x y : Fin (7 * b + 5), q x < q y ↔ selOrderPerm β x y
    let coeffP : (Fin b → Fin 4) → ℕ := fun c =>
      (Finset.univ.filter fun p : (Fin b → Bool) × (Fin b → Bool) =>
        mkCyl p.1 p.2 = c ∧ goodPair p.1 p.2).card
    refine ⟨coeffP, fun α => ?_⟩
    have hcard_σ : (Finset.univ.filter (fitsPattern q a (testPerm α))).card =
        (Finset.univ.filter fun σ : Fin b → Bool =>
          goodPair σ (fun i => if σ i then (α i).2 else (α i).1)).card := by
      symm
      refine Finset.card_bij (fun σ _ => choosePos σ) ?_ (fun _ _ _ _ h => choosePos_injective h) ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodPair] at hσ ⊢
        refine ⟨hσ.1.1, fun x y => (hσ.2 x y).trans (testPerm_choosePos_lt_iff α σ x y).symm, hσ.1.2⟩
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        obtain ⟨σ, rfl⟩ := hocc_eq_choosePos _ hP q a rfl α g hg
        refine ⟨σ, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodPair]
        exact ⟨⟨hg.1, hg.2.2⟩, fun x y => (hg.2.1 x y).trans (testPerm_choosePos_lt_iff α σ x y)⟩
    rw [hcard_σ]
    have hrhs : (∑ c : Fin b → Fin 4, if inCylB c α then coeffP c else 0) =
        (Finset.univ.filter fun p : (Fin b → Bool) × (Fin b → Bool) =>
          inCylB (mkCyl p.1 p.2) α ∧ goodPair p.1 p.2).card := by
      dsimp only [coeffP]
      have h1 : ∀ c : Fin b → Fin 4,
          (if inCylB c α then
            (Finset.univ.filter fun p : (Fin b → Bool) × (Fin b → Bool) =>
              mkCyl p.1 p.2 = c ∧ goodPair p.1 p.2).card
          else 0) =
          (Finset.univ.filter fun p : (Fin b → Bool) × (Fin b → Bool) =>
            mkCyl p.1 p.2 = c ∧ inCylB (mkCyl p.1 p.2) α ∧ goodPair p.1 p.2).card := by
        intro c
        by_cases hc : inCylB c α
        · rw [if_pos hc]; congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨rfl, hg⟩; exact ⟨rfl, hc, hg⟩
          · rintro ⟨rfl, _, hg⟩; exact ⟨rfl, hg⟩
        · rw [if_neg hc]; symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _; rintro ⟨rfl, hin, _⟩; exact hc hin
      simp_rw [h1]
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin b → Fin 4)) : Set (Fin b → Fin 4))
          (fun c => Finset.univ.filter fun p : (Fin b → Bool) × (Fin b → Bool) =>
            mkCyl p.1 p.2 = c ∧ inCylB (mkCyl p.1 p.2) α ∧ goodPair p.1 p.2) := by
        intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.symm.trans h2.1)
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext p; simp
    rw [hrhs]
    refine Finset.card_bij (fun σ _ => (σ, fun i => if σ i then (α i).2 else (α i).1)) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨(inCylB_mkCyl_iff σ _ α).mpr fun _ => rfl, hσ⟩
    · intro σ₁ _ σ₂ _ h; exact congrArg Prod.fst h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp2 : p.2 = fun i => if p.1 i then (α i).2 else (α i).1 := by
        funext i; exact ((inCylB_mkCyl_iff p.1 p.2 α).mp hp.1 i).symm
      refine ⟨p.1, ?_, Prod.ext rfl hp2.symm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hp2]; exact hp.2
  have hlist_cyl : ∀ (ls : List (Pattern (7 * b + 5))), (∀ P ∈ ls, P ∈ l') →
      ∃ coeffL : (Fin b → Fin 4) → ℕ, ∀ α : Fin b → Bool × Bool,
        evaluate ls (testPerm α) = ∑ c : Fin b → Fin 4, if inCylB c α then coeffL c else 0 := by
    intro ls
    induction ls with
    | nil =>
      intro _; refine ⟨fun _ => 0, fun _ => by simp [evaluate]⟩
    | cons P t ih =>
      intro hsub
      obtain ⟨cP, hcP⟩ := hsingle_cyl P (hsub P (List.mem_cons_self ..))
      obtain ⟨ct, hct⟩ := ih fun Q hQ => hsub Q (List.mem_cons_of_mem P hQ)
      refine ⟨fun c => cP c + ct c, fun α => ?_⟩
      change (Finset.univ.filter (fitsPattern P.2.1 P.2.2 (testPerm α))).card +
          evaluate t (testPerm α) = _
      rw [hcP α, hct α, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by dsimp only; split_ifs <;> omega
  obtain ⟨coeffL, hcoeffL⟩ := hlist_cyl l' fun _ h => h
  apply no_nat_decomp_hbTable hb
  refine ⟨coeffL, fun α => ?_⟩
  rw [← hcoeffL α, hl' (8 * b + 5) (testPerm α), statS_testPerm hb α]

/-! ## Section 6: Polynomial mean of degree `j = b + 1` -/

lemma choose_eq_poly_eval (d k n : ℕ) (hk : k ≤ d) (hdn : d ≤ n) :
    (Nat.choose (n - (d - k)) k : ℚ) =
      (1 / (k.factorial : ℚ)) *
        ∏ r ∈ Finset.range k, ((n : ℚ) - ((d - k + r : ℕ) : ℚ)) := by
  set M := n - (d - k)
  have hkM : k ≤ M := by omega
  have h1_nat : M.choose k * k.factorial * (M - k).factorial = M.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkM
  have h1 : (M.choose k : ℚ) * (k.factorial : ℚ) * ((M - k).factorial : ℚ) = (M.factorial : ℚ) := by
    exact_mod_cast h1_nat
  have h2 : ((M - k).factorial : ℚ) * ∏ r ∈ Finset.range k, ((n : ℚ) - ((d - k + r : ℕ) : ℚ)) =
      (M.factorial : ℚ) := by
    have hgen : ∀ m : ℕ, m ≤ k →
        ((M - m).factorial : ℚ) * ∏ r ∈ Finset.range m, ((n : ℚ) - ((d - k + r : ℕ) : ℚ)) =
          (M.factorial : ℚ) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.prod_range_succ]
        have hle : d - k + m ≤ n := by omega
        have hsub : M - m = n - (d - k + m) := by omega
        have hstep : M - m = (M - (m + 1)) + 1 := by omega
        have hfac : ((M - (m + 1)).factorial : ℚ) * ((n : ℚ) - ((d - k + m : ℕ) : ℚ)) =
            ((M - m).factorial : ℚ) := by
          have hqsub : ((n : ℚ) - ((d - k + m : ℕ) : ℚ)) = ((M - m : ℕ) : ℚ) := by
            rw [← Nat.cast_sub hle, hsub]
          rw [hqsub, hstep, Nat.factorial_succ, Nat.cast_mul, mul_comm]
        calc ((M - (m + 1)).factorial : ℚ) *
              ((∏ r ∈ Finset.range m, ((n : ℚ) - ((d - k + r : ℕ) : ℚ))) *
                ((n : ℚ) - ((d - k + m : ℕ) : ℚ)))
            = (((M - (m + 1)).factorial : ℚ) * ((n : ℚ) - ((d - k + m : ℕ) : ℚ))) *
                ∏ r ∈ Finset.range m, ((n : ℚ) - ((d - k + r : ℕ) : ℚ)) := by ring
          _ = ((M - m).factorial : ℚ) * ∏ r ∈ Finset.range m, ((n : ℚ) - ((d - k + r : ℕ) : ℚ)) := by rw [hfac]
          _ = (M.factorial : ℚ) := ih (by omega)
    exact hgen k le_rfl
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk0 : ((M - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M - k))
  have hq : (M.choose k : ℚ) * (k.factorial : ℚ) =
      ∏ r ∈ Finset.range k, ((n : ℚ) - ((d - k + r : ℕ) : ℚ)) := by
    apply mul_right_cancel₀ hmk0
    rw [h1, mul_comm _ ((M - k).factorial : ℚ), h2]
  rw [one_div, inv_mul_eq_div, eq_div_iff hk0]
  exact hq

theorem main (b : ℕ) (hb : 3 ≤ b) :
    ∃ (s : Stat) (p : Polynomial ℚ) (l : List (Pattern (7 * b + 5))),
      p.natDegree = b + 1 ∧
      (∀ᶠ n : ℕ in atTop, mean s n = p.eval (n : ℚ)) ∧
      (∀ n (w : Perm n), evaluate l w = 2 * s n w) ∧
      ¬ ∃ l' : List (Pattern (7 * b + 5)), ∀ n (w : Perm n), evaluate l' w = s n w := by
  set d := 7 * b + 5
  set k := b + 1
  let s : Stat := statS hb
  let l : List (Pattern d) := fullPatternList b
  have hd_pos : 0 < d := by omega
  have hkd : k ≤ d := by omega
  have hl_prop : ∀ P ∈ l,
      ∃ (q : Perm d) (a : Finset (Fin d)),
        P = ⟨⟨d, Nat.lt_succ_self d⟩, (q, a)⟩ ∧ a.card = 6 * b + 4 ∧ ∀ x ∈ a, x.val + 1 < d := by
    intro P hP
    dsimp [l, fullPatternList] at hP
    rw [List.mem_flatten] at hP
    obtain ⟨sub, hsub, hPsub⟩ := hP
    rw [List.mem_map] at hsub
    obtain ⟨c₀, _, rfl⟩ := hsub
    dsimp [cylPatternList] at hPsub
    rw [List.mem_map] at hPsub
    obtain ⟨q, _, rfl⟩ := hPsub
    exact ⟨q, extAdj (extCyl (b := b) c₀), rfl, extAdj_card _, extAdj_last _⟩
  have hl_pos : 0 < l.length := by
    have h6 : statS hb (8 * b + 5) (testPerm (lift3 (b := b) 6)) = 1 := by
      rw [statS_testPerm hb]
      have htail : ∀ i : Fin b, 3 ≤ i.val → (lift3 (b := b) 6 i).1 = false := by
        intro i hi; simp [lift3, show ¬ i.val < 3 by omega]
      unfold hbTable; rw [if_pos htail, proj3_lift3, hTable_six]
    have hev : evaluate l (testPerm (lift3 (b := b) 6)) = 2 := by
      rw [evaluate_fullPatternList hb, h6]
    by_contra h0
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hev; simp [evaluate] at hev
  let leadC : ℚ := (l.length : ℚ) / (2 * (d.factorial : ℚ) * (k.factorial : ℚ))
  have hlead_ne : leadC ≠ 0 := by
    dsimp [leadC]
    have h1 : (l.length : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have h3 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    positivity
  let prodPoly : Polynomial ℚ := ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C ((d - k + r : ℕ) : ℚ))
  have hprod_deg : prodPoly.natDegree = k := by
    dsimp [prodPoly]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]; simp
  let p : Polynomial ℚ := Polynomial.C leadC * prodPoly
  have hp_deg : p.natDegree = k := by
    dsimp [p]
    rw [Polynomial.natDegree_C_mul hlead_ne, hprod_deg]
  refine ⟨s, p, l, hp_deg, ?_, evaluate_fullPatternList hb, no_nat_pattern_expr hb⟩
  rw [Filter.eventually_atTop]
  refine ⟨d, fun n hdn => ?_⟩
  have hmean_l : (∑ w : Perm n, (evaluate l w : ℚ)) / (n.factorial : ℚ) =
      (l.length : ℚ) * ((Nat.choose (n - (d - k)) k : ℚ) / (d.factorial : ℚ)) := by
    have hlist_mean : ∀ (ls : List (Pattern d)), (∀ P ∈ ls, P ∈ l) →
        (∑ w : Perm n, (evaluate ls w : ℚ)) / (n.factorial : ℚ) =
          (ls.length : ℚ) * ((Nat.choose (n - (d - k)) k : ℚ) / (d.factorial : ℚ)) := by
      intro ls
      induction ls with
      | nil => intro _; simp [evaluate]
      | cons P t ih =>
        intro hsub
        obtain ⟨q, a, hPeq, hacard, halast⟩ := hl_prop P (hsub P (List.mem_cons_self ..))
        have hstep : ∀ w : Perm n, (evaluate (P :: t) w : ℚ) =
            ((Finset.univ.filter (fitsPattern q a w)).card : ℚ) + (evaluate t w : ℚ) := by
          intro w; unfold evaluate; rw [hPeq]; simp
        simp_rw [hstep, Finset.sum_add_distrib, add_div]
        rw [mean_single_pattern hd_pos hdn q a halast, ih fun Q hQ => hsub Q (List.mem_cons_of_mem P hQ)]
        have hac1 : a.card = d - k := by omega
        have hac2 : d - a.card = k := by omega
        rw [hac2, hac1]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
    exact hlist_mean l fun _ h => h
  have h2mean : 2 * mean s n = (∑ w : Perm n, (evaluate l w : ℚ)) / (n.factorial : ℚ) := by
    unfold mean
    have heq : ∀ w : Perm n, (evaluate l w : ℚ) = 2 * (s n w : ℚ) := by
      intro w; have := evaluate_fullPatternList hb n w
      exact_mod_cast this
    simp_rw [heq, ← Finset.mul_sum, mul_div_assoc]
  rw [hmean_l] at h2mean
  rw [choose_eq_poly_eval d k n hkd hdn] at h2mean
  have heval_p : p.eval (n : ℚ) =
      leadC * ∏ r ∈ Finset.range k, ((n : ℚ) - ((d - k + r : ℕ) : ℚ)) := by
    dsimp [p, prodPoly]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1; refine Finset.prod_congr rfl fun r _ => by simp
  rw [heval_p]
  dsimp [leadC]
  linarith [show (l.length : ℚ) * ((1 / (k.factorial : ℚ) *
      ∏ r ∈ Finset.range k, ((n : ℚ) - ((d - k + r : ℕ) : ℚ))) / (d.factorial : ℚ)) =
      2 * ((l.length : ℚ) / (2 * (d.factorial : ℚ) * (k.factorial : ℚ)) *
      ∏ r ∈ Finset.range k, ((n : ℚ) - ((d - k + r : ℕ) : ℚ))) by ring]

end VincularCE

open Prove2MeVincularMeans

theorem solution (j : ℕ) (hj : 4 ≤ j) :
    ∃ (s : Stat) (p : Polynomial ℚ) (l : List (Pattern (7*j-2))),
      p.natDegree = j ∧ (∀ᶠ n : ℕ in atTop, mean s n = p.eval (n : ℚ)) ∧
      (∀ n (w : Perm n), evaluate l w = 2 * s n w) ∧
      ¬ ∃ l' : List (Pattern (7*j-2)), ∀ n (w : Perm n), evaluate l' w = s n w := by
  have hdj : 7 * j - 2 = 7 * (j - 1) + 5 := by omega
  have hjj : j = (j - 1) + 1 := by omega
  rw [hdj]
  obtain ⟨s, p, l, hdeg, hmean, heval, hno⟩ := VincularCE.main (j - 1) (by omega)
  exact ⟨s, p, l, by omega, hmean, heval, hno⟩
