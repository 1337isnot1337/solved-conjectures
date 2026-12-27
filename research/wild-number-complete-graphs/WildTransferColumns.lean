import WildTransferDefs
import WildTransferStride

/-! # Realizing column assignments in the extension table

Build the assignment index from the low digits upwards. At a column
of stride s, fixing choice j adds s*j to the lower part of the
index, leaving all earlier column tests unchanged.
-/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

theorem testBit_ones_of_lt {k n : ℕ} (lt : k < n) : (ones n).testBit k = true := by
  rw [ones, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true lt]

private theorem selected (c : Column) (p : ℕ → Bool) (k : ℕ) :
    (selectBits c p).testBit k = true ↔ ∃ a ∈ c, p a.1 = true ∧ a.2.testBit k = true := by
  let f := fun (m : ℕ) (a : ℕ × ℕ) => if p a.1 then m ||| a.2 else m
  have aux (xs : Column) (m : ℕ) : (xs.foldl f m).testBit k = true ↔
      m.testBit k = true ∨ ∃ a ∈ xs, p a.1 = true ∧ a.2.testBit k = true := by
    induction xs generalizing m with
    | nil => simp
    | cons a xs ih =>
      rw [List.foldl_cons, ih]
      by_cases h : p a.1 = true
      · simp [f, h, Nat.testBit_or, or_assoc]
      · simp [f, h]
  simpa [selectBits, f] using aux c 0

private def digit (opts : List ℕ) (s n : ℕ) : Column :=
  let start := (ones n / ones (s * opts.length)) * ones s
  opts.zipIdx.map fun (e, j) => (e, start <<< (s * j))

private theorem digit_bit {opts : List ℕ} {s n hi j lo : ℕ}
    (hj : j < opts.length) (hl : lo < s) (lt : s * opts.length * hi + s * j + lo < n)
    (dvd : s * opts.length ∣ n) (p : ℕ → Bool) :
    (selectBits (digit opts s n) p).testBit (s * opts.length * hi + s * j + lo) = p opts[j] := by
  apply Bool.eq_iff_iff.mpr
  rw [selected]
  constructor
  · rintro ⟨a, ha, hp, bit⟩
    obtain ⟨⟨x, k⟩, h, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, less, eq⟩ := List.mem_zipIdx h
    have hk : k < opts.length := by omega
    dsimp only at bit hp
    rw [column_bit hj hl hk lt dvd, decide_eq_true_eq] at bit
    subst k
    simpa using eq ▸ hp
  intro hp
  have hmem : (opts[j], j) ∈ opts.zipIdx := by
    have h : j < opts.zipIdx.length := by simpa using hj
    exact List.mem_iff_getElem.mpr ⟨j, h, by simp⟩
  exact ⟨_, List.mem_map_of_mem hmem, hp, (column_bit hj hl hj lt dvd).trans (by simp)⟩

private def stride (r : Row) (s i : ℕ) := s * (choices r i).length

private def step (r : Row) (n : ℕ) (p : ℕ × List Column) (i : ℕ) :=
  (stride r p.1 i, digit (choices r i) p.1 n :: p.2)

private theorem divides (r : Row) (s : ℕ) (is : List ℕ) :
    s ∣ is.foldl (stride r) s := by
  induction is generalizing s with
  | nil => exact dvd_refl _
  | cons i is ih => exact dvd_trans (Nat.dvd_mul_right _ _) (ih _)

/-- With the lower part lo fixed, the higher digits can be filled to
realize any allowed list of choices. The accumulated columns stay first. -/
private theorem fill {r : Row} {is es : List ℕ} (allowed : List.Forall₂
    (fun i e => e ∈ choices r i) is es) {s lo n : ℕ} (low : lo < s)
    (size : n = is.foldl (stride r) s) (done : List Column) :
    ∃ k, k < n ∧ ∃ hi cs, k = s * hi + lo ∧
      (is.foldl (step r n) (s, done)).2.reverse = done.reverse ++ cs ∧
      List.Forall₂ (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e) cs es := by
  induction allowed generalizing s lo done with
  | nil =>
    exact ⟨lo, size.symm ▸ low, 0, [], by simp, by simp, .nil⟩
  | @cons i e is es he _ ih =>
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have offset : s * j + lo < stride r s i := by
      have le := Nat.mul_le_mul_left s hj
      rw [Nat.mul_succ] at le
      unfold stride
      omega
    have dvd : s * (choices r i).length ∣ n := by
      rw [size, List.foldl_cons]
      exact divides r (stride r s i) is
    obtain ⟨k, lt, hi, cs, eq, built, readout⟩ :=
      ih offset size (digit (choices r i) s n :: done)
    refine ⟨k, lt, (choices r i).length * hi + j, digit (choices r i) s n :: cs, ?_, ?_,
      .cons ?_ readout⟩
    · rw [eq, stride, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
    · rw [List.foldl_cons]
      simpa only [step, List.reverse_cons, List.append_assoc, List.singleton_append] using built
    · rw [stride, ← Nat.add_assoc] at eq
      subst k
      exact digit_bit hj low lt dvd

/-- Every assignment of one allowed value at each vertex has an index
whose column tests return precisely the assigned values. -/
theorem realize {r : Row} {es : List ℕ}
    (allowed : List.Forall₂ (fun i e => e ∈ choices r i) vertices es) :
    ∃ k, k < lengthOf r ∧ List.Forall₂
      (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e)
      (columns r (ones (lengthOf r))) es := by
  obtain ⟨k, lt, _, cs, _, built, readout⟩ :=
    fill allowed (Nat.zero_lt_one) (n := lengthOf r) rfl []
  have eq : columns r (ones (lengthOf r)) = cs := built
  exact ⟨k, lt, eq.symm ▸ readout⟩

private theorem fresh_columns {cs : List Column} {es : List ℕ} {k : ℕ}
    (readout : List.Forall₂ (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e) cs es)
    (vs : List ℕ) :
    List.Forall₂ (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e)
      ((vs.zip cs).map fun (i, c) => c.map fun (e, m) => (fresh i e, m))
      ((vs.zip es).map fun (i, e) => fresh i e) := by
  induction readout generalizing vs with
  | nil => simp
  | cons h _ ih =>
    cases vs with
    | nil => exact .nil
    | cons v vs =>
      refine .cons ?_ (ih vs)
      intro p
      rw [selectBits, List.foldl_map]
      exact h (fun e => p (fresh v e))

/-- The same assignment index reads off each double's support. The two old
double columns are constant, and fresh edges replace each digit by its
support mask, retaining zero for a blank. -/
theorem realize_ends {r : Row} {cs : List Column} {es : List ℕ} {k : ℕ}
    (lt : k < lengthOf r)
    (readout : List.Forall₂ (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e) cs es) :
    List.Forall₂ (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e)
      (WildExtensions.ends r (ones (lengthOf r)) cs) (supports r es) := by
  have constant (e : ℕ) (p : ℕ → Bool) :
      (selectBits [(e, ones (lengthOf r))] p).testBit k = p e := by
    apply Bool.eq_iff_iff.mpr
    rw [selected]
    simp [testBit_ones_of_lt lt]
  exact .cons (constant _) (.cons (constant _) (fresh_columns readout vertices))

end WildFour.Factorization.Rooted.Transfer
