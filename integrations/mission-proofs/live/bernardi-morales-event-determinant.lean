import Mathlib
import Definitions.Def_Prove2MeCyclicEventDeterminant

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/BernardiMorales{Averaging,Cycle,Rows,Colors,Polynomial,Events,Counting,
FunctionalGraph,Vacancy,Delta,Tree,Probability,}.lean (https://github.com/1337isnot1337/solved-conjectures),
curated by OpenAI Codex and Cinna Davis (coordination and audit: issue #85). The conjecture is
Conjecture 28 of Bernardi and Morales, "Some probabilistic trees with algebraic roots" (2016). Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: the thirteen modules merged into one file in dependency order (imports
removed, each module wrapped in its own `section`); `set_option autoImplicit false` added;
backports `ite_eq_left h` -> `if_pos h` and `ite_eq_right h` -> `if_neg h`, and a short lemma
`Equiv.Perm.IsCycleOn.injOn_pow_apply` (from Mathlib's `pow_apply_eq_pow_apply`) placed before the
modules. New: the namespace `EventBridge` (the platform's `cycle` and interval indicators `I`, `J`
agree with the source's `intervalEvent`, `indicatorI`, `indicatorJ` for `standardCyclicOrder`, so
the platform's `eventMatrix`, cast to the rationals, is the source's `sourceEventMatrix`; Finset
tuples correspond to Boolean tuples and monomials to `subsetWeight`; `subsetFactor` and the marked
product are `properSubsetsWeight` and `markedSubsetWeight`) and the final `solution`, which
evaluates `event_generating_function` at the given integers. The cycle lemmas and the Finset/Bool
correspondence follow the companion port of Conjecture 27.
-/

set_option autoImplicit false

/-- Backport: injectivity of `n ↦ (f ^ n) a` below the cycle length. -/
theorem Equiv.Perm.IsCycleOn.injOn_pow_apply {α : Type*} {f : Equiv.Perm α} {s : Finset α}
    {a : α} (hf : f.IsCycleOn s) (ha : a ∈ s) :
    Set.InjOn (fun n : ℕ => (f ^ n) a) (Set.Iio s.card) := by
  intro m hm n hn h
  exact ((hf.pow_apply_eq_pow_apply ha).1 h).eq_of_lt_of_lt hm hn

-- ===== from lean/Conjectures/BernardiMoralesAveraging.lean =====
section
/-!
Finite weighted averaging for the Bernardi–Morales delta process.

The weights are algebraic Bernoulli weights. No positivity, measure-theoretic
independence, or probabilistic hypothesis is needed for these finite identities.
-/

set_option linter.unusedSimpArgs false

namespace BernardiMorales

open Finset Matrix

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

def bitWeight (q : R) (b : Bool) : R := if b then q else 1 - q

def bitValue (b : Bool) : R := if b then 1 else 0

def weight (q : V → R) (s : V → Bool) : R := ∏ i, bitWeight (q i) (s i)

def average (q : V → R) (f : (V → Bool) → R) : R :=
  ∑ s, weight q s * f s

theorem bitWeight_sum (q : R) : ∑ b : Bool, bitWeight q b = 1 := by
  simp [bitWeight]

theorem bitWeight_value (q : R) :
    ∑ b : Bool, bitWeight q b * bitValue b = q := by
  simp [bitWeight, bitValue]

theorem sum_prod_choices (f : V → Bool → R) :
    (∑ s : V → Bool, ∏ i, f i (s i)) = ∏ i, ∑ b : Bool, f i b := by
  simpa only [Fintype.piFinset_univ] using (Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset Bool)) f).symm

theorem average_prod (q : V → R) (f : V → Bool → R) :
    average q (fun s => ∏ i, f i (s i)) =
      ∏ i, ∑ b : Bool, bitWeight (q i) b * f i b := by
  unfold average weight
  simp_rw [← Finset.prod_mul_distrib]
  exact sum_prod_choices (fun i b => bitWeight (q i) b * f i b)

theorem weight_sum (q : V → R) : ∑ s : V → Bool, weight q s = 1 := by
  unfold weight
  rw [sum_prod_choices]
  simp only [bitWeight_sum, Finset.prod_const_one]

theorem average_const (q : V → R) (c : R) : average q (fun _ => c) = c := by
  simp [average, ← Finset.sum_mul, weight_sum]

theorem average_add (q : V → R) (f g : (V → Bool) → R) :
    average q (fun s => f s + g s) = average q f + average q g := by
  simp [average, mul_add, Finset.sum_add_distrib]

theorem average_mul_const (q : V → R) (f : (V → Bool) → R) (c : R) :
    average q (fun s => f s * c) = average q f * c := by
  simp [average, mul_assoc, Finset.sum_mul]

theorem average_const_mul (q : V → R) (c : R) (f : (V → Bool) → R) :
    average q (fun s => c * f s) = c * average q f := by
  simpa [mul_comm] using average_mul_const q f c

/-- Averaging a determinant whose columns use separate coordinates replaces
each column by its weighted average. -/
theorem average_det_columns (q : V → R) (C : V → Bool → V → R) :
    average q (fun s => Matrix.det (Matrix.of fun i j => C j (s j) i)) =
      Matrix.det (Matrix.of fun i j => ∑ b : Bool, bitWeight (q j) b * C j b i) := by
  unfold average
  simp_rw [Matrix.det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  calc
    (∑ s : V → Bool, weight q s *
        (((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, C i (s i) (σ i))) =
        ((Equiv.Perm.sign σ : ℤ) : R) *
          average q (fun s => ∏ i, C i (s i) (σ i)) := by
      rw [average, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by
      congr 1
      exact average_prod q (fun i b => C i b (σ i))

/-- The matrix with rows in `A` replaced by standard basis rows. -/
def fixedRows (A : Finset V) (B : Matrix V V R) : Matrix V V R :=
  fun i j => if i ∈ A then (1 : Matrix V V R) i j else B i j

/-- Standard basis rows allow their columns to be cleared without changing
the determinant. The remaining columns retain the complementary entries. -/
def fixedRowsCleared (A : Finset V) (B : Matrix V V R) : Matrix V V R :=
  fun i j => if j ∈ A then (1 : Matrix V V R) i j
    else if i ∈ A then 0 else B i j

theorem det_fixedRowsCleared (A : Finset V) (B : Matrix V V R) :
    (fixedRowsCleared A B).det = (fixedRows A B).det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  by_cases hσ : ∀ i ∈ A, σ i = i
  · apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ A
    · simp [fixedRowsCleared, fixedRows, hi, hσ i hi]
    · have hsi : σ i ∉ A := by
        intro hs
        have hh := hσ (σ i) hs
        have he : σ i = i := σ.injective hh
        exact hi (he ▸ hs)
      simp [fixedRowsCleared, fixedRows, hi, hsi]
  · push Not at hσ
    obtain ⟨i, hi, hne⟩ := hσ
    have hleft : (∏ j, fixedRowsCleared A B (σ j) j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [fixedRowsCleared, hi, Matrix.one_apply, hne]
    have hright : (∏ j, fixedRows A B (σ j) j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm i))
      have hs : i ≠ σ.symm i := by
        intro he
        apply hne
        exact (congrArg σ he).trans (σ.apply_symm_apply i)
      simp [fixedRows, hi, Matrix.one_apply, hs]
    rw [hleft, hright]

def diagonalRows (A : Finset V) (d : V → R) (B : Matrix V V R) : Matrix V V R :=
  fun i j => if i ∈ A then Matrix.diagonal d i j else B i j

def diagonalRowsCleared (A : Finset V) (d : V → R) (B : Matrix V V R) : Matrix V V R :=
  fun i j => if j ∈ A then Matrix.diagonal d i j
    else if i ∈ A then 0 else B i j

theorem det_diagonalRowsCleared (A : Finset V) (d : V → R) (B : Matrix V V R) :
    (diagonalRowsCleared A d B).det = (diagonalRows A d B).det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  by_cases hσ : ∀ i ∈ A, σ i = i
  · apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ A
    · simp [diagonalRowsCleared, diagonalRows, hi, hσ i hi]
    · have hsi : σ i ∉ A := by
        intro hs
        have hh := hσ (σ i) hs
        have he : σ i = i := σ.injective hh
        exact hi (he ▸ hs)
      simp [diagonalRowsCleared, diagonalRows, hi, hsi]
  · push Not at hσ
    obtain ⟨i, hi, hne⟩ := hσ
    have hleft : (∏ j, diagonalRowsCleared A d B (σ j) j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [diagonalRowsCleared, hi, Matrix.diagonal_apply, hne]
    have hright : (∏ j, diagonalRows A d B (σ j) j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm i))
      have hs : i ≠ σ.symm i := by
        intro he
        apply hne
        exact (congrArg σ he).trans (σ.apply_symm_apply i)
      simp [diagonalRows, hi, Matrix.diagonal_apply, hs]
    rw [hleft, hright]

/-- A selected row can carry a factor depending on its own coordinate, even
when that coordinate also occurs elsewhere in the same column. Clearing
the selected columns removes that apparent dependence before averaging. -/
theorem average_diagonalRows_columns (q : V → R) (A : Finset V)
    (d : V → Bool → R) (C : V → Bool → V → R) :
    average q (fun s => (diagonalRows A (fun i => d i (s i))
      (Matrix.of fun i j => C j (s j) i)).det) =
    (diagonalRows A (fun i => ∑ b : Bool, bitWeight (q i) b * d i b)
      (Matrix.of fun i j => ∑ b : Bool, bitWeight (q j) b * C j b i)).det := by
  let K : V → Bool → V → R := fun j b i =>
    if j ∈ A then if i = j then d j b else 0
    else if i ∈ A then 0 else C j b i
  have hleft (s : V → Bool) :
      (diagonalRows A (fun i => d i (s i)) (Matrix.of fun i j => C j (s j) i)).det =
        Matrix.det (Matrix.of fun i j => K j (s j) i) := by
    rw [← det_diagonalRowsCleared]
    congr 1
    ext i j
    by_cases hi : i = j
    · subst j
      simp [diagonalRowsCleared, K, Matrix.diagonal_apply]
    · simp [diagonalRowsCleared, K, Matrix.diagonal_apply, hi]
  simp_rw [hleft]
  rw [average_det_columns, ← det_diagonalRowsCleared]
  congr 1
  ext i j
  by_cases hj : j ∈ A
  · by_cases hij : i = j
    · subst j
      simp [K, hj, diagonalRowsCleared, Matrix.diagonal_apply]
    · simp [K, hj, hij, diagonalRowsCleared, Matrix.diagonal_apply]
  · by_cases hi : i ∈ A
    · simp [K, hj, hi, diagonalRowsCleared]
    · simp [K, hj, hi, diagonalRowsCleared]

end BernardiMorales
end

-- ===== from lean/Conjectures/BernardiMoralesCycle.lean =====
section
set_option linter.unusedSimpArgs false

namespace BernardiMorales

open Finset Matrix Equiv

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- A single cyclic order with at least two vertices, represented by its
predecessor permutation. -/
structure CyclicOrder (V : Type*) [Fintype V] [DecidableEq V] where
  pred : Equiv.Perm V
  isCycle : pred.IsCycle
  noFixed : ∀ i, pred i ≠ i

theorem CyclicOrder.on_univ (C : CyclicOrder V) :
    C.pred.IsCycleOn (↑(Finset.univ : Finset V) : Set V) := by
  simpa [C.noFixed] using C.isCycle.isCycleOn

noncomputable def CyclicOrder.orbitEquiv (C : CyclicOrder V) (j : V) :
    Fin (Fintype.card V) ≃ V :=
  Equiv.ofBijective (fun t => (C.pred ^ t.val) j) (by
    constructor
    · intro a b hab
      apply Fin.ext
      exact C.on_univ.injOn_pow_apply (Finset.mem_univ j) a.isLt b.isLt hab
    · intro i
      obtain ⟨t, ht, he⟩ := C.on_univ.exists_pow_eq (Finset.mem_univ j) (Finset.mem_univ i)
      exact ⟨⟨t, ht⟩, he⟩)

theorem CyclicOrder.pow_card_apply (C : CyclicOrder V) (j : V) :
    (C.pred ^ Fintype.card V) j = j :=
  C.on_univ.pow_card_apply (Finset.mem_univ j)

noncomputable def CyclicOrder.distance (C : CyclicOrder V) (i j : V) :
    Fin (Fintype.card V) := (C.orbitEquiv j).symm i

theorem CyclicOrder.distance_spec (C : CyclicOrder V) (i j : V) :
    (C.pred ^ (C.distance i j).val) j = i :=
  (C.orbitEquiv j).apply_symm_apply i

def weightedShift (ρ : Equiv.Perm V) (q : V → R) : Matrix V V R :=
  fun i j => if i = ρ j then q j else 0

def cycleMatrix (ρ : Equiv.Perm V) (q : V → R) : Matrix V V R :=
  1 - weightedShift ρ q

theorem mul_cycleMatrix (B : Matrix V V R) (ρ : Equiv.Perm V) (q : V → R) :
    B * cycleMatrix ρ q = fun i j => B i j - q j * B i (ρ j) := by
  rw [cycleMatrix, Matrix.mul_sub, Matrix.mul_one]
  ext i j
  simp [weightedShift, Matrix.mul_apply, mul_comm]

/-- Only the identity and the full cycle can choose, at every vertex, either
the diagonal position or the predecessor position. -/
theorem CyclicOrder.perm_choice (C : CyclicOrder V) (σ : Equiv.Perm V)
    (h : ∀ i, σ i = i ∨ σ i = C.pred i) : σ = 1 ∨ σ = C.pred := by
  by_cases hσ : σ = 1
  · exact Or.inl hσ
  right
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra hn
    push Not at hn
    exact hσ (Equiv.ext hn)
  have step (i : V) (hi : σ i ≠ i) : σ (C.pred i) ≠ C.pred i := by
    have he := (h i).resolve_left hi
    intro hj
    have heq : i = C.pred i := σ.injective (he.trans hj.symm)
    exact C.noFixed i heq.symm
  have moved (n : ℕ) : σ ((C.pred ^ n) a) ≠ (C.pred ^ n) a := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      simpa [pow_succ', Equiv.Perm.mul_apply] using step ((C.pred ^ n) a) ih
  apply Equiv.ext
  intro j
  obtain ⟨n, hn⟩ := C.isCycle.exists_pow_eq (C.noFixed a) (C.noFixed j)
  rw [← hn]
  exact (h _).resolve_left (moved n)

theorem cycleMatrix_det (C : CyclicOrder V) (q : V → R) :
    (cycleMatrix C.pred q).det = 1 - ∏ i, q i := by
  let term (σ : Equiv.Perm V) : R :=
    ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, cycleMatrix C.pred q (σ i) i
  have hsum : (∑ σ : Equiv.Perm V, term σ) = term 1 + term C.pred := by
    calc
      (∑ σ : Equiv.Perm V, term σ) = ∑ σ ∈ ({1, C.pred} : Finset (Equiv.Perm V)), term σ := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro σ _ hσ
        have hne : σ ≠ 1 ∧ σ ≠ C.pred := by simpa using hσ
        have hb : ∃ i, σ i ≠ i ∧ σ i ≠ C.pred i := by
          by_contra hn
          push Not at hn
          have hh : ∀ i, σ i = i ∨ σ i = C.pred i := by
            intro i
            by_cases hi : σ i = i
            · exact Or.inl hi
            · exact Or.inr (hn i hi)
          rcases C.perm_choice σ hh with he | he
          · exact hne.1 he
          · exact hne.2 he
        obtain ⟨i, hi, hp⟩ := hb
        have hz : (∏ j, cycleMatrix C.pred q (σ j) j) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [cycleMatrix, weightedShift, Matrix.one_apply, hi, hp]
        simp [term, hz]
      _ = _ := by simp [C.isCycle.ne_one, Ne.symm C.isCycle.ne_one]
  have ht1 : term 1 = 1 := by
    simp [term, cycleMatrix, weightedShift, Matrix.one_apply, C.noFixed,
      fun i => Ne.symm (C.noFixed i)]
  have hsupp : C.pred.support = Finset.univ := by
    ext i
    simp [C.noFixed]
  have hsign : ((Equiv.Perm.sign C.pred : ℤ) : R) =
      -(-1 : R) ^ Fintype.card V := by
    rw [C.isCycle.sign, hsupp]
    simp
  have htp : term C.pred = -(∏ i, q i) := by
    simp only [term, cycleMatrix, Matrix.sub_apply, weightedShift, if_pos rfl]
    have hdiag : ∀ i, (1 : Matrix V V R) (C.pred i) i = 0 := by
      intro i
      simp [Matrix.one_apply, C.noFixed]
    simp_rw [hdiag, zero_sub]
    rw [Finset.prod_neg, hsign, Finset.card_univ]
    have hsq : (-1 : R) ^ Fintype.card V * (-1 : R) ^ Fintype.card V = 1 := by
      rw [← mul_pow]
      simp
    calc
      -(-1 : R) ^ Fintype.card V *
          ((-1 : R) ^ Fintype.card V * ∏ i, q i) =
        -((-1 : R) ^ Fintype.card V * (-1 : R) ^ Fintype.card V) * ∏ i, q i := by ring
      _ = _ := by rw [hsq]; ring
  rw [Matrix.det_apply']
  change (∑ σ, term σ) = _
  rw [hsum, ht1, htp]
  ring

def pathWeight (ρ : Equiv.Perm V) (q : V → R) (j : V) (n : ℕ) : R :=
  ∏ t ∈ Finset.range n, q ((ρ ^ t) j)

omit [Fintype V] [DecidableEq V] in
theorem pathWeight_succ (ρ : Equiv.Perm V) (q : V → R) (j : V) (n : ℕ) :
    pathWeight ρ q j (n+1) = pathWeight ρ q j n * q ((ρ ^ n) j) := by
  exact Finset.prod_range_succ _ _

theorem weightedShift_pow (ρ : Equiv.Perm V) (q : V → R) (n : ℕ) (i j : V) :
    (weightedShift ρ q ^ n) i j =
      if i = (ρ ^ n) j then pathWeight ρ q j n else 0 := by
  induction n generalizing i j with
  | zero => simp [pathWeight, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    rw [Finset.sum_eq_single ((ρ ^ n) j)]
    · simp [weightedShift, pathWeight_succ, pow_succ', Equiv.Perm.mul_apply, mul_comm]
    · intro b _ hb
      simp [hb]
    · simp

theorem pathWeight_card (C : CyclicOrder V) (q : V → R) (j : V) :
    pathWeight C.pred q j (Fintype.card V) = ∏ i, q i := by
  unfold pathWeight
  rw [← Fin.prod_univ_eq_prod_range]
  exact Equiv.prod_comp (C.orbitEquiv j) q

theorem weightedShift_pow_card (C : CyclicOrder V) (q : V → R) :
    weightedShift C.pred q ^ Fintype.card V = (∏ i, q i) • (1 : Matrix V V R) := by
  ext i j
  rw [weightedShift_pow, C.pow_card_apply, pathWeight_card]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

def intervalKernel (ρ : Equiv.Perm V) (q : V → R) : Matrix V V R :=
  ∑ a ∈ Finset.range (Fintype.card V), weightedShift ρ q ^ a

theorem intervalKernel_mul_cycleMatrix (C : CyclicOrder V) (q : V → R) :
    intervalKernel C.pred q * cycleMatrix C.pred q =
      (1 - ∏ i, q i) • (1 : Matrix V V R) := by
  unfold intervalKernel cycleMatrix
  rw [geom_sum_mul_neg, weightedShift_pow_card]
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem intervalKernel_entry (C : CyclicOrder V) (q : V → R) (i j : V) :
    intervalKernel C.pred q i j = pathWeight C.pred q j (C.distance i j).val := by
  unfold intervalKernel
  simp only [Matrix.sum_apply]
  simp_rw [weightedShift_pow]
  rw [Finset.sum_eq_single (C.distance i j).val]
  · simp [C.distance_spec]
  · intro b hb hbd
    have hne : i ≠ (C.pred ^ b) j := by
      intro he
      have hval : (C.distance i j).val = b :=
        C.on_univ.injOn_pow_apply (Finset.mem_univ j)
          (C.distance i j).isLt (Finset.mem_range.mp hb)
          ((C.distance_spec i j).trans he)
      exact hbd hval.symm
    simp [hne]
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr (C.distance i j).isLt))

theorem intervalKernel_full (C : CyclicOrder V) :
    intervalKernel C.pred (fun _ => (1 : R)) = fun _ _ => 1 := by
  ext i j
  rw [intervalKernel_entry]
  simp [pathWeight]

/-- The path product is the literal event that every vertex strictly after
`i` through `j` in the cyclic order belongs to the selected subset. -/
theorem intervalKernel_binary (C : CyclicOrder V) (s : V → Bool) (i j : V) :
    intervalKernel C.pred (fun v => (bitValue (s v) : R)) i j =
      if ∀ t < (C.distance i j).val, s ((C.pred ^ t) j) = true then 1 else 0 := by
  rw [intervalKernel_entry]
  by_cases h : ∀ t < (C.distance i j).val, s ((C.pred ^ t) j) = true
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro t ht
    simp [bitValue, h t (Finset.mem_range.mp ht)]
  · rw [if_neg h]
    push Not at h
    obtain ⟨t, ht, hs⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_range.mpr ht)
    simp [bitValue, hs]

end BernardiMorales
end

-- ===== from lean/Conjectures/BernardiMoralesRows.lean =====
section
set_option linter.unusedSimpArgs false

namespace BernardiMorales

open Finset Matrix

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Selected rows of `K`, with selected scalar factors; other rows of `B`. -/
def replaceRows (A : Finset V) (d : V → R) (K B : Matrix V V R) : Matrix V V R :=
  fun i j => if i ∈ A then d i * K i j else B i j

theorem replaceRows_mul (A : Finset V) (d : V → R) (K B W : Matrix V V R)
    (hK : K * W = 1) :
    replaceRows A d K B * W = diagonalRows A d (B * W) := by
  ext i j
  by_cases hi : i ∈ A
  · simp only [Matrix.mul_apply, replaceRows, hi, ite_true, mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, hK]
    by_cases hij : i = j
    · subst j
      simp [diagonalRows, hi]
    · simp [diagonalRows, hi, Matrix.diagonal_apply, Matrix.one_apply, hij]
  · simp [Matrix.mul_apply, replaceRows, diagonalRows, hi]

def markFactor (D : Finset V) (q : V → R) (i : V) : R :=
  if i ∈ D then q i else 1

omit [Fintype V] in
theorem average_markFactor (D : Finset V) (q : V → R) (i : V) :
    (∑ b : Bool, bitWeight (q i) b * (if i ∈ D then bitValue b else 1)) =
      markFactor D q i := by
  by_cases hi : i ∈ D <;> simp [hi, markFactor, bitWeight, bitValue]

omit [DecidableEq V] in
theorem binary_product (s : V → Bool) :
    (∏ i, (bitValue (s i) : R)) = if ∀ i, s i = true then 1 else 0 := by
  by_cases hs : ∀ i, s i = true
  · simp [hs, bitValue]
  · rw [if_neg hs]
    push Not at hs
    obtain ⟨i, hi⟩ := hs
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [bitValue, hi]

/-- The singular full-subset case is included: a selected row repeats the
fixed root row, while the transformed root row is zero. -/
theorem replaceRows_binary_det (C : CyclicOrder V) (root : V)
    (A D : Finset V) (ha : A.Nonempty) (hr : root ∉ A)
    (B : Matrix V V R) (hB : ∀ j, B root j = 1) (s : V → Bool) :
    (replaceRows A (markFactor D (fun i => bitValue (s i)))
      (intervalKernel C.pred (fun i => bitValue (s i))) B).det =
    (diagonalRows A (markFactor D (fun i => bitValue (s i)))
      (B * cycleMatrix C.pred (fun i => bitValue (s i)))).det := by
  by_cases hs : ∀ i, s i = true
  · have hv : (fun i => (bitValue (s i) : R)) = fun _ => 1 := by
      funext i
      simp [bitValue, hs]
    rw [hv, intervalKernel_full]
    obtain ⟨a, ha⟩ := ha
    have har : a ≠ root := by
      intro he
      exact hr (he ▸ ha)
    rw [Matrix.det_zero_of_row_eq har]
    · symm
      apply Matrix.det_eq_zero_of_row_eq_zero root
      intro j
      rw [mul_cycleMatrix]
      simp [diagonalRows, hr, hB]
    · funext j
      simp [replaceRows, ha, hr, hB, markFactor]
  · have hp : (∏ i, (bitValue (s i) : R)) = 0 := by
      simp [binary_product, hs]
    have hW : (cycleMatrix C.pred (fun i => (bitValue (s i) : R))).det = 1 := by
      rw [cycleMatrix_det, hp, sub_zero]
    have hK : intervalKernel C.pred (fun i => (bitValue (s i) : R)) *
        cycleMatrix C.pred (fun i => bitValue (s i)) = 1 := by
      rw [intervalKernel_mul_cycleMatrix, hp, sub_zero, one_smul]
    rw [← replaceRows_mul A _ _ B _ hK, Matrix.det_mul, hW, mul_one]

variable {K : Type*} [Field K]

/-- The geometric interval kernel divided by the cyclic determinant. -/
noncomputable def meanKernel (C : CyclicOrder V) (q : V → K) : Matrix V V K :=
  (1 - ∏ i, q i)⁻¹ • intervalKernel C.pred q

theorem meanKernel_mul (C : CyclicOrder V) (q : V → K)
    (hq : 1 - ∏ i, q i ≠ 0) : meanKernel C q * cycleMatrix C.pred q = 1 := by
  rw [meanKernel, Matrix.smul_mul, intervalKernel_mul_cycleMatrix, smul_smul,
    inv_mul_cancel₀ hq, one_smul]

/-- One color can be averaged even when it supplies several correlated rows.
The nonempty fiber condition handles the singular full-subset contribution. -/
theorem average_replaceRows (C : CyclicOrder V) (root : V)
    (A D : Finset V) (ha : A.Nonempty) (hr : root ∉ A)
    (B : Matrix V V K) (hB : ∀ j, B root j = 1) (q : V → K)
    (hq : 1 - ∏ i, q i ≠ 0) :
    average q (fun s => (replaceRows A (markFactor D (fun i => bitValue (s i)))
      (intervalKernel C.pred (fun i => bitValue (s i))) B).det) =
      (1 - ∏ i, q i) * (replaceRows A (markFactor D q) (meanKernel C q) B).det := by
  simp_rw [replaceRows_binary_det C root A D ha hr B hB, mul_cycleMatrix]
  change average q (fun s => (diagonalRows A (fun i => if i ∈ D then bitValue (s i) else 1)
    (Matrix.of fun i j => B i j - bitValue (s j) * B i (C.pred j))).det) = _
  rw [average_diagonalRows_columns q A (fun i b => if i ∈ D then bitValue b else 1)
    (fun j b i => B i j - bitValue b * B i (C.pred j))]
  simp_rw [average_markFactor]
  have hc (i j : V) :
      (∑ b : Bool, bitWeight (q j) b * (B i j - bitValue b * B i (C.pred j))) =
        B i j - q j * B i (C.pred j) := by
    simp [bitWeight, bitValue]
    ring
  simp_rw [hc]
  change (diagonalRows A (markFactor D q)
    (Matrix.of fun i j => B i j - q j * B i (C.pred j))).det = _
  rw [← mul_cycleMatrix]
  change (diagonalRows A (markFactor D q) (B * cycleMatrix C.pred q)).det = _
  rw [← replaceRows_mul A _ _ B _ (meanKernel_mul C q hq),
    Matrix.det_mul, cycleMatrix_det, mul_comm]

end BernardiMorales
end

-- ===== from lean/Conjectures/BernardiMoralesColors.lean =====
section
set_option linter.unusedSimpArgs false

namespace BernardiMorales

open Finset Matrix

variable {R : Type*} [CommRing R]

/-- Finite tensor averaging: a one-coordinate replacement rule can be
applied successively to all colors, with no independence assumptions on the
function being averaged. Independence is encoded by the product weights. -/
theorem sum_product_replace {β Z : Type*} [Fintype β] (n : ℕ)
    (w : Fin n → β → R) (v : Fin n → β → Z) (t : Fin n → Z)
    (a : Fin n → R) (F : (Fin n → Z) → R)
    (h : ∀ i x, (∑ b : β, w i b * F (Function.update x i (v i b))) =
      a i * F (Function.update x i (t i))) :
    (∑ s : Fin n → β, (∏ i, w i (s i)) * F (fun i => v i (s i))) =
      (∏ i, a i) * F t := by
  classical
  induction n with
  | zero =>
    simp only [Fintype.prod_empty, Fintype.sum_unique, one_mul]
    exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    let G : (Fin n → Z) → R := fun x => F (Fin.cons (α := fun _ : Fin (n+1) => Z) (t 0) x)
    have hg : ∀ i x, (∑ b : β, w i.succ b *
        G (Function.update x i (v i.succ b))) =
        a i.succ * G (Function.update x i (t i.succ)) := by
      intro i x
      have he (z : Z) :
          Function.update (Fin.cons (α := fun _ : Fin (n+1) => Z) (t 0) x) i.succ z =
            Fin.cons (α := fun _ : Fin (n+1) => Z) (t 0) (Function.update x i z) := by
        exact (Fin.cons_update (α := fun _ : Fin (n+1) => Z) (t 0) x i z).symm
      simpa only [he, G] using h i.succ (Fin.cons (α := fun _ : Fin (n+1) => Z) (t 0) x)
    have hzero (s : Fin n → β) :
        (∑ b : β, w 0 b * F (Fin.cons (v 0 b) (fun i => v i.succ (s i)))) =
          a 0 * G (fun i => v i.succ (s i)) := by
      have he (z : Z) :
          Function.update (Fin.cons (α := fun _ : Fin (n+1) => Z) (t 0) (fun i => v i.succ (s i))) 0 z =
            Fin.cons (α := fun _ : Fin (n+1) => Z) z (fun i => v i.succ (s i)) := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp
      simpa only [he, G] using h 0 (Fin.cons (α := fun _ : Fin (n+1) => Z) (t 0) (fun i => v i.succ (s i)))
    calc
      (∑ s : Fin (n+1) → β, (∏ i, w i (s i)) * F (fun i => v i (s i))) =
          ∑ s : Fin n → β, (∏ i, w i.succ (s i)) *
            ∑ b : β, w 0 b * F (Fin.cons (v 0 b) (fun i => v i.succ (s i))) := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => β))]
        simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        have he : (fun i : Fin (n+1) => v i (Fin.cons (α := fun _ : Fin (n+1) => β) b s i)) =
            Fin.cons (v 0 b) (fun i => v i.succ (s i)) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        rw [he]
        ring
      _ = a 0 * ((∏ i : Fin n, a i.succ) * G (fun i => t i.succ)) := by
        simp_rw [hzero]
        have he : (∑ s : Fin n → β, (∏ i, w i.succ (s i)) *
            (a 0 * G (fun i => v i.succ (s i)))) =
            a 0 * ∑ s : Fin n → β, (∏ i, w i.succ (s i)) *
              G (fun i => v i.succ (s i)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
        rw [he, ih (fun i => w i.succ) (fun i => v i.succ) (fun i => t i.succ)
          (fun i => a i.succ) G hg]
      _ = (∏ i, a i) * F t := by
        rw [Fin.prod_univ_succ, mul_assoc]
        congr 2
        apply congrArg F
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

def colorMatrix (root : V) {r : ℕ} (f : {i : V // i ≠ root} → Fin r)
    (H : Fin r → Matrix V V R) : Matrix V V R :=
  fun i j => if h : i = root then 1 else H (f ⟨i, h⟩) i j

def colorFiber (root : V) {r : ℕ} (f : {i : V // i ≠ root} → Fin r)
    (c : Fin r) : Finset V :=
  Finset.univ.filter (fun i => ∃ h : i ≠ root, f ⟨i, h⟩ = c)

theorem root_not_colorFiber (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (c : Fin r) :
    root ∉ colorFiber root f c := by simp [colorFiber]

theorem colorFiber_nonempty (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (hf : Function.Surjective f) (c : Fin r) :
    (colorFiber root f c).Nonempty := by
  obtain ⟨i, hi⟩ := hf c
  exact ⟨i, by simp [colorFiber, i.property, hi]⟩

theorem colorMatrix_update (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (H : Fin r → Matrix V V R)
    (c : Fin r) (d : V → R) (M : Matrix V V R) :
    colorMatrix root f (Function.update H c (Matrix.of fun i j => d i * M i j)) =
      replaceRows (colorFiber root f c) d M (colorMatrix root f H) := by
  ext i j
  by_cases hir : i = root
  · subst i
    simp [colorMatrix, replaceRows, root_not_colorFiber]
  · by_cases hc : f ⟨i, hir⟩ = c
    · simp [colorMatrix, replaceRows, colorFiber, hir, hc]
    · simp [colorMatrix, replaceRows, colorFiber, hir, hc]

/-- The numerical matrix of the source event determinant, expressed using
literal cyclic interval indicators and the marked vertex indicator. -/
def eventMatrix (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (D : Finset V)
    (S : Fin r → V → Bool) : Matrix V V R :=
  colorMatrix root f (fun c => Matrix.of fun i j =>
    markFactor D (fun v => bitValue (S c v)) i *
      intervalKernel C.pred (fun v => bitValue (S c v)) i j)

variable {K : Type*} [Field K]

noncomputable def meanEventMatrix (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (D : Finset V) (q : V → K) : Matrix V V K :=
  colorMatrix root f (fun _ => Matrix.of fun i j => markFactor D q i * meanKernel C q i j)

/-- Every nonempty color fiber contributes exactly one cyclic determinant. -/
theorem average_eventMatrix (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (hf : Function.Surjective f)
    (D : Finset V) (q : V → K) (hq : 1 - ∏ i, q i ≠ 0) :
    (∑ S : Fin r → V → Bool, (∏ c, weight q (S c)) * (eventMatrix C root f D S).det) =
      (1 - ∏ i, q i) ^ r * (meanEventMatrix C root f D q).det := by
  apply (sum_product_replace r (fun _ => weight q)
    (fun _ s => Matrix.of fun i j => markFactor D (fun v => bitValue (s v)) i *
      intervalKernel C.pred (fun v => bitValue (s v)) i j)
    (fun _ => Matrix.of fun i j => markFactor D q i * meanKernel C q i j)
    (fun _ => 1 - ∏ i, q i) (fun H => (colorMatrix root f H).det) ?_).trans
  · simp [meanEventMatrix]
  · intro c H
    simp_rw [colorMatrix_update]
    exact average_replaceRows C root (colorFiber root f c) D
      (colorFiber_nonempty root f hf c) (root_not_colorFiber root f c)
      (colorMatrix root f H) (by intro j; simp [colorMatrix]) q hq

/-- A matrix diagonal off one row has no contributing nonidentity permutation. -/
theorem det_diagonal_except_root (root : V) (d : V → K) (B : Matrix V V K) :
    (diagonalRows (Finset.univ.erase root) d B).det =
      B root root * ∏ i ∈ Finset.univ.erase root, d i := by
  rw [← det_diagonalRowsCleared]
  have he : diagonalRowsCleared (Finset.univ.erase root) d B =
      Matrix.diagonal (fun i => if i = root then B root root else d i) := by
    ext i j
    by_cases hir : i = root <;> by_cases hjr : j = root
    · subst i; subst j; simp [diagonalRowsCleared]
    · subst i; simp [diagonalRowsCleared, hjr, Ne.symm hjr, Matrix.diagonal_apply]
    · subst j; simp [diagonalRowsCleared, hir, Matrix.diagonal_apply]
    · by_cases hij : i = j <;> simp [diagonalRowsCleared, hir, hjr, hij, Matrix.diagonal_apply]
  rw [he, Matrix.det_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ root)]
  simp only [ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [Finset.ne_of_mem_erase hi]

theorem meanEventMatrix_det (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (D : Finset V) (hD : root ∉ D)
    (q : V → K) (hq : 1 - ∏ i, q i ≠ 0) :
    (1 - ∏ i, q i) * (meanEventMatrix C root f D q).det =
      (1 - q root) * ∏ i ∈ D, q i := by
  have he : meanEventMatrix C root f D q =
      replaceRows (Finset.univ.erase root) (markFactor D q) (meanKernel C q)
        (Matrix.of fun _ _ => 1) := by
    ext i j
    by_cases hi : i = root <;> simp [meanEventMatrix, colorMatrix, replaceRows, hi]
  rw [he, mul_comm, ← cycleMatrix_det C q, ← Matrix.det_mul,
    replaceRows_mul _ _ _ _ _ (meanKernel_mul C q hq), det_diagonal_except_root,
    mul_cycleMatrix]
  simp only [Matrix.of_apply, mul_one]
  congr 1
  calc
    (∏ i ∈ Finset.univ.erase root, markFactor D q i) = ∏ i, markFactor D q i := by
      simp [markFactor, hD]
    _ = ∏ i ∈ D, q i := by simp [markFactor]

/-- The full Bernoulli-weighted event determinant identity, for every fixed
surjection and every finite cyclic vertex set. -/
theorem weighted_event_identity (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin (r+1)) (hf : Function.Surjective f)
    (D : Finset V) (hD : root ∉ D) (q : V → K) (hq : 1 - ∏ i, q i ≠ 0) :
    (∑ S : Fin (r+1) → V → Bool, (∏ c, weight q (S c)) *
      (eventMatrix C root f D S).det) =
      (1 - ∏ i, q i) ^ r * (1 - q root) * ∏ i ∈ D, q i := by
  rw [average_eventMatrix C root f hf D q hq, pow_succ, mul_assoc,
    meanEventMatrix_det C root f D hD q hq]
  ring

end BernardiMorales
end

-- ===== from lean/Conjectures/BernardiMoralesPolynomial.lean =====
section
set_option linter.unusedSimpArgs false

namespace BernardiMorales

open Finset Matrix

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

def subsetWeight (x : V → R) (s : V → Bool) : R := ∏ i, if s i then x i else 1

def allSubsetsWeight (x : V → R) : R := ∏ i, (1 + x i)

def properSubsetsWeight (x : V → R) : R := allSubsetsWeight x - ∏ i, x i

def markedSubsetWeight (root : V) (D : Finset V) (x : V → R) : R :=
  ∏ i, if i = root then 1 else if i ∈ D then x i else 1 + x i

variable {K : Type*} [Field K]

def oddsParameter (x : V → K) (i : V) : K := x i / (1 + x i)

theorem odds_bitWeight (x : K) (hx : 1 + x ≠ 0) (b : Bool) :
    bitWeight (x / (1+x)) b = (if b then x else 1) / (1+x) := by
  cases b
  · simp only [bitWeight, Bool.false_eq_true, ite_false]
    field_simp
    ring
  · rfl

omit [DecidableEq V] in
theorem odds_weight (x : V → K) (hx : ∀ i, 1 + x i ≠ 0) (s : V → Bool) :
    weight (oddsParameter x) s = subsetWeight x s / allSubsetsWeight x := by
  unfold weight oddsParameter
  simp_rw [odds_bitWeight _ (hx _)]
  rw [Finset.prod_div_distrib]
  rfl

omit [DecidableEq V] in
theorem odds_delta (x : V → K) (hx : ∀ i, 1 + x i ≠ 0) :
    1 - ∏ i, oddsParameter x i = properSubsetsWeight x / allSubsetsWeight x := by
  have hg : allSubsetsWeight x ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intro i _; exact hx i)
  unfold oddsParameter
  rw [Finset.prod_div_distrib]
  unfold properSubsetsWeight
  change 1 - (∏ i, x i) / allSubsetsWeight x =
    (allSubsetsWeight x - ∏ i, x i) / allSubsetsWeight x
  field_simp

theorem odds_marked_weight (root : V) (D : Finset V) (hD : root ∉ D)
    (x : V → K) (hx : ∀ i, 1 + x i ≠ 0) :
    markedSubsetWeight root D x =
      allSubsetsWeight x * (1 - oddsParameter x root) * ∏ i ∈ D, oddsParameter x i := by
  let d : V → K := fun i => if i = root then 1 - oddsParameter x i
    else markFactor D (oddsParameter x) i
  have hp : (∏ i, d i) = (1 - oddsParameter x root) * ∏ i ∈ D, oddsParameter x i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ root)]
    rw [show d root = 1 - oddsParameter x root by simp [d]]
    congr 1
    calc
      (∏ i ∈ Finset.univ.erase root, d i) =
          ∏ i ∈ Finset.univ.erase root, markFactor D (oddsParameter x) i := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [d, Finset.ne_of_mem_erase hi]
      _ = ∏ i, markFactor D (oddsParameter x) i := by
        simp [markFactor, hD]
      _ = _ := by simp [markFactor]
  calc
    markedSubsetWeight root D x = ∏ i, (1 + x i) * d i := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hir : i = root
      · subst i
        simp only [d, ite_true, oddsParameter]
        field_simp [hx root]
        ring
      · by_cases hiD : i ∈ D
        · simp only [d, hir, ite_false, markFactor, hiD, ite_true, oddsParameter]
          field_simp [hx i]
        · simp [d, hir, markFactor, hiD]
    _ = allSubsetsWeight x * ∏ i, d i := Finset.prod_mul_distrib
    _ = _ := by rw [hp]; ring

/-- The event generating function, first over a field where its displayed
rational substitutions are defined. The next theorem specializes it to
formal indeterminates, so the final polynomial identity has no exclusions. -/
theorem event_generating_function_field (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin (r+1)) (hf : Function.Surjective f)
    (D : Finset V) (hD : root ∉ D) (x : V → K)
    (hx : ∀ i, 1 + x i ≠ 0) (hF : properSubsetsWeight x ≠ 0) :
    (∑ S : Fin (r+1) → V → Bool, (∏ c, subsetWeight x (S c)) *
      (eventMatrix C root f D S).det) =
      properSubsetsWeight x ^ r * markedSubsetWeight root D x := by
  have hG : allSubsetsWeight x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (by intro i _; exact hx i)
  have hq : 1 - ∏ i, oddsParameter x i ≠ 0 := by
    rw [odds_delta x hx]
    exact div_ne_zero hF hG
  have h := weighted_event_identity C root f hf D hD (oddsParameter x) hq
  simp_rw [odds_weight x hx, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, div_mul_eq_mul_div] at h
  rw [← Finset.sum_div, odds_delta x hx] at h
  apply (div_eq_iff (pow_ne_zero _ hG)).mp at h
  rw [h, odds_marked_weight root D hD x hx, div_pow, pow_succ]
  field_simp [hG]

variable {S : Type*} [CommRing S]

omit [DecidableEq V] in
theorem subsetWeight_map (φ : R →+* S) (x : V → R) (s : V → Bool) :
    φ (subsetWeight x s) = subsetWeight (fun i => φ (x i)) s := by
  simp only [subsetWeight, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases s i <;> simp

omit [DecidableEq V] in
theorem properSubsetsWeight_map (φ : R →+* S) (x : V → R) :
    φ (properSubsetsWeight x) = properSubsetsWeight (fun i => φ (x i)) := by
  simp [properSubsetsWeight, allSubsetsWeight, map_prod]

theorem markedSubsetWeight_map (φ : R →+* S) (root : V) (D : Finset V) (x : V → R) :
    φ (markedSubsetWeight root D x) = markedSubsetWeight root D (fun i => φ (x i)) := by
  simp only [markedSubsetWeight, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hir : i = root <;> by_cases hi : i ∈ D <;> simp [hir, hi]

theorem eventMatrix_map (φ : R →+* S) (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (D : Finset V) (s : Fin r → V → Bool) :
    φ.mapMatrix (eventMatrix C root f D s : Matrix V V R) = eventMatrix C root f D s := by
  have hk (t : V → Bool) (i j : V) :
      φ (intervalKernel C.pred (fun v => (bitValue (t v) : R)) i j) =
        intervalKernel C.pred (fun v => (bitValue (t v) : S)) i j := by
    rw [intervalKernel_binary, intervalKernel_binary]
    split_ifs <;> simp
  ext i j
  change φ (eventMatrix C root f D s i j) = eventMatrix C root f D s i j
  by_cases hi : i = root
  · simp [eventMatrix, colorMatrix, hi]
  · simp only [eventMatrix, colorMatrix, hi, dite_false, Matrix.of_apply, map_mul, hk]
    congr 1
    by_cases hd : i ∈ D <;> cases s (f ⟨i, hi⟩) i <;> simp [markFactor, hd, bitValue]

/-- The full formal generating-function identity. Every term on the left is
an actual subset tuple, and all membership variables are independent formal
indeterminates. There is no nonvanishing assumption. -/
theorem event_generating_function (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin (r+1)) (hf : Function.Surjective f)
    (D : Finset V) (hD : root ∉ D) :
    (∑ s : Fin (r+1) → V → Bool,
      (∏ c, subsetWeight (MvPolynomial.X : V → MvPolynomial V ℚ) (s c)) *
        (eventMatrix C root f D s : Matrix V V (MvPolynomial V ℚ)).det) =
      properSubsetsWeight (MvPolynomial.X : V → MvPolynomial V ℚ) ^ r *
        markedSubsetWeight root D MvPolynomial.X := by
  let P := MvPolynomial V ℚ
  let L := FractionRing P
  let φ : P →+* L := algebraMap P L
  let x : V → L := fun i => φ (MvPolynomial.X i)
  have hφ : Function.Injective φ := IsFractionRing.injective P L
  have hx : ∀ i, 1 + x i ≠ 0 := by
    intro i hi
    have hp : (1 + MvPolynomial.X i : P) = 0 := hφ (by simpa [x, map_add] using hi)
    have hc := congrArg (MvPolynomial.constantCoeff : P →+* ℚ) hp
    simp at hc
  have hF : properSubsetsWeight x ≠ 0 := by
    intro hz
    have hp : properSubsetsWeight (MvPolynomial.X : V → P) = 0 :=
      hφ (by simpa only [properSubsetsWeight_map, map_zero] using hz)
    have hc := congrArg (MvPolynomial.constantCoeff : P →+* ℚ) hp
    have hpz : (∏ _i : V, (0 : ℚ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ root) rfl
    simp [properSubsetsWeight, allSubsetsWeight, map_prod, hpz] at hc
  apply hφ
  simpa only [map_sum, map_mul, map_prod, map_pow, subsetWeight_map,
    properSubsetsWeight_map, markedSubsetWeight_map, RingHom.map_det, eventMatrix_map]
    using event_generating_function_field C root f hf D hD x hx hF

end BernardiMorales
end

-- ===== from lean/Conjectures/BernardiMoralesEvents.lean =====
section
set_option linter.unusedSimpArgs false

namespace BernardiMorales

open Finset Matrix

/-- The usual cyclic order on `0, …, n+1`, with predecessor `i-1`. -/
noncomputable def standardCyclicOrder (n : ℕ) : CyclicOrder (Fin (n+2)) where
  pred := (finRotate (n+2)).symm
  isCycle := (isCycle_finRotate (n := n)).inv
  noFixed := by
    intro i hi
    have hm : i ∈ (finRotate (n+2)).support := by
      rw [support_finRotate]
      exact Finset.mem_univ i
    apply Equiv.Perm.mem_support.mp hm
    have he := congrArg (finRotate (n+2)) hi
    simpa using he.symm

@[simp] theorem standardCyclicOrder_pred (n : ℕ) (i : Fin (n+2)) :
    (standardCyclicOrder n).pred i = i - 1 := finRotate_symm_apply i

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

theorem cycleMatrix_mul_intervalKernel (C : CyclicOrder V) (q : V → R) :
    cycleMatrix C.pred q * intervalKernel C.pred q =
      (1 - ∏ i, q i) • (1 : Matrix V V R) := by
  unfold intervalKernel cycleMatrix
  rw [mul_neg_geom_sum, weightedShift_pow_card]
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem intervalKernel_diag (C : CyclicOrder V) (q : V → R) (i : V) :
    intervalKernel C.pred q i i = 1 := by
  rw [intervalKernel_entry]
  have hc : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hd : (C.distance i i).val = 0 :=
    C.on_univ.injOn_pow_apply (Finset.mem_univ i) (C.distance i i).isLt hc
      ((C.distance_spec i i).trans (by simp))
  rw [hd]
  simp [pathWeight]

theorem intervalKernel_predecessor (C : CyclicOrder V) (q : V → R) (i j : V) :
    intervalKernel C.pred q (C.pred i) j - q i * intervalKernel C.pred q i j =
      (1 - ∏ v, q v) * (1 : Matrix V V R) (C.pred i) j := by
  have he := congrArg (fun M : Matrix V V R => M (C.pred i) j)
    (cycleMatrix_mul_intervalKernel C q)
  have hp : (weightedShift C.pred q * intervalKernel C.pred q) (C.pred i) j =
      q i * intervalKernel C.pred q i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [weightedShift]
    · intro b _ hb
      have hne : C.pred i ≠ C.pred b := fun h => hb (C.pred.injective h).symm
      simp [weightedShift, hne]
    · simp
  simpa only [cycleMatrix, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
    hp, Matrix.smul_apply, smul_eq_mul] using he

/-- The source's interval event `]i,j] ⊆ S`, with the empty interval when
`i = j`, read by walking backwards from `j` in the cyclic order. -/
def intervalEvent (C : CyclicOrder V) (s : V → Bool) (i j : V) : Prop :=
  ∀ t < (C.distance i j).val, s ((C.pred ^ t) j) = true

noncomputable def indicatorI (C : CyclicOrder V) (s : V → Bool) : Matrix V V R := by
  classical
  exact fun i j => if intervalEvent C s i j then 1 else 0

noncomputable def indicatorJ (C : CyclicOrder V) (s : V → Bool) : Matrix V V R := by
  classical
  exact fun i j => if i = j then (if ∀ v, s v = true then 1 else 0)
    else indicatorI C s i j

theorem indicatorI_eq_kernel (C : CyclicOrder V) (s : V → Bool) :
    (indicatorI C s : Matrix V V R) = intervalKernel C.pred (fun v => bitValue (s v)) := by
  ext i j
  rw [intervalKernel_binary]
  unfold indicatorI intervalEvent
  split_ifs <;> rfl

/-- The marked event in the source is precisely membership of `i` times its
ordinary interval event. The full-subset diagonal of `J` is essential. -/
theorem indicatorJ_predecessor (C : CyclicOrder V) (s : V → Bool) (i j : V) :
    (indicatorJ C s : Matrix V V R) (C.pred i) j =
      bitValue (s i) * indicatorI C s i j := by
  classical
  have he := intervalKernel_predecessor C (fun v => (bitValue (s v) : R)) i j
  by_cases hij : C.pred i = j
  · subst j
    rw [intervalKernel_diag, Matrix.one_apply_eq, mul_one, binary_product] at he
    simp only [indicatorJ, ite_true, indicatorI_eq_kernel]
    linear_combination he
  · rw [Matrix.one_apply_ne hij, mul_zero] at he
    simp only [indicatorJ, hij, ite_false, indicatorI_eq_kernel]
    exact sub_eq_zero.mp he

/-- This is the literal event matrix from Conjecture 28: marked rows use
row `i-1` of `J`, unmarked rows use row `i` of `I`, and the root row is one. -/
noncomputable def sourceEventMatrix (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (D : Finset V)
    (s : Fin r → V → Bool) : Matrix V V R :=
  fun i j => if hi : i = root then 1
    else if i ∈ D then indicatorJ C (s (f ⟨i, hi⟩)) (C.pred i) j
    else indicatorI C (s (f ⟨i, hi⟩)) i j

theorem sourceEventMatrix_eq_eventMatrix (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (D : Finset V) (s : Fin r → V → Bool) :
    (sourceEventMatrix C root f D s : Matrix V V R) = eventMatrix C root f D s := by
  ext i j
  by_cases hi : i = root
  · simp [sourceEventMatrix, eventMatrix, colorMatrix, hi]
  · by_cases hd : i ∈ D
    · simp [sourceEventMatrix, eventMatrix, colorMatrix, hi, hd,
        indicatorJ_predecessor, indicatorI_eq_kernel, markFactor]
    · simp [sourceEventMatrix, eventMatrix, colorMatrix, hi, hd,
        indicatorI_eq_kernel, markFactor]

end BernardiMorales
end

-- ===== from lean/Conjectures/BernardiMoralesCounting.lean =====
section
set_option linter.unusedSimpArgs false

namespace BernardiMorales

open scoped Classical
open Finset Matrix MvPolynomial

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Boolean membership functions are exactly the actual subsets of the
finite vertex set. This equivalence fixes the subset representation used in
all tuple counts below. -/
def subsetEncodingEquiv : (V → Bool) ≃ Finset V where
  toFun s := Finset.univ.filter (fun i => s i = true)
  invFun S := fun i => decide (i ∈ S)
  left_inv s := by
    funext i
    cases h : s i <;> simp [h]
  right_inv S := by
    ext i
    simp

def isProperSubset (s : V → Bool) : Prop := s ≠ fun _ => true

def isMarkedSubset (root : V) (D : Finset V) (s : V → Bool) : Prop :=
  s root = false ∧ ∀ i ∈ D, s i = true

def isTargetTuple (root : V) (D : Finset V) {r : ℕ}
    (s : Fin (r+1) → V → Bool) : Prop :=
  ∀ c, if c = 0 then isMarkedSubset root D (s c) else isProperSubset (s c)

noncomputable def subsetMembership (s : V → Bool) : V →₀ ℕ :=
  ∑ i, if s i then Finsupp.single i 1 else 0

noncomputable def tupleMembership {r : ℕ} (s : Fin r → V → Bool) : V →₀ ℕ :=
  ∑ c, subsetMembership (s c)

omit [DecidableEq V] in
@[simp] theorem subsetMembership_apply (s : V → Bool) (i : V) :
    subsetMembership s i = if s i then 1 else 0 := by
  simp only [subsetMembership, Finsupp.finsetSum_apply, ite_apply]
  rw [Finset.sum_eq_single i]
  · cases h : s i <;> simp [h]
  · intro j _ hji
    cases h : s j <;> simp [h, Finsupp.single_apply, hji, Ne.symm hji]
  · simp

omit [DecidableEq V] in
/-- This exponent is the literal number of subsets containing each vertex. -/
theorem tupleMembership_apply {r : ℕ} (s : Fin r → V → Bool) (i : V) :
    tupleMembership s i = ∑ c, if s c i then 1 else 0 := by
  simp [tupleMembership, Finsupp.sum_apply]

omit [DecidableEq V] in
theorem subsetWeight_monomial (s : V → Bool) :
    subsetWeight (MvPolynomial.X : V → MvPolynomial V R) s =
      MvPolynomial.monomial (subsetMembership s) 1 := by
  rw [subsetMembership, MvPolynomial.monomial_sum_one]
  unfold subsetWeight
  apply Finset.prod_congr rfl
  intro i _
  cases hs : s i <;> simp [subsetWeight, hs, MvPolynomial.X]

omit [DecidableEq V] in
theorem tupleWeight_monomial {r : ℕ} (s : Fin r → V → Bool) :
    (∏ c, subsetWeight (MvPolynomial.X : V → MvPolynomial V R) (s c)) =
      MvPolynomial.monomial (tupleMembership s) 1 := by
  simp_rw [subsetWeight_monomial]
  exact (MvPolynomial.monomial_sum_one Finset.univ _).symm

theorem sum_properSubsetWeight (x : V → R) :
    (∑ s : V → Bool, if isProperSubset s then subsetWeight x s else 0) =
      properSubsetsWeight x := by
  classical
  have hall : (∑ s : V → Bool, subsetWeight x s) = allSubsetsWeight x := by
    unfold subsetWeight allSubsetsWeight
    rw [sum_prod_choices (fun i b => if b then x i else 1)]
    simp [add_comm]
  have he : (∑ s : V → Bool, if isProperSubset s then subsetWeight x s else 0) =
      ∑ s ∈ Finset.univ.erase (fun _ : V => true), subsetWeight x s := by
    rw [← Finset.filter_ne']
    simp only [isProperSubset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s = (fun _ => true) <;> simp [hs]
  rw [he]
  unfold properSubsetsWeight
  apply eq_sub_iff_add_eq.mpr
  simpa [properSubsetsWeight, subsetWeight] using
    (Finset.sum_erase_add Finset.univ (subsetWeight x)
      (Finset.mem_univ (fun _ : V => true))).trans hall

theorem sum_markedSubsetWeight (root : V) (D : Finset V) (hD : root ∉ D) (x : V → R) :
    (∑ s : V → Bool, if isMarkedSubset root D s then subsetWeight x s else 0) =
      markedSubsetWeight root D x := by
  classical
  let allowed : V → Bool → Prop := fun i b => if i = root then b = false
    else if i ∈ D then b = true else True
  have ha (s : V → Bool) : (∀ i, allowed i (s i)) ↔ isMarkedSubset root D s := by
    constructor
    · intro h
      refine ⟨by simpa [allowed] using h root, ?_⟩
      intro i hi
      have hir : i ≠ root := by intro he; exact hD (he ▸ hi)
      simpa [allowed, hir, hi] using h i
    · rintro ⟨hr, hm⟩ i
      by_cases hir : i = root
      · subst i; simp [allowed, hr]
      · by_cases hi : i ∈ D <;> simp [allowed, hir, hi, hm]
  calc
    (∑ s : V → Bool, if isMarkedSubset root D s then subsetWeight x s else 0) =
        ∑ s : V → Bool, ∏ i, if allowed i (s i) then (if s i then x i else 1) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.prod_ite_zero]
      by_cases hm : isMarkedSubset root D s
      · have hs := (ha s).mpr hm
        simp only [if_pos hm, if_pos hs]
        rfl
      · have hs := mt (ha s).mp hm
        simp only [if_neg hm, if_neg hs]
    _ = ∏ i, ∑ b : Bool, if allowed i b then (if b then x i else 1) else 0 :=
      sum_prod_choices (fun (i : V) (b : Bool) =>
        if allowed i b then (if b then x i else 1) else 0)
    _ = markedSubsetWeight root D x := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hir : i = root <;> by_cases hi : i ∈ D <;>
        simp [allowed, markedSubsetWeight, hir, hi, add_comm]

omit [Fintype V] [DecidableEq V] in
theorem isTargetTuple_iff (root : V) (D : Finset V) {r : ℕ}
    (s : Fin (r+1) → V → Bool) :
    isTargetTuple root D s ↔ (∀ c, isProperSubset (s c)) ∧ isMarkedSubset root D (s 0) := by
  classical
  constructor
  · intro h
    have hm : isMarkedSubset root D (s 0) := by simpa [isTargetTuple] using h 0
    refine ⟨?_, hm⟩
    intro c
    by_cases hc : c = 0
    · subst c
      intro he
      have hz := congrFun he root
      simp [hm.1] at hz
    · simpa [isTargetTuple, hc] using h c
  · rintro ⟨hp, hm⟩ c
    by_cases hc : c = 0 <;> simp [hc, hp, hm]

theorem targetTuple_generating_function (root : V) (D : Finset V) (hD : root ∉ D)
    (r : ℕ) (x : V → R) :
    (∑ s : Fin (r+1) → V → Bool, if isTargetTuple root D s then
      ∏ c, subsetWeight x (s c) else 0) =
        properSubsetsWeight x ^ r * markedSubsetWeight root D x := by
  classical
  let g : Fin (r+1) → (V → Bool) → R := fun c s =>
    if (if c = 0 then isMarkedSubset root D s else isProperSubset s)
      then subsetWeight x s else 0
  calc
    (∑ s : Fin (r+1) → V → Bool, if isTargetTuple root D s then
        ∏ c, subsetWeight x (s c) else 0) = ∑ s : Fin (r+1) → V → Bool, ∏ c, g c (s c) := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [g, Fintype.prod_ite_zero, isTargetTuple]
      split_ifs <;> simp_all
    _ = ∏ c : Fin (r+1), ∑ s : V → Bool, g c s := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun _ : Fin (r+1) => (Finset.univ : Finset (V → Bool))) g).symm
    _ = _ := by
      rw [Fin.prod_univ_succ]
      simp [g, sum_markedSubsetWeight root D hD, sum_properSubsetWeight, mul_comm]

theorem event_term_coefficient (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (D : Finset V)
    (s : Fin r → V → Bool) (p : V →₀ ℕ) :
    ((∏ c, subsetWeight (MvPolynomial.X : V → MvPolynomial V ℚ) (s c)) *
      (eventMatrix C root f D s : Matrix V V (MvPolynomial V ℚ)).det).coeff p =
      if tupleMembership s = p then (sourceEventMatrix C root f D s : Matrix V V ℚ).det
      else 0 := by
  rw [tupleWeight_monomial]
  have hm : (eventMatrix C root f D s : Matrix V V (MvPolynomial V ℚ)) =
      MvPolynomial.C.mapMatrix (eventMatrix C root f D s : Matrix V V ℚ) :=
    (eventMatrix_map MvPolynomial.C C root f D s).symm
  rw [hm, ← RingHom.map_det, mul_comm, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, sourceEventMatrix_eq_eventMatrix]

/-- The exact finite membership-count identity in the published conjecture.
The left side sums the literal numerical event determinants over all tuples
with prescribed memberships. The right side counts proper tuples whose first
subset avoids the root and contains every marked vertex. -/
theorem source_event_membership_count (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin (r+1)) (hf : Function.Surjective f)
    (D : Finset V) (hD : root ∉ D) (p : V →₀ ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Fin (r+1) → V → Bool)).filter
      (fun s => tupleMembership s = p),
      (sourceEventMatrix C root f D s : Matrix V V ℚ).det) =
    (((Finset.univ : Finset (Fin (r+1) → V → Bool)).filter
      (fun s => isTargetTuple root D s ∧ tupleMembership s = p)).card : ℚ) := by
  classical
  have hp := event_generating_function C root f hf D hD
  rw [← targetTuple_generating_function root D hD r
    (MvPolynomial.X : V → MvPolynomial V ℚ)] at hp
  have hc := congrArg (fun P : MvPolynomial V ℚ => P.coeff p) hp
  simp only [MvPolynomial.coeff_sum, event_term_coefficient] at hc
  rw [Finset.sum_filter]
  rw [hc]
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases ht : isTargetTuple root D s <;> by_cases hm : tupleMembership s = p <;>
    simp [ht, hm, tupleWeight_monomial]

/-- The normalized count identity. When the admissible sample is nonempty,
its left side is the average numerical event determinant; the unconditional
arithmetic identity uses total rational division. -/
theorem source_event_probability (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin (r+1)) (hf : Function.Surjective f)
    (D : Finset V) (hD : root ∉ D) (p : V →₀ ℕ) :
    ((∑ s ∈ (Finset.univ : Finset (Fin (r+1) → V → Bool)).filter
      (fun s => tupleMembership s = p),
      (sourceEventMatrix C root f D s : Matrix V V ℚ).det) /
      ((Finset.univ : Finset (Fin (r+1) → V → Bool)).filter
        (fun s => tupleMembership s = p)).card) =
    (((Finset.univ : Finset (Fin (r+1) → V → Bool)).filter
      (fun s => isTargetTuple root D s ∧ tupleMembership s = p)).card : ℚ) /
      ((Finset.univ : Finset (Fin (r+1) → V → Bool)).filter
        (fun s => tupleMembership s = p)).card := by
  rw [source_event_membership_count C root f hf D hD p]

end BernardiMorales
end

-- ===== from lean/Conjectures/BernardiMoralesFunctionalGraph.lean =====
section
set_option linter.unusedSimpArgs false

namespace BernardiMorales

open scoped Classical
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

def reachesRoot (δ : V → V) (root i : V) : Prop := ∃ n : ℕ, δ^[n] i = root

def isRootedTree (δ : V → V) (root : V) : Prop := ∀ i, reachesRoot δ root i

def functionalLaplacian (δ : V → V) (root : V) : Matrix V V ℚ :=
  fun i j => if i = root then (1 : Matrix V V ℚ) i j
    else (1 : Matrix V V ℚ) i j - if δ i = j then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem reachesRoot_step (δ : V → V) (root i : V) (hi : i ≠ root) :
    reachesRoot δ root (δ i) ↔ reachesRoot δ root i := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n+1, by simpa only [Function.iterate_succ_apply] using hn⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim (hi hn)
    | succ n => exact ⟨n, by simpa only [Function.iterate_succ_apply] using hn⟩

theorem functionalLaplacian_det_of_tree (δ : V → V) (root : V)
    (ht : isRootedTree δ root) : (functionalLaplacian δ root).det = 1 := by
  classical
  let d : V → ℕ := fun i => Nat.find (ht i)
  have hd (i : V) : δ^[d i] i = root := Nat.find_spec (ht i)
  have hstep (i : V) (hi : i ≠ root) : d (δ i) < d i := by
    have hn : d i ≠ 0 := by
      intro hz
      have he := hd i
      rw [hz] at he
      exact hi he
    obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hh : δ^[n] (δ i) = root := by
      have h := hd i
      rw [he, Function.iterate_succ_apply] at h
      exact h
    have hle : d (δ i) ≤ n := Nat.find_min' (ht (δ i)) hh
    rw [he]
    exact Nat.lt_succ_of_le hle
  have hdiag (i j : V) (he : d i = d j) :
      functionalLaplacian δ root i j = (1 : Matrix V V ℚ) i j := by
    by_cases hi : i = root
    · simp [functionalLaplacian, hi]
    · have hn : δ i ≠ j := by
        intro hj
        have hs := hstep i hi
        rw [hj, he] at hs
        exact (Nat.lt_irrefl _ hs)
      simp [functionalLaplacian, hi, hn]
  let b : V → OrderDual ℕ := fun i => d i
  have htri : (functionalLaplacian δ root).BlockTriangular b := by
    intro i j hlt
    change d i < d j at hlt
    have hij : i ≠ j := by intro he; subst j; exact (Nat.lt_irrefl _ hlt)
    by_cases hi : i = root
    · subst i
      simp [functionalLaplacian, Matrix.one_apply, hij]
    · have hn : δ i ≠ j := by
        intro he
        have hs := hstep i hi
        rw [he] at hs
        exact Nat.lt_asymm hlt hs
      simp [functionalLaplacian, hi, hn, Matrix.one_apply, hij]
  rw [htri.det]
  apply Finset.prod_eq_one
  intro a _
  have he : (functionalLaplacian δ root).toSquareBlock b a = 1 := by
    ext i j
    change functionalLaplacian δ root i.val j.val = (1 : Matrix _ _ ℚ) i j
    rw [hdiag i j (i.property.trans j.property.symm)]
    simp [Matrix.one_apply, Subtype.ext_iff]
  rw [he, Matrix.det_one]

theorem functionalLaplacian_det_of_not_tree (δ : V → V) (root : V)
    (ht : ¬ isRootedTree δ root) : (functionalLaplacian δ root).det = 0 := by
  classical
  let v : V → ℚ := fun i => if reachesRoot δ root i then 0 else 1
  have hv : v ≠ 0 := by
    intro he
    apply ht
    intro i
    have hz := congrFun he i
    by_contra hi
    simp [v, hi] at hz
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv, ?_⟩
  funext i
  by_cases hi : i = root
  · subst i
    have hr : reachesRoot δ root root := ⟨0, rfl⟩
    have hrow : functionalLaplacian δ root root = (1 : Matrix V V ℚ) root := by
      funext j
      simp [functionalLaplacian]
    change dotProduct (functionalLaplacian δ root root) v = 0
    rw [hrow]
    change ((1 : Matrix V V ℚ) *ᵥ v) root = 0
    rw [Matrix.one_mulVec]
    simp [v, hr]
  · have hs : v (δ i) = v i := by simp [v, reachesRoot_step δ root i hi]
    simp [Matrix.mulVec, dotProduct, functionalLaplacian, hi, sub_mul,
      Finset.sum_sub_distrib, Matrix.one_apply, hs]

/-- The directed functional graph is a tree to the root exactly when its
rooted Laplacian determinant is one. Every other graph has determinant zero. -/
theorem functionalLaplacian_det (δ : V → V) (root : V) :
    (functionalLaplacian δ root).det = if isRootedTree δ root then 1 else 0 := by
  classical
  by_cases ht : isRootedTree δ root
  · simp [ht, functionalLaplacian_det_of_tree δ root ht]
  · simp [ht, functionalLaplacian_det_of_not_tree δ root ht]

end BernardiMorales
end

-- ===== from lean/Conjectures/BernardiMoralesVacancy.lean =====
section
set_option linter.unusedSimpArgs false

namespace BernardiMorales

open Finset Matrix

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

def properWeight (q : V → R) (s : V → Bool) : R :=
  if s = (fun _ => true) then 0 else weight q s

def properAverage (q : V → R) (F : (V → Bool) → R) : R :=
  ∑ s, properWeight q s * F s

theorem properAverage_eq (q : V → R) (F : (V → Bool) → R) :
    properAverage q F = average q F - (∏ i, q i) * F (fun _ => true) := by
  have he : properAverage q F =
      ∑ s ∈ Finset.univ.erase (fun _ : V => true), weight q s * F s := by
    rw [← Finset.filter_ne']
    simp [properAverage, properWeight, Finset.sum_filter]
  rw [he]
  apply eq_sub_iff_add_eq.mpr
  change (∑ s ∈ Finset.univ.erase (fun _ : V => true), weight q s * F s) +
    (∏ i, q i) * F (fun _ => true) = ∑ s, weight q s * F s
  have hfull : weight q (fun _ : V => true) = ∏ i, q i := by simp [weight, bitWeight]
  rw [← hfull]
  exact Finset.sum_erase_add Finset.univ (fun s => weight q s * F s)
    (Finset.mem_univ (fun _ : V => true))

theorem properAverage_const (q : V → R) (a : R) :
    properAverage q (fun _ => a) = (1 - ∏ i, q i) * a := by
  rw [properAverage_eq, average_const]
  ring

theorem replaceRows_vacancy_full (C : CyclicOrder V) (A : Finset V) (ha : A.Nonempty)
    (B : Matrix V V R) :
    (replaceRows A (fun _ => (0 : R)) (intervalKernel C.pred (fun _ => 1)) B).det = 0 := by
  obtain ⟨i, hi⟩ := ha
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  simp [replaceRows, hi]

theorem replaceRows_vacancy_binary_det (C : CyclicOrder V) (root : V)
    (A : Finset V) (ha : A.Nonempty) (hr : root ∉ A)
    (B : Matrix V V R) (hB : ∀ j, B root j = 1) (s : V → Bool) :
    (replaceRows A (fun i => 1 - bitValue (s i))
      (intervalKernel C.pred (fun i => bitValue (s i))) B).det =
    (diagonalRows A (fun i => 1 - bitValue (s i))
      (B * cycleMatrix C.pred (fun i => bitValue (s i)))).det := by
  by_cases hs : ∀ i, s i = true
  · have hv : (fun i => (bitValue (s i) : R)) = fun _ => 1 := by
      funext i
      simp [bitValue, hs]
    have hd : (fun i => (1 - bitValue (s i) : R)) = fun _ => 0 := by
      funext i
      simp [bitValue, hs]
    rw [hd, hv]
    rw [replaceRows_vacancy_full C A ha B]
    symm
    apply Matrix.det_eq_zero_of_row_eq_zero root
    intro j
    rw [mul_cycleMatrix]
    simp [diagonalRows, hr, hB]
  · have hp : (∏ i, (bitValue (s i) : R)) = 0 := by simp [binary_product, hs]
    have hW : (cycleMatrix C.pred (fun i => (bitValue (s i) : R))).det = 1 := by
      rw [cycleMatrix_det, hp, sub_zero]
    have hK : intervalKernel C.pred (fun i => (bitValue (s i) : R)) *
        cycleMatrix C.pred (fun i => bitValue (s i)) = 1 := by
      rw [intervalKernel_mul_cycleMatrix, hp, sub_zero, one_smul]
    rw [← replaceRows_mul A _ _ B _ hK, Matrix.det_mul, hW, mul_one]

variable {K : Type*} [Field K]

/-- Proper-subset averaging works even for an empty color fiber: an unused
color contributes its total proper-subset weight. Thus surjectivity is not
needed for the tree identity. -/
theorem properAverage_replaceRows_vacancy (C : CyclicOrder V) (root : V)
    (A : Finset V) (hr : root ∉ A) (B : Matrix V V K) (hB : ∀ j, B root j = 1)
    (q : V → K) (hq : 1 - ∏ i, q i ≠ 0) :
    properAverage q (fun s => (replaceRows A (fun i => 1 - bitValue (s i))
      (intervalKernel C.pred (fun i => bitValue (s i))) B).det) =
      (1 - ∏ i, q i) * (replaceRows A (fun i => 1 - q i) (meanKernel C q) B).det := by
  by_cases ha : A.Nonempty
  · have hfull : (replaceRows A (fun _ => 1 - (bitValue true : K))
        (intervalKernel C.pred (fun _ => bitValue true)) B).det = 0 := by
      simpa [bitValue] using replaceRows_vacancy_full C A ha B
    rw [properAverage_eq, hfull, mul_zero, sub_zero]
    simp_rw [replaceRows_vacancy_binary_det C root A ha hr B hB, mul_cycleMatrix]
    change average q (fun s => (diagonalRows A (fun i => 1 - bitValue (s i))
      (Matrix.of fun i j => B i j - bitValue (s j) * B i (C.pred j))).det) = _
    rw [average_diagonalRows_columns q A (fun _ b => 1 - bitValue b)
      (fun j b i => B i j - bitValue b * B i (C.pred j))]
    have hd (i : V) : (∑ b : Bool, bitWeight (q i) b * (1 - bitValue b)) = 1 - q i := by
      simp [bitWeight, bitValue]
    have hc (i j : V) :
        (∑ b : Bool, bitWeight (q j) b * (B i j - bitValue b * B i (C.pred j))) =
          B i j - q j * B i (C.pred j) := by
      simp [bitWeight, bitValue]
      ring
    simp_rw [hd, hc]
    rw [← mul_cycleMatrix]
    change (diagonalRows A (fun i => 1 - q i) (B * cycleMatrix C.pred q)).det = _
    rw [← replaceRows_mul A _ _ B _ (meanKernel_mul C q hq),
      Matrix.det_mul, cycleMatrix_det, mul_comm]
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    subst A
    have hz (d : V → K) (M : Matrix V V K) : replaceRows ∅ d M B = B := by
      ext i j
      simp [replaceRows]
    simp_rw [hz]
    exact properAverage_const q B.det

def vacancyMatrix (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (s : Fin r → V → Bool) : Matrix V V R :=
  colorMatrix root f (fun c => Matrix.of fun i j =>
    (1 - bitValue (s c i)) * intervalKernel C.pred (fun v => bitValue (s c v)) i j)

noncomputable def meanVacancyMatrix (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (q : V → K) : Matrix V V K :=
  colorMatrix root f (fun _ => Matrix.of fun i j => (1 - q i) * meanKernel C q i j)

theorem properAverage_vacancyMatrix (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (q : V → K) (hq : 1 - ∏ i, q i ≠ 0) :
    (∑ s : Fin r → V → Bool, (∏ c, properWeight q (s c)) *
      (vacancyMatrix C root f s).det) =
      (1 - ∏ i, q i) ^ r * (meanVacancyMatrix C root f q).det := by
  apply (sum_product_replace r (fun _ => properWeight q)
    (fun _ s => Matrix.of fun i j => (1 - bitValue (s i)) *
      intervalKernel C.pred (fun v => bitValue (s v)) i j)
    (fun _ => Matrix.of fun i j => (1 - q i) * meanKernel C q i j)
    (fun _ => 1 - ∏ i, q i) (fun H => (colorMatrix root f H).det) ?_).trans
  · simp [meanVacancyMatrix]
  · intro c H
    simp_rw [colorMatrix_update]
    exact properAverage_replaceRows_vacancy C root (colorFiber root f c)
      (root_not_colorFiber root f c) (colorMatrix root f H)
      (by intro j; simp [colorMatrix]) q hq

theorem meanVacancyMatrix_det (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (q : V → K) (hq : 1 - ∏ i, q i ≠ 0) :
    (1 - ∏ i, q i) * (meanVacancyMatrix C root f q).det = ∏ i, (1 - q i) := by
  have he : meanVacancyMatrix C root f q =
      replaceRows (Finset.univ.erase root) (fun i => 1 - q i) (meanKernel C q)
        (Matrix.of fun _ _ => 1) := by
    ext i j
    by_cases hi : i = root <;> simp [meanVacancyMatrix, colorMatrix, replaceRows, hi]
  rw [he, mul_comm, ← cycleMatrix_det C q, ← Matrix.det_mul,
    replaceRows_mul _ _ _ _ _ (meanKernel_mul C q hq), det_diagonal_except_root,
    mul_cycleMatrix]
  simp only [Matrix.of_apply, mul_one]
  exact Finset.mul_prod_erase Finset.univ (fun i : V => (1 - q i : K)) (Finset.mem_univ root)

theorem weighted_vacancy_identity (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin (r+1)) (q : V → K) (hq : 1 - ∏ i, q i ≠ 0) :
    (∑ s : Fin (r+1) → V → Bool, (∏ c, properWeight q (s c)) *
      (vacancyMatrix C root f s).det) =
      (1 - ∏ i, q i) ^ r * ∏ i, (1 - q i) := by
  rw [properAverage_vacancyMatrix C root f q hq, pow_succ, mul_assoc,
    meanVacancyMatrix_det C root f q hq]

end BernardiMorales
end

-- ===== from lean/Conjectures/BernardiMoralesDelta.lean =====
section
set_option linter.unusedSimpArgs false

namespace BernardiMorales

open scoped Classical
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A complement successor is outside `S` and all vertices strictly between
`i` and it in the cyclic order belong to `S`. This includes the full cyclic
walk back to `i` when `i` is the only vertex outside `S`. -/
def complementSuccessor (C : CyclicOrder V) (s : V → Bool) (i j : V) : Prop :=
  s j = false ∧ intervalEvent C s i (C.pred j)

theorem complementSuccessor_indicator (C : CyclicOrder V) (s : V → Bool) (i j : V) :
    (if complementSuccessor C s i j then (1 : ℚ) else 0) =
      (1 - bitValue (s j)) * intervalKernel C.pred (fun v => bitValue (s v)) i (C.pred j) := by
  classical
  rw [intervalKernel_binary]
  cases hs : s j <;> by_cases hi : intervalEvent C s i (C.pred j) <;>
    simp [complementSuccessor, hs, hi, intervalEvent, bitValue] at *

theorem complementSuccessor_unique (C : CyclicOrder V) (s : V → Bool)
    (hs : s ≠ fun _ => true) (i : V) : ∃! j, complementSuccessor C s i j := by
  classical
  have hproper : ¬ ∀ v, s v = true := by
    intro he
    exact hs (funext he)
  have hp : (∏ v, (bitValue (s v) : ℚ)) = 0 := by simp [binary_product, hproper]
  have hw : intervalKernel C.pred (fun v => (bitValue (s v) : ℚ)) *
      cycleMatrix C.pred (fun v => bitValue (s v)) = 1 := by
    rw [intervalKernel_mul_cycleMatrix, hp, sub_zero, one_smul]
  have hrow (j : V) :
      intervalKernel C.pred (fun v => (bitValue (s v) : ℚ)) i j -
        bitValue (s j) * intervalKernel C.pred (fun v => bitValue (s v)) i (C.pred j) =
          (1 : Matrix V V ℚ) i j := by
    simpa only [mul_cycleMatrix] using congrArg (fun M : Matrix V V ℚ => M i j) hw
  have hsum : (∑ j, if complementSuccessor C s i j then (1 : ℚ) else 0) = 1 := by
    simp_rw [complementSuccessor_indicator]
    have hsums := congrArg (fun t : V → ℚ => ∑ j, t j) (funext hrow)
    have hperm : (∑ j, intervalKernel C.pred (fun v => (bitValue (s v) : ℚ)) i (C.pred j)) =
        ∑ j, intervalKernel C.pred (fun v => (bitValue (s v) : ℚ)) i j :=
      Equiv.sum_comp C.pred _
    simp only [Finset.sum_sub_distrib] at hsums
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [hperm]
    simpa [Matrix.one_apply] using hsums
  have hcard : ((Finset.univ.filter (complementSuccessor C s i)).card : ℚ) = 1 := by
    simpa only [Finset.sum_boole] using hsum
  have hc : (Finset.univ.filter (complementSuccessor C s i)).card = 1 := Nat.cast_inj.mp hcard
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
  refine ⟨j, ?_, ?_⟩
  · have hm : j ∈ Finset.univ.filter (complementSuccessor C s i) := by rw [hj]; simp
    exact (Finset.mem_filter.mp hm).2
  · intro z hz
    have hm : z ∈ Finset.univ.filter (complementSuccessor C s i) := by simp [hz]
    rw [hj] at hm
    exact Finset.mem_singleton.mp hm

/-- The source delta rule: selected vertices stay fixed; an unselected vertex
moves to the next unselected vertex in the cyclic order. -/
noncomputable def delta (C : CyclicOrder V) (s : V → Bool) (hs : s ≠ fun _ => true) (i : V) : V :=
  if s i then i else Classical.choose (complementSuccessor_unique C s hs i)

theorem delta_selected (C : CyclicOrder V) (s : V → Bool) (hs : s ≠ fun _ => true)
    (i : V) (hi : s i = true) : delta C s hs i = i := by simp [delta, hi]

theorem delta_unselected (C : CyclicOrder V) (s : V → Bool) (hs : s ≠ fun _ => true)
    (i : V) (hi : s i = false) : complementSuccessor C s i (delta C s hs i) := by
  simp only [delta, hi, Bool.false_eq_true, ite_false]
  exact (Classical.choose_spec (complementSuccessor_unique C s hs i)).1

theorem delta_difference (C : CyclicOrder V) (s : V → Bool) (hs : s ≠ fun _ => true)
    (i j : V) :
    (1 - (bitValue (s i) : ℚ)) *
      (intervalKernel C.pred (fun v => bitValue (s v)) i j -
        intervalKernel C.pred (fun v => bitValue (s v)) i (C.pred j)) =
    (1 : Matrix V V ℚ) i j - if delta C s hs i = j then 1 else 0 := by
  classical
  cases hi : s i
  · have hproper : ¬ ∀ v, s v = true := by intro he; exact hs (funext he)
    have hp : (∏ v, (bitValue (s v) : ℚ)) = 0 := by simp [binary_product, hproper]
    have hw := intervalKernel_mul_cycleMatrix C (fun v => (bitValue (s v) : ℚ))
    rw [hp, sub_zero, one_smul, mul_cycleMatrix] at hw
    have he := congrArg (fun M : Matrix V V ℚ => M i j) hw
    have hsucc : complementSuccessor C s i j ↔ delta C s hs i = j := by
      constructor
      · intro hj
        have hu := (Classical.choose_spec (complementSuccessor_unique C s hs i)).2 j hj
        simpa [delta, hi] using hu.symm
      · intro hj
        rw [← hj]
        exact delta_unselected C s hs i hi
    have hind := complementSuccessor_indicator C s i j
    rw [hsucc] at hind
    have hbi : (bitValue false : ℚ) = 0 := rfl
    rw [hbi, sub_zero, one_mul]
    by_cases hd : delta C s hs i = j
    · simp only [if_pos hd] at hind ⊢
      linear_combination he + hind
    · simp only [if_neg hd] at hind ⊢
      linear_combination he + hind
  · rw [delta_selected C s hs i hi]
    simp [bitValue, hi, Matrix.one_apply]

noncomputable def deltaGraph (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (s : Fin r → V → Bool)
    (hs : ∀ c, s c ≠ fun _ => true) : V → V :=
  fun i => if hi : i = root then root else delta C (s (f ⟨i, hi⟩)) (hs _) i

theorem det_eq_of_root_columns (root : V) (M N : Matrix V V ℚ)
    (hM : ∀ j, M root j = (1 : Matrix V V ℚ) root j)
    (hN : ∀ j, N root j = (1 : Matrix V V ℚ) root j)
    (he : ∀ i j, j ≠ root → M i j = N i j) : M.det = N.det := by
  have hf (B : Matrix V V ℚ) (hB : ∀ j, B root j = (1 : Matrix V V ℚ) root j) :
      fixedRows {root} B = B := by
    ext i j
    by_cases hi : i = root
    · subst i; simp [fixedRows, hB]
    · simp [fixedRows, hi]
  have hc : fixedRowsCleared {root} M = fixedRowsCleared {root} N := by
    ext i j
    by_cases hj : j = root
    · simp [fixedRowsCleared, hj]
    · by_cases hi : i = root <;> simp [fixedRowsCleared, hj, hi, he i j hj]
  rw [← hf M hM, ← det_fixedRowsCleared, hc, det_fixedRowsCleared, hf N hN]

/-- The determinant of the vacancy interval matrix is exactly the rooted
functional-graph determinant of the literal delta successor rule. -/
theorem vacancyMatrix_det_functional (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (s : Fin r → V → Bool)
    (hs : ∀ c, s c ≠ fun _ => true) :
    (vacancyMatrix C root f s : Matrix V V ℚ).det =
      (functionalLaplacian (deltaGraph C root f s hs) root).det := by
  let q : V → ℚ := fun j => if j = root then 0 else 1
  let B : Matrix V V ℚ := cycleMatrix C.pred q
  have hB : B.det = 1 := by
    rw [cycleMatrix_det]
    have hp : (∏ j, q j) = 0 := Finset.prod_eq_zero (Finset.mem_univ root) (by simp [q])
    rw [hp, sub_zero]
  rw [← mul_one (vacancyMatrix C root f s : Matrix V V ℚ).det, ← hB, ← Matrix.det_mul]
  apply det_eq_of_root_columns root
  · intro j
    rw [mul_cycleMatrix]
    by_cases hj : j = root
    · subst j; simp [vacancyMatrix, colorMatrix, q, Matrix.one_apply]
    · simp [vacancyMatrix, colorMatrix, q, hj, Matrix.one_apply, Ne.symm hj]
  · intro j
    simp [functionalLaplacian]
  · intro i j hj
    rw [mul_cycleMatrix]
    by_cases hi : i = root
    · subst i
      simp [vacancyMatrix, colorMatrix, functionalLaplacian, q, hj, Matrix.one_apply, Ne.symm hj]
    · simp only [functionalLaplacian, hi, ite_false, deltaGraph, dite_false]
      simpa [vacancyMatrix, colorMatrix, hi, q, hj, mul_sub] using
        delta_difference C (s (f ⟨i, hi⟩)) (hs _) i j

theorem vacancyMatrix_tree_indicator (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (s : Fin r → V → Bool)
    (hs : ∀ c, s c ≠ fun _ => true) :
    (vacancyMatrix C root f s : Matrix V V ℚ).det =
      if isRootedTree (deltaGraph C root f s hs) root then 1 else 0 := by
  rw [vacancyMatrix_det_functional C root f s hs, functionalLaplacian_det]

end BernardiMorales
end

-- ===== from lean/Conjectures/BernardiMoralesTree.lean =====
section
set_option linter.unusedSimpArgs false

namespace BernardiMorales

open scoped Classical
open Finset Matrix MvPolynomial

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

def properSubsetMonomial (x : V → R) (s : V → Bool) : R :=
  if s = (fun _ => true) then 0 else subsetWeight x s

variable {K : Type*} [Field K]

omit [DecidableEq V] in
theorem odds_properWeight (x : V → K) (hx : ∀ i, 1 + x i ≠ 0) (s : V → Bool) :
    properWeight (oddsParameter x) s = properSubsetMonomial x s / allSubsetsWeight x := by
  by_cases hs : s = (fun _ => true)
  · simp [properWeight, properSubsetMonomial, hs]
  · simp [properWeight, properSubsetMonomial, hs, odds_weight x hx]

omit [DecidableEq V] in
theorem odds_vacancy_product (x : V → K) (hx : ∀ i, 1 + x i ≠ 0) :
    (∏ i : V, (1 - oddsParameter x i : K)) = 1 / allSubsetsWeight x := by
  have he (i : V) : 1 - oddsParameter x i = 1 / (1 + x i) := by
    unfold oddsParameter
    field_simp [hx i]
    ring
  simp_rw [he]
  rw [Finset.prod_div_distrib]
  simp [allSubsetsWeight]

theorem vacancy_generating_function_field (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin (r+1)) (x : V → K)
    (hx : ∀ i, 1 + x i ≠ 0) (hF : properSubsetsWeight x ≠ 0) :
    (∑ s : Fin (r+1) → V → Bool, (∏ c, properSubsetMonomial x (s c)) *
      (vacancyMatrix C root f s).det) = properSubsetsWeight x ^ r := by
  have hG : allSubsetsWeight x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (by intro i _; exact hx i)
  have hq : 1 - ∏ i, oddsParameter x i ≠ 0 := by
    rw [odds_delta x hx]
    exact div_ne_zero hF hG
  have h := weighted_vacancy_identity C root f (oddsParameter x) hq
  simp_rw [odds_properWeight x hx, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, div_mul_eq_mul_div] at h
  rw [← Finset.sum_div, odds_delta x hx, odds_vacancy_product x hx] at h
  apply (div_eq_iff (pow_ne_zero _ hG)).mp at h
  rw [h, div_pow, pow_succ]
  field_simp [hG]

variable {S : Type*} [CommRing S]

omit [DecidableEq V] in
theorem properSubsetMonomial_map (φ : R →+* S) (x : V → R) (s : V → Bool) :
    φ (properSubsetMonomial x s) = properSubsetMonomial (fun i => φ (x i)) s := by
  by_cases hs : s = (fun _ => true) <;>
    simp [properSubsetMonomial, hs, subsetWeight_map]

theorem vacancyMatrix_map (φ : R →+* S) (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (s : Fin r → V → Bool) :
    φ.mapMatrix (vacancyMatrix C root f s : Matrix V V R) = vacancyMatrix C root f s := by
  have hk (t : V → Bool) (i j : V) :
      φ (intervalKernel C.pred (fun v => (bitValue (t v) : R)) i j) =
        intervalKernel C.pred (fun v => (bitValue (t v) : S)) i j := by
    rw [intervalKernel_binary, intervalKernel_binary]
    split_ifs <;> simp
  ext i j
  change φ (vacancyMatrix C root f s i j) = vacancyMatrix C root f s i j
  by_cases hi : i = root
  · simp [vacancyMatrix, colorMatrix, hi]
  · simp only [vacancyMatrix, colorMatrix, hi, dite_false, Matrix.of_apply, map_mul, hk]
    congr 1
    cases s (f ⟨i, hi⟩) i <;> simp [bitValue]

theorem vacancy_generating_function (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin (r+1)) :
    (∑ s : Fin (r+1) → V → Bool,
      (∏ c, properSubsetMonomial (MvPolynomial.X : V → MvPolynomial V ℚ) (s c)) *
        (vacancyMatrix C root f s : Matrix V V (MvPolynomial V ℚ)).det) =
      properSubsetsWeight (MvPolynomial.X : V → MvPolynomial V ℚ) ^ r := by
  let P := MvPolynomial V ℚ
  let L := FractionRing P
  let φ : P →+* L := algebraMap P L
  let x : V → L := fun i => φ (MvPolynomial.X i)
  have hφ : Function.Injective φ := IsFractionRing.injective P L
  have hx : ∀ i, 1 + x i ≠ 0 := by
    intro i hi
    have hp : (1 + MvPolynomial.X i : P) = 0 := hφ (by simpa [x, map_add] using hi)
    have hc := congrArg (MvPolynomial.constantCoeff : P →+* ℚ) hp
    simp at hc
  have hF : properSubsetsWeight x ≠ 0 := by
    intro hz
    have hp : properSubsetsWeight (MvPolynomial.X : V → P) = 0 :=
      hφ (by simpa only [properSubsetsWeight_map, map_zero] using hz)
    have hc := congrArg (MvPolynomial.constantCoeff : P →+* ℚ) hp
    have hpz : (∏ _i : V, (0 : ℚ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ root) rfl
    simp [properSubsetsWeight, allSubsetsWeight, map_prod, hpz] at hc
  apply hφ
  simpa only [map_sum, map_mul, map_prod, map_pow, properSubsetMonomial_map,
    properSubsetsWeight_map, RingHom.map_det, vacancyMatrix_map]
    using vacancy_generating_function_field C root f x hx hF

def isProperTuple {r : ℕ} (s : Fin r → V → Bool) : Prop := ∀ c, s c ≠ fun _ => true

def isDeltaTreeTuple (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (s : Fin r → V → Bool) : Prop :=
  ∃ hs : isProperTuple s, isRootedTree (deltaGraph C root f s hs) root

theorem isDeltaTreeTuple_iff (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (s : Fin r → V → Bool) (hs : isProperTuple s) :
    isDeltaTreeTuple C root f s ↔ isRootedTree (deltaGraph C root f s hs) root := by
  constructor
  · rintro ⟨hs', ht⟩
    exact ht
  · exact fun ht => ⟨hs, ht⟩

omit [DecidableEq V] in
theorem product_properSubsetMonomial {r : ℕ} (x : V → R) (s : Fin r → V → Bool) :
    (∏ c, properSubsetMonomial x (s c)) =
      if isProperTuple s then ∏ c, subsetWeight x (s c) else 0 := by
  have he (c : Fin r) : properSubsetMonomial x (s c) =
      if s c ≠ (fun _ => true) then subsetWeight x (s c) else 0 := by
    by_cases hc : s c = (fun _ => true) <;> simp [properSubsetMonomial, hc]
  simp_rw [he, Fintype.prod_ite_zero]
  unfold isProperTuple
  split_ifs <;> rfl

theorem properTuple_generating_function (r : ℕ) (x : V → R) :
    (∑ s : Fin r → V → Bool, ∏ c, properSubsetMonomial x (s c)) = properSubsetsWeight x ^ r := by
  have he : (∑ s : V → Bool, properSubsetMonomial x s) = properSubsetsWeight x := by
    convert sum_properSubsetWeight x using 1
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s = (fun _ => true) <;> simp [properSubsetMonomial, isProperSubset, hs]
  calc
    (∑ s : Fin r → V → Bool, ∏ c, properSubsetMonomial x (s c)) =
        ∏ _c : Fin r, ∑ s : V → Bool, properSubsetMonomial x s := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset (V → Bool)))
          (fun _ s => properSubsetMonomial x s)).symm
    _ = _ := by simp [he]

theorem tree_term_coefficient (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (s : Fin r → V → Bool) (p : V →₀ ℕ) :
    ((∏ c, properSubsetMonomial (MvPolynomial.X : V → MvPolynomial V ℚ) (s c)) *
      (vacancyMatrix C root f s : Matrix V V (MvPolynomial V ℚ)).det).coeff p =
      if isDeltaTreeTuple C root f s ∧ tupleMembership s = p then (1 : ℚ) else 0 := by
  rw [product_properSubsetMonomial]
  by_cases hs : isProperTuple s
  · rw [if_pos hs, tupleWeight_monomial]
    have hm : (vacancyMatrix C root f s : Matrix V V (MvPolynomial V ℚ)) =
        MvPolynomial.C.mapMatrix (vacancyMatrix C root f s : Matrix V V ℚ) :=
      (vacancyMatrix_map MvPolynomial.C C root f s).symm
    rw [hm, ← RingHom.map_det, mul_comm, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, vacancyMatrix_tree_indicator C root f s hs,
      isDeltaTreeTuple_iff C root f s hs]
    by_cases ht : isRootedTree (deltaGraph C root f s hs) root <;>
      by_cases hp : tupleMembership s = p <;> simp [ht, hp]
  · have ht : ¬ isDeltaTreeTuple C root f s := by
      rintro ⟨h, _⟩
      exact hs h
    simp [hs, ht]

/-- The delta-process tree count for every fixed color map, including maps
that omit colors. This is the exact all-membership-vectors count asserted by
the source probability formula. -/
theorem delta_tree_membership_count (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin (r+1)) (p : V →₀ ℕ) :
    ((Finset.univ : Finset (Fin (r+1) → V → Bool)).filter
      (fun s => isDeltaTreeTuple C root f s ∧ tupleMembership s = p)).card =
    ((Finset.univ : Finset (Fin r → V → Bool)).filter
      (fun s => isProperTuple s ∧ tupleMembership s = p)).card := by
  have hp := vacancy_generating_function C root f
  rw [← properTuple_generating_function r (MvPolynomial.X : V → MvPolynomial V ℚ)] at hp
  have hc := congrArg (fun P : MvPolynomial V ℚ => P.coeff p) hp
  simp only [MvPolynomial.coeff_sum, tree_term_coefficient] at hc
  have he : (((Finset.univ : Finset (Fin (r+1) → V → Bool)).filter
      (fun s => isDeltaTreeTuple C root f s ∧ tupleMembership s = p)).card : ℚ) =
      (((Finset.univ : Finset (Fin r → V → Bool)).filter
        (fun s => isProperTuple s ∧ tupleMembership s = p)).card : ℚ) := by
    simp only [Finset.natCast_card_filter]
    rw [hc]
    apply Finset.sum_congr rfl
    intro s _
    rw [product_properSubsetMonomial]
    by_cases hs : isProperTuple s <;> by_cases hsp : tupleMembership s = p <;>
      simp [hs, hsp, tupleWeight_monomial]
  exact Nat.cast_inj.mp he

end BernardiMorales
end

-- ===== from lean/Conjectures/BernardiMoralesProbability.lean =====
section
set_option linter.unusedSimpArgs false

namespace BernardiMorales

open scoped Classical
open Finset Matrix

variable {V Ω : Type*} [Fintype V] [DecidableEq V]

/-- Signed normalized intersection-event counts. On a nonempty sample,
this is the source probability determinant: for each permutation take the
uniform probability of the intersection of its entry events, then form the
signed sum. The count formula uses total rational division on empty samples. -/
noncomputable def probabilityDeterminant (A : Finset Ω) (M : Ω → Matrix V V ℚ) : ℚ :=
  ∑ σ : Equiv.Perm V, ((Equiv.Perm.sign σ : ℤ) : ℚ) *
    (((A.filter (fun ω => ∀ i, M ω (σ i) i = 1)).card : ℚ) / A.card)

theorem sum_det_eq_signed_event_counts (A : Finset Ω) (M : Ω → Matrix V V ℚ)
    (hM : ∀ ω ∈ A, ∀ i j, M ω i j = 0 ∨ M ω i j = 1) :
    (∑ ω ∈ A, (M ω).det) =
      ∑ σ : Equiv.Perm V, ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        ((A.filter (fun ω => ∀ i, M ω (σ i) i = 1)).card : ℚ) := by
  simp_rw [Matrix.det_apply']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  congr 1
  by_cases hall : ∀ i, M ω (σ i) i = 1
  · rw [if_pos hall]
    apply Finset.prod_eq_one
    intro i _
    exact hall i
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases hM ω hω (σ i) i with hzero | hone
    · exact hzero
    · exact False.elim (hi hone)

theorem probabilityDeterminant_eq_average (A : Finset Ω) (M : Ω → Matrix V V ℚ)
    (hM : ∀ ω ∈ A, ∀ i j, M ω i j = 0 ∨ M ω i j = 1) :
    probabilityDeterminant A M = (∑ ω ∈ A, (M ω).det) / A.card := by
  rw [sum_det_eq_signed_event_counts A M hM, Finset.sum_div]
  simp only [probabilityDeterminant, mul_div_assoc]

theorem sourceEventMatrix_binary (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin r) (D : Finset V)
    (s : Fin r → V → Bool) (i j : V) :
    (sourceEventMatrix C root f D s : Matrix V V ℚ) i j = 0 ∨
      (sourceEventMatrix C root f D s : Matrix V V ℚ) i j = 1 := by
  simp only [sourceEventMatrix, indicatorJ, indicatorI]
  split_ifs <;> simp

/-- The normalized finite-count form of Conjecture 28. On a nonempty
admissible sample this is the source probability determinant. The identity
holds for every fixed surjection before any averaging over surjections. -/
theorem source_probability_determinant (C : CyclicOrder V) (root : V) {r : ℕ}
    (f : {i : V // i ≠ root} → Fin (r+1)) (hf : Function.Surjective f)
    (D : Finset V) (hD : root ∉ D) (p : V →₀ ℕ) :
    probabilityDeterminant
      ((Finset.univ : Finset (Fin (r+1) → V → Bool)).filter (fun s => tupleMembership s = p))
      (fun s => sourceEventMatrix C root f D s) =
    (((Finset.univ : Finset (Fin (r+1) → V → Bool)).filter
      (fun s => isTargetTuple root D s ∧ tupleMembership s = p)).card : ℚ) /
      ((Finset.univ : Finset (Fin (r+1) → V → Bool)).filter
        (fun s => tupleMembership s = p)).card := by
  rw [probabilityDeterminant_eq_average _ _
    (by intro s _ i j; exact sourceEventMatrix_binary C root f D s i j)]
  rw [source_event_membership_count C root f hf D hD p]

end BernardiMorales
end

-- ===== from lean/Conjectures/BernardiMorales.lean =====
section
/-!
# Bernardi–Morales delta process

Exact finite count formulations of both published conjectures, in the usual
cyclic order. The parameter `n` gives `n+2` vertices and `r` gives `r+1` colors.
The root is the last vertex. Subsets are Boolean membership functions, and
`tupleMembership` counts each vertex's memberships.

The tree theorem allows every fixed color map, including nonsurjective maps.
The stronger event theorem uses every fixed surjection. Its matrix entries
are the source interval and marked interval events, including full subsets.
-/

namespace BernardiMorales

open scoped Classical
open Finset Matrix

/-- Conjecture 27, in the stronger fixed-map form: the number of proper
subset tuples whose literal delta graph is a tree equals the number of
proper tuples with one fewer color and the same vertex memberships. -/
theorem bernardi_morales_delta (n r : ℕ)
    (f : {i : Fin (n+2) // i ≠ Fin.last (n+1)} → Fin (r+1))
    (p : Fin (n+2) →₀ ℕ) :
    ((Finset.univ : Finset (Fin (r+1) → Fin (n+2) → Bool)).filter
      (fun s => isDeltaTreeTuple (standardCyclicOrder n) (Fin.last (n+1)) f s ∧
        tupleMembership s = p)).card =
    ((Finset.univ : Finset (Fin r → Fin (n+2) → Bool)).filter
      (fun s => isProperTuple s ∧ tupleMembership s = p)).card :=
  delta_tree_membership_count (standardCyclicOrder n) (Fin.last (n+1)) f p

/-- Conjecture 28: the sum of the source event determinants over arbitrary
subset tuples of prescribed memberships is the number of proper tuples
whose first subset contains the marked set and avoids the root. -/
theorem bernardi_morales_event (n r : ℕ)
    (f : {i : Fin (n+2) // i ≠ Fin.last (n+1)} → Fin (r+1))
    (hf : Function.Surjective f) (D : Finset (Fin (n+2))) (hD : Fin.last (n+1) ∉ D)
    (p : Fin (n+2) →₀ ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Fin (r+1) → Fin (n+2) → Bool)).filter
      (fun s => tupleMembership s = p),
      (sourceEventMatrix (standardCyclicOrder n) (Fin.last (n+1)) f D s :
        Matrix (Fin (n+2)) (Fin (n+2)) ℚ).det) =
    (((Finset.univ : Finset (Fin (r+1) → Fin (n+2) → Bool)).filter
      (fun s => isTargetTuple (Fin.last (n+1)) D s ∧ tupleMembership s = p)).card : ℚ) :=
  source_event_membership_count (standardCyclicOrder n) (Fin.last (n+1)) f hf D hD p

end BernardiMorales
end


namespace EventBridge

local notation "Pcycle" => Prove2MeCyclicEventDeterminant.cycle

lemma cycle_zero {k : ℕ} (i : Fin k) : Pcycle i 0 = i := by
  apply Fin.ext
  simp [Prove2MeCyclicEventDeterminant.cycle, Nat.mod_eq_of_lt i.isLt]

lemma cycle_card {k : ℕ} (i : Fin k) : Pcycle i k = i := by
  apply Fin.ext
  simp [Prove2MeCyclicEventDeterminant.cycle, Nat.mod_eq_of_lt i.isLt]

lemma pred_cycle_succ {n : ℕ} (i : Fin (n+2)) (t : ℕ) :
    (BernardiMorales.standardCyclicOrder n).pred (Pcycle i (t+1)) = Pcycle i t := by
  show (finRotate (n+2)).symm (Pcycle i (t+1)) = _
  rw [Equiv.symm_apply_eq, finRotate_succ_apply]
  apply Fin.ext
  rw [Fin.val_add]
  simp only [Prove2MeCyclicEventDeterminant.cycle, Fin.val_one]
  rw [Nat.mod_add_mod, Nat.add_assoc]

lemma pred_pow_cycle {n : ℕ} (i : Fin (n+2)) (t a : ℕ) :
    ((BernardiMorales.standardCyclicOrder n).pred ^ a) (Pcycle i (t + a)) = Pcycle i t := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, show t + (a + 1) = (t + a) + 1 by omega,
      pred_cycle_succ, ih]

lemma distance_cycle {n : ℕ} (i : Fin (n+2)) (u : ℕ) (hu : u < n+2) :
    ((BernardiMorales.standardCyclicOrder n).distance i (Pcycle i u)).val = u := by
  have h : (BernardiMorales.standardCyclicOrder n).distance i (Pcycle i u) =
      ⟨u, by simpa using hu⟩ := by
    unfold BernardiMorales.CyclicOrder.distance
    rw [Equiv.symm_apply_eq]
    change i = ((BernardiMorales.standardCyclicOrder n).pred ^ u) (Pcycle i u)
    have h0 := pred_pow_cycle i 0 u
    rw [Nat.zero_add, cycle_zero] at h0
    exact h0.symm
  rw [h]

lemma step_cycle {k : ℕ} (a : Fin k) (m : ℕ) (hm : m < k) :
    ((Pcycle a m).val + k - a.val) % k = m := by
  have ha := a.isLt
  show ((a.val + m) % k + k - a.val) % k = m
  rcases Nat.lt_or_ge (a.val + m) k with h | h
  · have e1 : (a.val + m) % k = a.val + m := Nat.mod_eq_of_lt h
    rw [e1, show a.val + m + k - a.val = m + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hm]
  · have e1 : (a.val + m) % k = a.val + m - k := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [e1, show a.val + m - k + k - a.val = m by omega, Nat.mod_eq_of_lt hm]

lemma cycle_step {k : ℕ} (a t : Fin k) : Pcycle a ((t.val + k - a.val) % k) = t := by
  apply Fin.ext
  have ha := a.isLt
  have ht := t.isLt
  show (a.val + (t.val + k - a.val) % k) % k = t.val
  rw [Nat.add_mod_mod, show a.val + (t.val + k - a.val) = t.val + k by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt ht]

lemma cycle_pred {n : ℕ} (i : Fin (n+2)) :
    Pcycle i (n+2-1) = (BernardiMorales.standardCyclicOrder n).pred i := by
  have h := pred_cycle_succ i (n+1)
  have hc : Pcycle i (n+1+1) = i := cycle_card i
  rw [hc] at h
  exact h.symm

lemma interval_iff {n : ℕ} (S : Finset (Fin (n+2))) (a b : Fin (n+2)) :
    (∀ t, Prove2MeCyclicEventDeterminant.CyclicInterval a b t → t ∈ S) ↔
      BernardiMorales.intervalEvent (BernardiMorales.standardCyclicOrder n)
        (fun v => decide (v ∈ S)) a b := by
  have hb : b = Pcycle a ((b.val + (n+2) - a.val) % (n+2)) := (cycle_step a b).symm
  generalize hu : (b.val + (n+2) - a.val) % (n+2) = u at hb
  have hu_lt : u < n+2 := by rw [← hu]; exact Nat.mod_lt _ (by omega)
  subst hb
  unfold BernardiMorales.intervalEvent
  simp only [Prove2MeCyclicEventDeterminant.CyclicInterval]
  rw [distance_cycle a u hu_lt, step_cycle a u hu_lt]
  constructor
  · intro h t ht
    have e : ((BernardiMorales.standardCyclicOrder n).pred ^ t) (Pcycle a u) = Pcycle a (u - t) := by
      have := pred_pow_cycle a (u - t) t
      rwa [show u - t + t = u by omega] at this
    rw [e]
    have h' := h (Pcycle a (u - t)) (by rw [step_cycle a _ (by omega)]; omega)
    simpa using h'
  · rintro h t' ⟨h1, h2⟩
    generalize hv : (t'.val + (n+2) - a.val) % (n+2) = v at h1 h2
    have hct : Pcycle a v = t' := by rw [← hv]; exact cycle_step a t'
    have h' := h (u - v) (by omega)
    have e : ((BernardiMorales.standardCyclicOrder n).pred ^ (u - v)) (Pcycle a u) = Pcycle a v := by
      have := pred_pow_cycle a v (u - v)
      rwa [show v + (u - v) = u by omega] at this
    rw [e, hct] at h'
    simpa using h'

lemma I_cast {n : ℕ} (S : Finset (Fin (n+2))) (a b : Fin (n+2)) :
    ((Prove2MeCyclicEventDeterminant.I S a b : ℤ) : ℚ) =
      BernardiMorales.indicatorI (BernardiMorales.standardCyclicOrder n)
        (fun v => decide (v ∈ S)) a b := by
  unfold Prove2MeCyclicEventDeterminant.I BernardiMorales.indicatorI
  by_cases h : ∀ t, Prove2MeCyclicEventDeterminant.CyclicInterval a b t → t ∈ S
  · rw [if_pos h, if_pos ((interval_iff S a b).mp h)]
    simp
  · rw [if_neg h, if_neg (fun h' => h ((interval_iff S a b).mpr h'))]
    simp

lemma J_cast {n : ℕ} (S : Finset (Fin (n+2))) (a b : Fin (n+2)) :
    ((Prove2MeCyclicEventDeterminant.J S a b : ℤ) : ℚ) =
      BernardiMorales.indicatorJ (BernardiMorales.standardCyclicOrder n)
        (fun v => decide (v ∈ S)) a b := by
  unfold Prove2MeCyclicEventDeterminant.J BernardiMorales.indicatorJ
  by_cases hab : a = b
  · rw [if_pos hab, if_pos hab]
    have hiff : S = Finset.univ ↔ ∀ v, decide (v ∈ S) = true := by
      rw [Finset.eq_univ_iff_forall]
      simp
    by_cases hS : S = Finset.univ
    · rw [if_pos hS, if_pos (hiff.mp hS)]
      simp
    · rw [if_neg hS, if_neg (fun h => hS (hiff.mpr h))]
      simp
  · rw [if_neg hab, if_neg hab]
    exact I_cast S a b

/-- The source's color map on non-root vertices. -/
def srcMap {n r : ℕ} (f : Fin (n+2-1) → Fin r) :
    {i : Fin (n+2) // i ≠ Fin.last (n+1)} → Fin r :=
  fun i => f ⟨i.1.val, by
    have h1 := i.1.isLt
    have h2 : i.1.val ≠ n+1 := fun h => i.2 (Fin.ext h)
    omega⟩

/-- Marked non-root vertices as vertices of `Fin (n+2)`. -/
def liftEmb (n : ℕ) : Fin (n+2-1) ↪ Fin (n+2) :=
  ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

lemma matrix_eq {n r : ℕ} (S : Fin r → Finset (Fin (n+2))) (f : Fin (n+2-1) → Fin r)
    (D : Finset (Fin (n+2-1))) :
    (Int.castRingHom ℚ).mapMatrix (Prove2MeCyclicEventDeterminant.eventMatrix S f D) =
      BernardiMorales.sourceEventMatrix (BernardiMorales.standardCyclicOrder n) (Fin.last (n+1))
        (srcMap f) (D.map (liftEmb n)) (fun c v => decide (v ∈ S c)) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  unfold Prove2MeCyclicEventDeterminant.eventMatrix BernardiMorales.sourceEventMatrix
  by_cases hi : i.val < n+2-1
  · have hne : i ≠ Fin.last (n+1) := by
      intro h
      rw [h, Fin.val_last] at hi
      omega
    rw [dif_pos hi, dif_neg hne]
    have hmem : i ∈ D.map (liftEmb n) ↔ (⟨i.val, hi⟩ : Fin (n+2-1)) ∈ D := by
      rw [Finset.mem_map]
      constructor
      · rintro ⟨t, ht, he⟩
        have : t = ⟨i.val, hi⟩ := Fin.ext (by
          have := congrArg Fin.val he
          simpa [liftEmb] using this)
        rw [← this]; exact ht
      · intro h
        exact ⟨_, h, Fin.ext rfl⟩
    have hsrc : srcMap f ⟨i, hne⟩ = f ⟨i.val, hi⟩ := rfl
    simp only []
    rw [hsrc]
    by_cases hD : (⟨i.val, hi⟩ : Fin (n+2-1)) ∈ D
    · rw [if_pos hD, if_pos (hmem.mpr hD), cycle_pred]
      exact J_cast _ _ _
    · rw [if_neg hD, if_neg (fun h => hD (hmem.mp h))]
      exact I_cast _ _ _
  · have he : i = Fin.last (n+1) := by
      apply Fin.ext
      rw [Fin.val_last]
      have := i.isLt
      omega
    rw [dif_neg hi, dif_pos he]
    simp

lemma weight_eq {k r : ℕ} (x : Fin k → ℚ) (S : Fin r → Finset (Fin k)) :
    (∏ l : Fin r, ∏ j ∈ S l, x j) =
      ∏ c, BernardiMorales.subsetWeight x (fun v => decide (v ∈ S c)) := by
  apply Finset.prod_congr rfl
  intro c _
  unfold BernardiMorales.subsetWeight
  rw [← Finset.prod_filter]
  congr 1
  ext v
  simp

lemma marked_eq {n : ℕ} (x : Fin (n+2) → ℚ) (D : Finset (Fin (n+2-1))) :
    BernardiMorales.markedSubsetWeight (Fin.last (n+1)) (D.map (liftEmb n)) x =
      (∏ i ∈ D, x (Prove2MeCyclicEventDeterminant.lift i)) *
        (∏ i ∈ Finset.univ.filter (fun i => i ∉ D), (1 + x (Prove2MeCyclicEventDeterminant.lift i))) := by
  unfold BernardiMorales.markedSubsetWeight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last, if_false, if_true, mul_one]
  have hmem : ∀ i : Fin (n+1), (Fin.castSucc i ∈ D.map (liftEmb n)) ↔ (i : Fin (n+2-1)) ∈ D := by
    intro i
    rw [Finset.mem_map]
    constructor
    · rintro ⟨t, ht, he⟩
      have : t = i := Fin.ext (by have := congrArg Fin.val he; simpa [liftEmb] using this)
      rw [← this]; exact ht
    · intro h
      exact ⟨i, h, Fin.ext rfl⟩
  have hl : ∀ i : Fin (n+1), Fin.castSucc i = Prove2MeCyclicEventDeterminant.lift (k := n+2) i :=
    fun i => Fin.ext rfl
  simp only [hmem]
  simp only [hl]
  rw [Finset.prod_ite]
  congr 1
  congr 1
  ext i
  simp

end EventBridge

open Prove2MeCyclicEventDeterminant

open scoped BigOperators

theorem solution (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) (hrk : r < k)
    (f : Fin (k-1) → Fin r) (hf : Function.Surjective f) (D : Finset (Fin (k-1)))
    (x : Fin k → ℤ) :
    totalWeight f D x =
      subsetFactor x^(r-1) * (∏ i ∈ D, x (lift i)) *
        (∏ i ∈ Finset.univ.filter (fun i => i ∉ D), (1+x (lift i))) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [show r' + 1 - 1 = r' by omega]
  have hf' : Function.Surjective (EventBridge.srcMap f) := by
    intro c
    obtain ⟨i, hi⟩ := hf c
    refine ⟨⟨⟨i.val, by have := i.isLt; omega⟩, fun h => ?_⟩, hi⟩
    have := congrArg Fin.val h
    simp at this
    have := i.isLt
    omega
  have hD : Fin.last (n+1) ∉ D.map (EventBridge.liftEmb n) := by
    rw [Finset.mem_map]
    rintro ⟨t, _, ht⟩
    have := congrArg Fin.val ht
    simp [EventBridge.liftEmb] at this
    have := t.isLt
    omega
  have hgen := BernardiMorales.event_generating_function (BernardiMorales.standardCyclicOrder n)
    (Fin.last (n+1)) (EventBridge.srcMap f) hf' (D.map (EventBridge.liftEmb n)) hD
  let xq : Fin (n+2) → ℚ := fun i => (x i : ℚ)
  have hev := congrArg (MvPolynomial.eval xq) hgen
  simp only [map_sum, map_mul, map_prod, map_pow, BernardiMorales.subsetWeight_map,
    BernardiMorales.properSubsetsWeight_map, BernardiMorales.markedSubsetWeight_map,
    RingHom.map_det, BernardiMorales.eventMatrix_map, MvPolynomial.eval_X] at hev
  apply Int.cast_injective (α := ℚ)
  have hL : ((totalWeight f D x : ℤ) : ℚ) =
      ∑ s : Fin (r'+1) → Fin (n+2) → Bool,
        (∏ c, BernardiMorales.subsetWeight xq (s c)) *
          (BernardiMorales.eventMatrix (BernardiMorales.standardCyclicOrder n) (Fin.last (n+1))
            (EventBridge.srcMap f) (D.map (EventBridge.liftEmb n)) s :
              Matrix (Fin (n+2)) (Fin (n+2)) ℚ).det := by
    unfold totalWeight
    rw [Int.cast_sum]
    let e : (Fin (r'+1) → Finset (Fin (n+2))) ≃ (Fin (r'+1) → Fin (n+2) → Bool) :=
      Equiv.piCongrRight fun _ =>
        { toFun := fun S v => decide (v ∈ S)
          invFun := fun s => Finset.univ.filter (fun v => s v = true)
          left_inv := fun S => by ext v; simp
          right_inv := fun s => by funext v; simp }
    refine Fintype.sum_equiv e _ _ (fun S => ?_)
    have hdet : ((eventMatrix S f D).det : ℚ) =
        (BernardiMorales.eventMatrix (BernardiMorales.standardCyclicOrder n) (Fin.last (n+1))
          (EventBridge.srcMap f) (D.map (EventBridge.liftEmb n)) (fun c v => decide (v ∈ S c)) :
            Matrix (Fin (n+2)) (Fin (n+2)) ℚ).det := by
      have h1 := RingHom.map_det (Int.castRingHom ℚ) (eventMatrix S f D)
      rw [EventBridge.matrix_eq, BernardiMorales.sourceEventMatrix_eq_eventMatrix] at h1
      exact h1
    beta_reduce
    rw [Int.cast_mul, hdet]
    congr 1
    simp only [Int.cast_prod]
    exact EventBridge.weight_eq _ S
  rw [hL, hev]
  have hP : BernardiMorales.properSubsetsWeight xq = ((subsetFactor x : ℤ) : ℚ) := by
    unfold BernardiMorales.properSubsetsWeight BernardiMorales.allSubsetsWeight subsetFactor
    push_cast
    rfl
  rw [hP, EventBridge.marked_eq, ← mul_assoc]
  push_cast
  rfl
