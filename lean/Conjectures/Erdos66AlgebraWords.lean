module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraWords.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraChart
public import Conjectures.Erdos66RemotePlanes
public import Mathlib.Algebra.BigOperators.Fin

/-!
Section 4.2. The first sixteen digits are the slope indices, in increasing
order of significance. The plane coordinates have already been transformed.
-/

@[expose] public section

namespace Erdos66.Plane

open Remote Finset
open scoped Classical

noncomputable section

abbrev Idx (m : Fin 16 → ℕ) := ∀ i, Fin (m i)

def idxCode (m : Fin 16 → ℕ) : Idx m ≃ Fin (∏ i, m i) := finPiFinEquiv

abbrev ChartWord (m : Fin 16 → ℕ) (F : Type*) := Idx m × Planes F

abbrev WordPair (m : Fin 16 → ℕ) (F : Type*) := ChartWord m F × ChartWord m F

abbrev Letters := (Fin 16 → ℕ) × (Fin 16 → ℕ)

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]

abbrev Atlas (m : Fin 16 → ℕ) (F : Type*) [Field F] [DecidableEq F] [Fintype F] :=
  ∀ i, Chart (m i) F

variable (A : Atlas m F) (f : Shifts F)

def word (x : ChartWord m F) : Prop :=
  ∀ i, x.2 i - f i x.2 ∈ (A i).E (x.1 i)

def words : Finset (ChartWord m F) := univ.filter (word A f)

def wordCode (x : ChartWord m F) (i : Fin 16) : ℕ :=
  (A i).label (x.1 i) (x.2 i - f i x.2)

def wordPairs (t : ℕ) (N : Planes F) : Finset (WordPair m F) :=
  (words A f ×ˢ words A f).filter fun w ↦
    w.1.2 + w.2.2 = N ∧ ((idxCode m w.1.1).val + (idxCode m w.2.1).val) % (∏ i, m i) = t

def codes (w : WordPair m F) : Letters := (wordCode A f w.1, wordCode A f w.2)

def pairLetters (w : WordPair m F) (i : Fin 16) : ℕ × ℕ :=
  ((codes A f w).1 i, (codes A f w).2 i)

def repeatedPairs (t : ℕ) (N : Planes F) : Finset (WordPair m F) :=
  (wordPairs A f t N).filter fun w ↦
    ∃ v ∈ wordPairs A f t N, v ≠ w ∧ codes A f v = codes A f w

variable {A f} {t : ℕ} {N : Planes F} {x : ChartWord m F} {w : WordPair m F}

@[simp] theorem mem_words : x ∈ words A f ↔ word A f x := by
  simp only [words, mem_filter, mem_univ, true_and]

theorem mem_wordPairs : w ∈ wordPairs A f t N ↔
    word A f w.1 ∧ word A f w.2 ∧ w.1.2 + w.2.2 = N ∧
      ((idxCode m w.1.1).val + (idxCode m w.2.1).val) % (∏ i, m i) = t := by
  simp only [wordPairs, mem_filter, mem_product, mem_words, and_assoc]

theorem mem_repeatedPairs : w ∈ repeatedPairs A f t N ↔
    w ∈ wordPairs A f t N ∧
      ∃ v ∈ wordPairs A f t N, v ≠ w ∧ codes A f v = codes A f w := mem_filter

theorem wordCode_mem (hx : word A f x) (i : Fin 16) : wordCode A f x i ∈ (A i).labels :=
  Chart.mem_labels (hx i)

theorem pairLetters_mem (hw : w ∈ wordPairs A f t N) (i : Fin 16) :
    pairLetters A f w i ∈ (A i).labels ×ˢ (A i).labels :=
  mem_product.mpr ⟨wordCode_mem (mem_wordPairs.mp hw).1 i, wordCode_mem (mem_wordPairs.mp hw).2.1 i⟩

end

end Erdos66.Plane
