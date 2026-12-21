module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraChart.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraLabels
public import Conjectures.Erdos66AlgebraLines

/-!
Sections 3–4.1. The finite plane data used by projection and mixed-radix
counting. Label values may be natural numbers. Only labels used by a point
in its own class count toward the cardinality.
-/

@[expose] public section

namespace Erdos66.Plane

open Finset

structure Chart (m : ℕ) (F : Type*) [Field F] [DecidableEq F] [Fintype F] where
  E : Fin m → Finset (F × F)
  label : Fin m → (F × F) → ℕ

namespace Chart

variable {m : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]

def rows (A : Chart m F) (h : ℕ) (n : F × F) : Finset (Row m F) :=
  reps (residues m h) A.E A.E n

def code (A : Chart m F) (n : F × F) (w : Row m F) : ℕ × ℕ :=
  (A.label w.1.1 w.2, A.label w.1.2 (n - w.2))

def repeated (A : Chart m F) (h : ℕ) (n : F × F) : Finset (Row m F) :=
  (A.rows h n).filter fun w ↦ ∃ v ∈ A.rows h n, v ≠ w ∧ A.code n v = A.code n w

def labels (A : Chart m F) : Finset ℕ :=
  univ.biUnion fun i ↦ (A.E i).image (A.label i)

def domain (A : Chart m F) : Finset (F × F) := univ.biUnion A.E

structure Good (A : Chart m F) (ε : ℝ) : Prop where
  pos : 0 < m
  card : ∀ i, (A.E i).card = Fintype.card F + m - 2
  flat : ∀ h : ℕ, h < m → ∀ n : F × F,
    |((A.rows h n).card : ℝ) - m| ≤ ε * m
  weight : ∀ h : ℕ, h < m → ∀ (n : F × F) (b : ℕ × ℕ),
    ((A.rows h n).filter fun w ↦ A.code n w = b).card ≤ 2
  mass : ∀ h : ℕ, h < m → ∀ n : F × F, ((A.repeated h n).card : ℝ) ≤ ε * m
  total : A.domain.card ≤ m * (m + 1) * Fintype.card F
  line : ∀ a b : F × F, b ≠ 0 →
    (univ.filter fun t : F ↦ a + t • b ∈ A.domain).card ≤ m * (m + 1)

variable {A : Chart m F} {h : ℕ} {n : F × F} {w : Row m F} {i : Fin m} {x : F × F}

theorem mem_rows :
    w ∈ A.rows h n ↔ w.1 ∈ residues m h ∧ w.2 ∈ A.E w.1.1 ∧ n - w.2 ∈ A.E w.1.2 :=
  mem_reps

theorem mem_repeated :
    w ∈ A.repeated h n ↔ w ∈ A.rows h n ∧
      ∃ v ∈ A.rows h n, v ≠ w ∧ A.code n v = A.code n w := mem_filter

theorem mem_labels (hx : x ∈ A.E i) : A.label i x ∈ A.labels :=
  mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hx⟩

theorem mem_domain (hx : x ∈ A.E i) : x ∈ A.domain :=
  mem_biUnion.mpr ⟨i, mem_univ _, hx⟩

theorem code_mem (hw : w ∈ A.rows h n) : A.code n w ∈ A.labels ×ˢ A.labels :=
  mem_product.mpr ⟨mem_labels (mem_rows.mp hw).2.1, mem_labels (mem_rows.mp hw).2.2⟩

end Chart

end Erdos66.Plane
