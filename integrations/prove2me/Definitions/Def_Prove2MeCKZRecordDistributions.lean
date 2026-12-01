import Mathlib

namespace Prove2MeCKZRecordDistributions

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Contains {m n : ℕ} (pattern : Fin m → ℕ) (p : Perm n) : Prop :=
  ∃ σ : Fin m → Fin n, StrictMono σ ∧
    ∀ i j, (p (σ i)).val < (p (σ j)).val ↔ pattern i < pattern j

inductive Record where
  | leftMax | leftMin | rightMax | rightMin

inductive Class where
  | all | reducible | irreducible

def Separable {n : ℕ} (p : Perm n) : Prop :=
  ¬ Contains ![2,4,1,3] p ∧ ¬ Contains ![3,1,4,2] p

def Reducible {n : ℕ} (p : Perm n) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < n ∧ ∀ i : Fin n, i.val<k → (p i).val<k

def InClass {n : ℕ} (p : Perm n) : Class → Prop
  | .all => True
  | .reducible => Reducible p
  | .irreducible => 0 < n ∧ ¬ Reducible p

def IsRecord {n : ℕ} (p : Perm n) (i : Fin n) : Record → Prop
  | .leftMax => ∀ j < i, p j < p i
  | .leftMin => ∀ j < i, p i < p j
  | .rightMax => ∀ j > i, p j < p i
  | .rightMin => ∀ j > i, p i < p j

noncomputable def records {n : ℕ} (p : Perm n) (stat : Record) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => IsRecord p i stat)).card

noncomputable def count (n : ℕ) (stat : Record) (kind : Class) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm n => Separable p ∧ InClass p kind ∧ records p stat=k)).card

end Prove2MeCKZRecordDistributions
