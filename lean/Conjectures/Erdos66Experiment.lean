module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Experiment.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GridProjection
public import Conjectures.Erdos66DigitsMean

/-! A single finite Bernoulli space for both adjacent and distant stages.
A vertex carries its stage and the integer obtained by recoding the low
digits. We include unused labels in the domain, so every full column has
the same index type. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66
open Digit Grid

namespace Word
variable (W : Word)

def encode (n : ℕ) := W.code n + W.q*(n/W.q)

theorem encode_div (n : ℕ) : W.encode n / W.q = n / W.q := by
  rw [encode, Nat.add_mul_div_left _ _ W.pos, Nat.div_eq_of_lt (W.code_lt _), Nat.zero_add]

theorem encode_mod (n : ℕ) : W.encode n % W.q = W.code n := by
  rw [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (W.code_lt _)]

theorem encode_eq (x y : ℕ) : W.encode x = W.encode y ↔
    W.code x = W.code y ∧ x/W.q = y/W.q :=
  ⟨pack_inj (W.code_lt _) (W.code_lt _), fun ⟨hx,hy⟩ ↦ by rw [encode, encode, hx,hy]⟩

end Word

namespace Experiment

abbrev V := ℕ × ℕ

variable (B : ℕ → ℕ) (A : Library)

def word (j : ℕ) := (schedule B j).lower A

def S (N : ℕ) : Finset V :=
  (range (N+2)).biUnion fun j ↦ (Ico (X B j) (X B (j+1))).image fun n ↦ (j,n)

def p (c : ℝ) (B : ℕ → ℕ) (A : Library) (v : V) : ℝ :=
  sample c (word B A v.1).q (word B A v.1).tile.density v.2

def selected (C : Finset V) : Set ℕ :=
  {n | ∃ j : ℕ, X B j ≤ n ∧ n < X B (j+1) ∧ n % (word B A j).q ∈ (word B A j).D ∧
        (j,(word B A j).encode n) ∈ C}

theorem mem_S {N j n : ℕ} :
    (j,n) ∈ S B N ↔ j < N+2 ∧ X B j ≤ n ∧ n < X B (j+1) := by
  simp [S, mem_biUnion, mem_Ico]

theorem selected_iff {j n : ℕ} {C : Finset V}
    (hl : X B j ≤ n) (hr : n < X B (j+1)) :
    n ∈ selected B A C ↔ n % (word B A j).q ∈ (word B A j).D ∧ (j,(word B A j).encode n) ∈ C := by
  refine ⟨fun ⟨k,hk,hk',h⟩ ↦ ?_, fun h ↦ ⟨j,hl,hr,h⟩⟩
  have h₁ := (strict_X B).lt_iff_lt.mp (hk.trans_lt hr)
  have h₂ := (strict_X B).lt_iff_lt.mp (hl.trans_lt hk')
  have : k = j := by omega
  subst k
  exact h

theorem zero_notMem (C : Finset V) : 0 ∉ selected B A C := by
  rintro ⟨j,hj,_⟩
  exact (X_pos B j).not_ge hj

end Experiment
end Erdos66
