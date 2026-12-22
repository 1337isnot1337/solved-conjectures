module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/ExperimentWord.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66ExperimentProb

/-! Moving a column cut upwards leaves each key and every probability
unchanged. In particular a carry inside this additional free digit
does not replace any original label. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Word
open Digit

variable (U : Word)

theorem encode_extend (w n : ℕ) : (U.join (free w)).encode n = U.encode n := by
  rw [encode,join_code,free_code,join_q,free_q,← Nat.div_div_eq_div_mul,
    add_assoc, mul_assoc,← mul_add, Nat.mod_add_div]
  rfl

theorem mem_extend (w n : ℕ) :
    n%(U.join (free w)).q ∈ (U.join (free w)).D ↔ n%U.q ∈ U.D := by
  rw [join_mem,join_q,free_q,free_D,mem_range,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
    Nat.mod_mul_right_div_self,and_iff_left (Nat.mod_lt _ (by positivity : 0 < 2^w))]

theorem density_extend (w : ℕ) : (U.join (free w)).tile.density = U.tile.density := by
  change (U.tile.join (free w).tile).density = _
  rw [Tile.density_join]
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (free w).pos
  rw [free_q] at hp
  change U.tile.density * ((#(free w).D:ℝ)/(free w).q) = _
  rw [free_D,card_range,free_q,div_self hp.ne',mul_one]

structure Represents (U V : Word) : Prop where
  dvd : U.q ∣ V.q
  density : V.tile.density = U.tile.density
  support : ∀ n, n%V.q ∈ V.D ↔ n%U.q ∈ U.D
  label : ∀ n, V.encode n = U.encode n

theorem represents (w : ℕ) : U.Represents (U.join (free w)) :=
  ⟨dvd_mul_right _ _,U.density_extend w,U.mem_extend w,U.encode_extend w⟩

namespace Represents
variable {U V : Word} (h : U.Represents V)
include h

theorem sampling (c : ℝ) (a x : ℕ) (hx : x < V.q) :
    sample c U.q U.tile.density (V.code x + V.q*a) =
      sample c U.q V.tile.density (x+V.q*a) := by
  have hkey : V.code x + V.q*a = V.encode (x+V.q*a) := by
    have h₁ := V.code_mod (x+V.q*a)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx] at h₁
    rw [encode,h₁,Nat.add_mul_div_left _ _ V.pos,Nat.div_eq_of_lt hx,Nat.zero_add]
  rw [hkey,h.label,h.density,sample,sample,rate,rate,rounded,rounded,encode_div]

end Represents

end Erdos66.Word

namespace Erdos66.Experiment
open Grid

theorem represents {B : ℕ → ℕ} (A : Library) {i j : ℕ} (hij : i ≤ j) :
    (word B A i).Represents ((schedule B i).full A 0 (schedule B j).m) := by
  obtain ⟨w,h⟩ := Nat.exists_eq_add_of_le ((strict_m B).monotone hij)
  rw [h, lower_extend _ A (valid B i)]
  exact Word.represents _ w

end Erdos66.Experiment
