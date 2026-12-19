module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Word.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsPeriodic

/-! Labelled words are concatenated from the low end. The radix is
stored with the word, so cuts need no choices of temporary label types. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos66
open Digit

structure Word where
  q : ℕ
  tile : Tile q
  periodic : tile.Periodic

namespace Word
variable (A B C : Word)

def D := A.tile.D
def code (x : ℕ) := (A.tile.τ x).val

theorem pos : 0 < A.q := A.tile.pos
theorem lt (x : ℕ) (hx : x ∈ A.D) : x < A.q := A.tile.lt x hx
theorem code_lt (x : ℕ) : A.code x < A.q := (A.tile.τ x).isLt
theorem code_mod (x : ℕ) : A.code (x%A.q) = A.code x := congrArg Fin.val (A.periodic x)

@[ext] theorem ext {A B : Word} (hq : A.q = B.q) (hd : ∀ x, x ∈ A.D ↔ x ∈ B.D)
    (hc : ∀ x, A.code x = B.code x) : A = B := by
  cases A with | mk q F hp =>
    cases B with | mk r G hp' =>
      dsimp only at hq
      subst r
      cases F with | mk p D d τ =>
        cases G with | mk p' D' d' τ' =>
          have hD : D = D' := Finset.ext hd
          have hτ : τ = τ' := funext fun x ↦ Fin.ext (hc x)
          subst D'
          subst τ'
          rfl

def join : Word := ⟨A.q * B.q,A.tile.join B.tile,A.periodic.join B.periodic⟩

@[simp] theorem join_q : (A.join B).q = A.q*B.q := rfl

theorem join_D : (A.join B).D = packSet A.q A.D B.D := rfl

theorem join_card : #(A.join B).D = #A.D * #B.D := Tile.join_card A.tile B.tile

theorem join_mem (x : ℕ) : x ∈ (A.join B).D ↔ x%A.q ∈ A.D ∧ x/A.q ∈ B.D := Tile.mem_join _ _

theorem join_code (x : ℕ) : (A.join B).code x = A.code x + A.q*B.code (x/A.q) := by
  change ((A.tile.join B.tile).τ x).val = _
  rw [Tile.join_val, A.periodic]
  rfl

theorem join_assoc : (A.join B).join C = A.join (B.join C) := by
  refine ext (mul_assoc _ _ _) ?_ ?_
  · intro x
    rw [join_mem, join_mem, join_mem, join_mem, join_q, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, and_assoc]
  intro x
  simp only [join_code, join_q, Nat.div_div_eq_div_mul]
  ring

def free (w : ℕ) : Word :=
  ⟨2^w,Tile.free _ (by positivity),Tile.periodic_free _⟩

@[simp] theorem free_q (w : ℕ) : (free w).q = 2^w := rfl
theorem free_D (w : ℕ) : (free w).D = range (2^w) := rfl
theorem free_code (w x : ℕ) : (free w).code x = x%(2^w) := rfl

theorem free_join (w r : ℕ) : (free w).join (free r) = free (w+r) := by
  refine ext (pow_add _ _ _).symm ?_ ?_
  · intro x
    rw [join_mem, free_D, free_D, free_D, free_q, mem_range, mem_range, mem_range,
      and_iff_right (Nat.mod_lt _ (by positivity : 0 < (2:ℕ)^w)), pow_add,
      Nat.div_lt_iff_lt_mul (by positivity), mul_comm ((2:ℕ)^r)]
  intro x
  rw [join_code, free_code, free_code, free_code, free_q, pow_add]
  simpa only [Nat.mod_mod_of_dvd x (dvd_mul_right ((2:ℕ)^w) ((2:ℕ)^r)),
    Nat.mod_mul_right_div_self] using Nat.mod_add_div (x%(2^w * 2^r)) (2^w)

theorem empty_join : (free 0).join A = A := by
  refine ext (by simp) ?_ ?_
  · intro x
    simp [join_mem, free_D, Nat.mod_one]
  intro x
  simp [join_code, free_code, Nat.mod_one]

theorem join_empty : A.join (free 0) = A := by
  refine ext (by simp) ?_ ?_
  · intro x
    rw [join_mem, free_D, pow_zero, mem_range, Nat.div_lt_iff_lt_mul A.pos, one_mul]
    exact ⟨fun ⟨h,hx⟩ ↦ (Nat.mod_eq_of_lt hx) ▸ h, fun h ↦
      ⟨by rw [Nat.mod_eq_of_lt (A.lt _ h)]; exact h,A.lt _ h⟩⟩
  intro x
  simp [join_code, free_code, Nat.mod_one]

/-- Product of the factors indexed by [x,x+w). -/
def gather (f : ℕ → Word) (x : ℕ) : ℕ → Word
  | 0 => free 0
  | w+1 => (gather f x w).join (f (x+w))

theorem gather_add (f : ℕ → Word) (x w r : ℕ) :
    gather f x (w+r) = (gather f x w).join (gather f (x+w) r) := by
  induction r with
  | zero => rw [gather, join_empty, add_zero]
  | succ r ih =>
    rw [← Nat.add_assoc, gather, gather, ih, join_assoc, Nat.add_assoc x w]

theorem gather_one (f : ℕ → Word) (x : ℕ) : gather f x 1 = f x := by
  rw [gather, gather, empty_join, add_zero]

theorem gather_eq {f g : ℕ → Word} {x w : ℕ} (h : ∀ i, x ≤ i → i < x+w → f i = g i) :
    gather f x w = gather g x w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [gather, gather, ih (fun i hi hi' ↦ h i hi (by omega)), h _ (by omega) (by omega)]

theorem gather_const {f : ℕ → Word} {x w n : ℕ}
    (h : ∀ i, x ≤ i → i < x+w → f i = free n) :
    gather f x w = free (w*n) := by
  induction w with
  | zero => rw [gather,zero_mul]
  | succ w ih =>
    rw [gather, ih (fun i hi hi' ↦ h i hi (by omega)), h _ (by omega) (by omega),
      free_join, Nat.succ_mul]

end Word
end Erdos66
