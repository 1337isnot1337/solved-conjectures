module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsWord.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsProjection
public import Conjectures.Erdos66AlgebraWords

/-! The exact integer support of §4.2. The upper cutoff Q can end in the
middle of a copy of the inner radix. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

structure Encoding (m : Fin 16 → ℕ) (p : ℕ) [Fact p.Prime] where
  pos : ∀ i, 0 < m i
  f : ℕ
  two : 2 ≤ f
  A : Atlas m (ZMod p)
  U : Planes (ZMod p) ≃ₗ[ZMod p] Planes (ZMod p)
  shifts : Shifts (ZMod p)

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [hp : Fact p.Prime]

abbrev I (m : Fin 16 → ℕ) := ∏ i, m i

variable (E : Encoding m p)

include E in
theorem I_pos : 0 < I m := Finset.prod_pos fun i _ ↦ E.pos i

theorem f_pos : 0 < E.f := lt_of_lt_of_le (by decide) E.two

def M := I m * E.f

theorem M_pos : 0 < E.M := Nat.mul_pos E.I_pos E.f_pos

def q := Raw.pos p E.M E.f 32

theorem q_pos : 0 < E.q := Raw.pos_pos hp.out.pos E.M_pos E.f_pos _

def idx (x : ℕ) : Idx m := (idxCode m).symm ⟨x % I m, Nat.mod_lt x E.I_pos⟩

@[simp] theorem idx_val (x : ℕ) : (idxCode m (E.idx x)).val = x % I m := by
  rw [idx, Equiv.apply_symm_apply]

def read (x : ℕ) : ChartWord m (ZMod p) := (E.idx x, E.U (Raw.proj p E.M E.f x))

def D (Q : ℕ) := (range Q).filter (fun x ↦ word E.A E.shifts (E.read x))

theorem mem_D {Q x : ℕ} :
    x ∈ E.D Q ↔ x < Q ∧ word E.A E.shifts (E.read x) := by simp [D]

theorem accepts {Q : ℕ} (x : ℕ) (hx : x ∈ E.D Q) :
    Remote.accepts (fun i ↦ (E.A i).domain) E.shifts (E.U (Raw.proj p E.M E.f x)) :=
  fun i ↦ Chart.mem_domain ((E.mem_D.mp hx).2 i)

def buffer (x : ℕ) : Fin E.f := ⟨x / I m % E.f, Nat.mod_lt _ E.f_pos⟩

def coins (x : ℕ) : Fin 33 → Fin E.f :=
  Fin.cases (E.buffer x) (Raw.fillers p E.M E.f E.f_pos x)

@[simp] theorem coins_zero (x : ℕ) : E.coins x 0 = E.buffer x := rfl

@[simp] theorem coins_succ (x : ℕ) (i : Fin 32) :
    E.coins x i.succ = Raw.fillers p E.M E.f E.f_pos x i := rfl

theorem read_injective {x y : ℕ} (ht : x/E.q = y/E.q) (hr : E.read x = E.read y)
    (hc : E.coins x = E.coins y) : x = y := by
  have hi : E.idx x = E.idx y := congrArg Prod.fst hr
  have hidx : x%I m = y%I m := by rw [← E.idx_val x, ← E.idx_val y, hi]
  have hv : Raw.proj p E.M E.f x = Raw.proj p E.M E.f y :=
    E.U.injective (congrArg Prod.snd hr)
  have hf : Raw.fillers p E.M E.f E.f_pos x = Raw.fillers p E.M E.f E.f_pos y :=
    funext fun i ↦ congrFun hc i.succ
  have hb : x/I m % E.f = y/I m % E.f := congrArg Fin.val (congrFun hc 0)
  have he := Raw.tail_eq E.f_pos hv hf ht 0 (Nat.zero_le _)
  simp only [Raw.tail, Raw.pos, pow_zero, Nat.mul_one, M, ← Nat.div_div_eq_div_mul] at he
  exact Raw.eq_of_mod_div hidx (Raw.eq_of_mod_div hb he)

end Encoding
end Erdos66.Digit
