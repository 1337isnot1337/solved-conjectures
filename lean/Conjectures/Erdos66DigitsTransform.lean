module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsTransform.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsPath
public import Conjectures.Erdos66AlgebraOuter

/-! Fixing a carry path turns all low-part equations into a single
vector sum plus an index congruence. No independence among translated
planes is assumed. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Remote Plane

namespace Raw

def even (i : Fin 16) : Fin 32 := ⟨2*i.val, by omega⟩
def odd (i : Fin 16) : Fin 32 := ⟨2*i.val+1, by omega⟩
def half (j : Fin 32) : Fin 16 := ⟨j.val/2, by omega⟩

def pick {F : Type*} (x : Planes F) (i : Fin 32) :=
  if i.val%2 = 0 then (x (half i)).1 else (x (half i)).2

def group {F : Type*} (x : Fin 32 → F) : Planes F :=
  fun i ↦ (x (even i),x (odd i))

theorem even_or_odd (j : Fin 32) : ∃ i, j = even i ∨ j = odd i := by
  refine ⟨half j,?_⟩
  simp only [Fin.ext_iff, half, even, odd]
  omega

theorem pick_even {F : Type*} (x : Planes F) (i : Fin 16) : pick x (even i) = (x i).1 := by
  have h : half (even i) = i := Fin.ext (by simp [half, even])
  rw [pick, h, ite_eq_left (by simp [even])]

theorem pick_odd {F : Type*} (x : Planes F) (i : Fin 16) : pick x (odd i) = (x i).2 := by
  have h : half (odd i) = i := Fin.ext (by unfold half odd; simp; omega)
  rw [pick, h, ite_eq_right (by unfold odd; simp)]

theorem pick_group {F : Type*} (x : Fin 32 → F) (j : Fin 32) : pick (group x) j = x j := by
  obtain ⟨i,rfl | rfl⟩ := even_or_odd j
  · rw [pick_even]; rfl
  · rw [pick_odd]; rfl

theorem planes_ext {F : Type*} {x y : Planes F} (h : ∀ i, pick x i = pick y i) : x = y := by
  funext i
  exact Prod.ext (by simpa only [pick_even] using h (even i))
    (by simpa only [pick_odd] using h (odd i))

theorem pick_add {F : Type*} [Add F] (x y : Planes F) (i : Fin 32) :
    pick (x+y) i = pick x i + pick y i := by
  unfold pick
  split <;> rfl

theorem pick_proj (p M f x : ℕ) (j : Fin 32) :
    pick (proj p M f x) j = value p M f x j.val := by
  obtain ⟨i,rfl | rfl⟩ := even_or_odd j
  · rw [pick_even]; rfl
  · rw [pick_odd]; rfl

end Raw

namespace Encoding
variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime]
variable (E : Encoding m p)

def lowWord (w : ChartWord m (ZMod p)) : Fin 33 → ℕ :=
  Fin.cases (idxCode m w.1).val (fun j ↦ (Raw.pick (E.U.symm w.2) j).val)

theorem lowWord_read (x : ℕ) (i : Fin 33) : E.lowWord (E.read x) i = E.low x i := by
  cases i using Fin.cases with
  | zero =>
    rw [low_zero]
    exact E.idx_val x
  | succ i =>
    change (Raw.pick (E.U.symm (E.U (Raw.proj p E.M E.f x))) i).val = _
    rw [LinearEquiv.symm_apply_apply, Raw.pick_proj, Raw.value, ZMod.val_natCast]
    rfl

theorem pick_read (x : ℕ) (j : Fin 32) :
    Raw.pick (Raw.proj p E.M E.f x) j = (E.low x j.succ : ZMod p) := by
  rw [Raw.pick_proj]
  exact (ZMod.natCast_mod _ _).symm

def rawTarget (t : ℕ) (b : Bits) : Planes (ZMod p) :=
  Raw.group (fun j ↦ Raw.pick (Raw.proj p E.M E.f t) j - (b j.castSucc).toNat)

def target (t : ℕ) (b : Bits) := E.U (E.rawTarget t b)

theorem low_coord (x y t : ℕ) (b : Bits) (j : Fin 32) :
    Raw.pick (Raw.proj p E.M E.f x + Raw.proj p E.M E.f y) j =
      Raw.pick (E.rawTarget t b) j ↔
    (E.low x j.succ + E.low y j.succ + (incoming b j.succ).toNat) %
      radix m p j.succ = E.low t j.succ := by
  rw [Raw.pick_add, rawTarget, Raw.pick_group, pick_read, pick_read, pick_read,
    eq_sub_iff_add_eq, ← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  have hlo : E.low t j.succ < p := E.low_lt t j.succ
  rw [Nat.mod_eq_of_lt hlo]
  rfl

theorem low_iff (t x y : ℕ) (b : Bits) :
    E.LowSum t x y b ↔
    (E.read x).2 + (E.read y).2 = E.target t b ∧
      ((idxCode m (E.read x).1).val + (idxCode m (E.read y).1).val) % I m = t % I m := by
  change _ ↔ E.U (Raw.proj p E.M E.f x) + E.U (Raw.proj p E.M E.f y) = E.U (E.rawTarget t b) ∧
    ((idxCode m (E.idx x)).val + (idxCode m (E.idx y)).val) % I m = t % I m
  rw [← map_add, E.U.injective.eq_iff, E.idx_val, E.idx_val]
  have hzero :
      (E.low x 0 + E.low y 0 + (incoming b 0).toNat) % radix m p 0 = E.low t 0 ↔
        (x%I m + y%I m) % I m = t % I m := by
    rw [low_zero, low_zero, low_zero]
    simp [incoming, radix]
  constructor
  · intro h
    exact ⟨Raw.planes_ext fun j ↦ (E.low_coord x y t b j).mpr (h j.succ), hzero.mp (h 0)⟩
  · rintro ⟨hc,hz⟩ i
    cases i using Fin.cases with
    | zero => exact hzero.mpr hz
    | succ j => exact (E.low_coord x y t b j).mp (congrArg (fun x ↦ Raw.pick x j) hc)

def branches (t : ℕ) (b : Bits) := wordPairs E.A E.shifts (t % I m) (E.target t b)

def reads (x : ℕ × ℕ) : WordPair m (ZMod p) := (E.read x.1,E.read x.2)

theorem mem_branches (t x y : ℕ) (b : Bits) :
    E.reads (x,y) ∈ E.branches t b ↔
      word E.A E.shifts (E.read x) ∧ word E.A E.shifts (E.read y) ∧ E.LowSum t x y b := by
  rw [branches, mem_wordPairs, low_iff]
  rfl

theorem reads_mem {t : ℕ} {x : ℕ × ℕ} (hx : x ∈ E.outer_pairs E.q t) :
    E.reads x ∈ E.branches t (E.bits x.1 x.2) := by
  obtain ⟨⟨hx,hy⟩,he⟩ := mem_outer_pairs.mp hx
  exact (E.mem_branches _ _ _ _).mpr
    ⟨(E.mem_D.mp hx).2, (E.mem_D.mp hy).2, E.lowSum_bits he⟩

end Encoding
end Erdos66.Digit
