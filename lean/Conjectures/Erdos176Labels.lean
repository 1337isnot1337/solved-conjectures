import Conjectures.Erdos176Patterns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
The labels for Erdős 176 use fractional parts of projections and
fractional parts of scaled sums of squares. Here the progression has
constant integral step (the fixed-length version).
-/
namespace E176
noncomputable section
open Finset

def Rel (x y : ℝ) : Prop := ∃ z : ℤ, x = y + z

variable {x y u v : ℝ}

theorem Rel.refl (x : ℝ) : Rel x x := ⟨0, by simp⟩

theorem Rel.symm (h : Rel x y) : Rel y x := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨-z, by push_cast; ring⟩

theorem Rel.trans (h : Rel x y) (k : Rel y u) : Rel x u := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨w, rfl⟩ := k
  exact ⟨w+z, by push_cast; ring⟩

theorem Rel.add (h : Rel x y) (k : Rel u v) : Rel (x+u) (y+v) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨w, rfl⟩ := k
  exact ⟨z+w, by push_cast; ring⟩

theorem Rel.sub (h : Rel x y) (k : Rel u v) : Rel (x-u) (y-v) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨w, rfl⟩ := k
  exact ⟨z-w, by push_cast; ring⟩

theorem Rel.mul (h : Rel x y) (k : ℤ) : Rel (k*x) (k*y) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨k*z, by push_cast; ring⟩

theorem Rel.nmul (h : Rel x y) (k : ℕ) : Rel (k*x) (k*y) := by
  simpa using h.mul (k:ℤ)

theorem Rel.sum {α : Type} (s : Finset α) {f g : α → ℝ} (h : ∀ a, Rel (f a) (g a)) :
    Rel (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  choose z hz using h
  refine ⟨∑ a ∈ s, z a, ?_⟩
  simp only [hz, sum_add_distrib, Int.cast_sum]

theorem relFrac (x : ℝ) : Rel (Int.fract x) x :=
  ⟨-⌊x⌋, by simp [Int.fract, sub_eq_add_neg]⟩

theorem Rel.frac (h : Rel x y) : Int.fract x = Int.fract y := by
  obtain ⟨z, rfl⟩ := h
  exact Int.fract_add_intCast ..

theorem Rel.eq (h : Rel x y) (hs : |x-y| < 1) : x = y := by
  obtain ⟨z, rfl⟩ := h
  rw [add_sub_cancel_left] at hs
  have hh : |z| < 1 := by exact_mod_cast hs
  have hz : z = 0 := by have := abs_lt.mp hh; omega
  simp [hz]

theorem cell {A : ℝ} (ha : 0 < A) (h : ⌊A*x⌋ = ⌊A*y⌋) : A*|x-y| < 1 := by
  rw [← abs_of_pos ha, ← abs_mul, mul_sub, abs_lt]
  have h1 := Int.floor_le (A*x)
  have h2 := Int.lt_floor_add_one (A*x)
  rw [h] at h1 h2
  constructor <;> linarith [Int.floor_le (A*y), Int.lt_floor_add_one (A*y)]

abbrev Scale (D : ℕ) := Fin D ⊕ Fin D

def level {D : ℕ} : Scale D → ℕ
  | .inl e => e.val
  | .inr e => (e.val + 1) * D

theorem pair {D s : ℕ} (hd : 0 < D) (hs : s ≤ D^2) :
    ∃ j : Fin D, ∃ e : Scale D, j.val ≤ level e ∧ level e + j.val = s := by
  by_cases h : s < D
  · exact ⟨⟨0, hd⟩, .inl ⟨s,h⟩, Nat.zero_le _, rfl⟩
  have ht : 1 ≤ s / D := (Nat.le_div_iff_mul_le hd).mpr (by simpa using not_lt.mp h)
  have hu : s / D ≤ D := Nat.div_le_of_le_mul (by rw [mul_comm, ← sq]; exact hs)
  let j : Fin D := ⟨s%D, Nat.mod_lt _ hd⟩
  let e : Fin D := ⟨s/D-1, by omega⟩
  have hh : level (.inr e) = s/D*D := by
    change (e.val+1)*D = _
    rw [show e.val + 1 = s/D from Nat.sub_add_cancel ht]
  refine ⟨j, .inr e, ?_, ?_⟩
  · rw [hh]
    exact j.isLt.le.trans (by simpa using Nat.mul_le_mul_right D ht)
  rw [hh, add_comm, mul_comm]
  exact Nat.mod_add_div ..

abbrev Coord (D : ℕ) := Fin D × Fin D
abbrev Obs (D : ℕ) := Fin D × Scale D
abbrev Label (D : ℕ) := (Coord D → ℤ) × (Obs D → ℤ)

def pt (a : ℤ) (d i : ℕ) : ℤ := a + (i:ℤ)*d
def U (B : ℕ) := B^12
def Q (B D : ℕ) := B^(D^2/4)
variable {D : ℕ}

def yval (B : ℕ) (θ : Fin D → ℝ) (n : ℤ) (j : ℕ) (r : Fin D) : ℝ :=
  Int.fract ((B:ℝ)^j * (θ r * n))

def normAt (B : ℕ) (θ : Fin D → ℝ) (n : ℤ) (j E : ℕ) : ℝ :=
  (B:ℝ)^(E-j) * ∑ r, yval B θ n j r ^ 2

def lab (B : ℕ) (θ : Fin D → ℝ) (n : ℤ) : Label D :=
  (fun p => ⌊(U B:ℝ) * yval B θ n p.1.val p.2⌋,
   fun p => if p.1.val ≤ level p.2 then
     ⌊(U B:ℝ) * Int.fract (normAt B θ n p.1.val (level p.2))⌋ else 0)

def word (B : ℕ) (θ : Fin D → ℝ) (a : ℤ) (d : ℕ) : Fin B → Label D :=
  fun i => lab B θ (pt a d i.val)

theorem line (B : ℕ) (θ : Fin D → ℝ) (a : ℤ) (d i j : ℕ) (r : Fin D) :
    Rel (yval B θ (pt a d i) j r) (yval B θ a j r + i * yval B θ d j r) := by
  unfold yval pt
  refine (relFrac _).trans (Rel.trans ?_ (((relFrac _).add ((relFrac _).nmul i)).symm))
  push_cast
  ring_nf
  exact Rel.refl _

theorem scale (B : ℕ) (θ : Fin D → ℝ) (n : ℤ) (j E : ℕ) (h : j ≤ E) (r : Fin D) :
    Rel ((B:ℝ)^(E-j) * yval B θ n j r) (yval B θ n E r) := by
  have hh := (relFrac ((B:ℝ)^j * (θ r * n))).nmul (B^(E-j))
  push_cast at hh
  rw [← mul_assoc _ ((B:ℝ)^j), ← pow_add, Nat.sub_add_cancel h] at hh
  exact hh.trans (relFrac _).symm

end
end E176
