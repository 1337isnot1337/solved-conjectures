module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GridFiber.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Supply

/-! The fiber of a code and the exact number of old free strings.
    The clipping radius y is allowed to be inside a new digit. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos66
open Digit

namespace Word
variable (W D : Word)

theorem fiber_mem (a : ℕ) (ha : a ∈ W.D) : a ∈ W.fiber a :=
  (W.mem_fiber a a).mpr ⟨ha,rfl⟩

theorem code_pair (x y : ℕ) :
    (W.join D).code x = (W.join D).code y ↔
      W.code (x%W.q) = W.code (y%W.q) ∧ D.code (x/W.q) = D.code (y/W.q) := by
  rw [join_code, join_code, code_mod, code_mod]
  exact ⟨pack_inj (W.code_lt _) (W.code_lt _),
    fun ⟨h₁,h₂⟩ ↦ by rw [h₁,h₂]⟩

theorem fiber_join (a : ℕ) :
    (W.join D).fiber a = packSet W.q (W.fiber (a%W.q)) (D.fiber (a/W.q)) := by
  ext x
  rw [mem_packSet (fun _ hx ↦ W.lt _ (W.fiber_sub _ hx)), mem_fiber, join_mem,
    code_pair, mem_fiber, mem_fiber]
  tauto

theorem free_frozen_D (k n : ℕ) :
    ((free k).join (frozen n)).D = range (2^k) := by
  ext x
  rw [join_mem, free_q, free_D, frozen_D, mem_singleton, mem_range, mem_range,
    and_iff_right (Nat.mod_lt _ (by positivity : 0 < 2^k)), Nat.div_eq_zero_iff]
  simp

theorem free_frozen_code (k n x : ℕ) :
    ((free k).join (frozen n)).code x = x%(2^(k+n)) :=
  congrArg (fun W ↦ W.code x) (free_join k n)

theorem free_frozen_fiber (k n a : ℕ) (ha : a ∈ ((free k).join (frozen n)).D) :
    ((free k).join (frozen n)).fiber a = {a} := by
  ext x
  rw [mem_fiber, mem_singleton]
  constructor
  · rintro ⟨hx,he⟩
    have h₁ := ((free k).join (frozen n)).lt _ hx
    have h₂ := ((free k).join (frozen n)).lt _ ha
    rw [join_q, free_q, frozen_q, ← pow_add] at h₁ h₂
    rwa [free_frozen_code, free_frozen_code, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at he
  · rintro rfl
    exact ⟨ha,rfl⟩

end Word

namespace Grid
variable (g : Grid) (A : Library)

def freeCount (y x w : ℕ) : ℕ :=
  2^(g.freeBits (min y (x+w)) - g.freeBits (min y x))

theorem freeCount_pos (y x w : ℕ) : 0 < g.freeCount y x w := by
  unfold freeCount
  positivity

theorem freeCount_add (y x w n : ℕ) :
    g.freeCount y x (w+n) = g.freeCount y x w * g.freeCount y (x+w) n := by
  have h₁ := g.freeBits_mono (show min y x ≤ min y (x+w) by omega)
  have h₂ := g.freeBits_mono (show min y (x+w) ≤ min y (x+w+n) by omega)
  unfold freeCount
  rw [← add_assoc, ← pow_add]
  congr 1
  omega

theorem lower_extend (v : g.Valid) (n : ℕ) :
    g.full A 0 (g.m+n) = (g.lower A).join (Word.free n) := by
  rw [full_add, zero_add, Released.full A (g := g) (Or.inl le_rfl) v]
  rfl

variable {g} {x w y : ℕ}

theorem Restricted.freeCount_eq (h : g.Restricted x w) (hy : g.m ≤ y) :
    g.freeCount y x w = 1 := by
  have he := h.1.end_le.trans hy
  rw [freeCount, min_eq_right he, min_eq_right (by omega : x ≤ y), h.bits, Nat.sub_self, pow_zero]

theorem Released.freeCount_eq (h : g.Released x w) (hy : g.m ≤ y) :
    g.freeCount y x w = 2^(min w (y-x)) := by
  unfold freeCount
  congr 1
  have hhi := g.high_le
  unfold Released high at h
  unfold high at hhi
  unfold freeBits
  omega

theorem Released.slice_D (hr : g.Released x w) (v : g.Valid) (hy : g.m ≤ y) :
    (g.slice A y x w).D = range (g.freeCount y x w) := by
  rw [hr.clip A v y, Word.free_frozen_D, hr.freeCount_eq hy]

theorem Released.slice_fiber (hr : g.Released x w) (v : g.Valid) {a : ℕ}
    (ha : a ∈ (g.slice A y x w).D) : (g.slice A y x w).fiber a = {a} := by
  rw [hr.clip A v y] at ha ⊢
  exact Word.free_frozen_fiber _ _ _ ha

theorem Released.full_fiber (hr : g.Released x w) (v : g.Valid) {a : ℕ}
    (ha : a ∈ (g.full A x w).D) : (g.full A x w).fiber a = {a} :=
  hr.slice_fiber A v ha

theorem Released.zero_D (hr : g.Released x w) (v : g.Valid) :
    (g.slice A 0 x w).D = {0} := by
  rw [hr.frozen A v (Nat.zero_le _),Word.frozen_D]

end Grid
end Erdos66
