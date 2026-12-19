import Conjectures.Asides.Xkcd2529Ink

/-! # The possible unoriented lines at spacings three and four -/

namespace MarbleWalk.Sweep
open Finset Perfect

def vectors (N : ℕ) : List Point :=
  if N = 3 then [(1,0),(0,1),(2,1),(2,-1),(1,2),(1,-2)]
  else [(2,0),(0,2),(1,1),(1,-1),(3,1),(3,-1),(1,3),(1,-3)]

def parallel (v p : Point) := v.1*p.2 = v.2*p.1
instance (v p : Point) : Decidable (parallel v p) := by unfold parallel; infer_instance

def along (v : Point) (j : ℤ) : Point := (j*v.1,j*v.2)

theorem along_sub (v : Point) (i j : ℤ) :
    along v (i-j) = along v i - along v j := by ext <;> simp [along,sub_mul]
theorem along_add (v : Point) (i j : ℤ) :
    along v (i+j) = along v i + along v j := by ext <;> simp [along,add_mul]

theorem along_parallel (v : Point) (i : ℤ) : parallel v (along v i) := by
  simp only [parallel,along];ring

structure Axis where
  N : ℕ
  v : Point
  gap : N ∈ [3,4]
  dir : v ∈ vectors N

namespace Axis
variable (d : Axis)

def pos (i : ℕ) := along d.v i

theorem positive : 0 < d.N := by have h := d.gap; simp at h;omega

theorem ne : d.v.1 ≠ 0 ∨ d.v.2 ≠ 0 := by
  have h : ∀ n ∈ [3,4], ∀ v ∈ vectors n, v.1 ≠ 0 ∨ v.2 ≠ 0 := by decide +kernel
  exact h _ d.gap _ d.dir

theorem injective : Function.Injective (along d.v) := by
  intro i j e
  rcases d.ne with h|h
  · exact mul_right_cancel₀ h (congrArg Prod.fst e)
  exact mul_right_cancel₀ h (congrArg Prod.snd e)

theorem unique : Function.Injective d.pos :=
  fun _ _ h => Int.ofNat_injective (d.injective h)

theorem pos_add (i j : ℕ) : d.pos (i+j) = d.pos i + d.pos j := by
  simp only [pos,Nat.cast_add,along_add]

theorem jump_size {p : Point} (hp : p ∈ classes d.N) (hv : parallel d.v p) :
    ∃ j : ℤ, -3 ≤ j ∧ j ≤ 3 ∧ p = along d.v j := by
  have h : ∀ n ∈ [3,4], ∀ v ∈ vectors n, ∀ p ∈ classes n, parallel v p →
      ∃ j ∈ ([-3,-2,-1,0,1,2,3] : List ℤ), p = along v j := by decide +kernel
  obtain ⟨j,hj,he⟩ := h _ d.gap _ d.dir _ hp hv
  simp at hj
  exact ⟨j,by omega,by omega,he⟩

theorem long {w : Path} (hw : SAW d.N w) (he : tip w = d.pos 3) :
    d.pos 1 ∈ guts w ∧ d.pos 2 ∈ guts w := by
  have h : ∀ n ∈ [3,4], ∀ v ∈ vectors n, ∀ w ∈ walks n, tip w = along v 3 →
      along v 1 ∈ guts w ∧ along v 2 ∈ guts w := by decide +kernel
  exact h _ d.gap _ d.dir _ (mem_walks.mpr hw) he

theorem clear (i : ℕ) : interiors d.N (d.pos i) (d.pos i) = 0 := by
  apply sum_eq_zero
  intro w h
  obtain ⟨hw,he⟩ := fromTo_mem.mp h
  exact (hw.tip_ne d.positive (add_left_cancel (he.trans (add_zero _).symm))).elim

theorem distant (i j : ℕ) (h : i+3 < j) : interiors d.N (d.pos i) (d.pos j) = 0 := by
  apply sum_eq_zero
  intro w hw
  obtain ⟨hw,he⟩ := fromTo_mem.mp hw
  have eq : tip w = along d.v ((j:ℤ)-i) := by
    rw [along_sub]
    change tip w = d.pos j - d.pos i
    rw [← he,add_sub_cancel_left]
  obtain ⟨k,_,hk,hk'⟩ := d.jump_size (tip_class hw) (eq.symm ▸ along_parallel _ _)
  have := d.injective (hk'.symm.trans eq)
  omega

theorem passes (i b : ℕ) (hb : b = 1 ∨ b = 2) :
    interiors d.N (d.pos i) (d.pos (i+3)) * ink [d.pos (i+b)] = 0 := by
  rw [interiors,sum_mul]
  apply sum_eq_zero
  intro w hw
  obtain ⟨hw,he⟩ := fromTo_mem.mp hw
  rw [pos_add] at he
  have t := d.long hw (add_left_cancel he)
  apply ink_kill
  rw [pos_add]
  exact shift_mem.mpr ⟨d.pos b,by rcases hb with rfl|rfl; exact t.1; exact t.2,rfl⟩

def track : Track where
  mark i := ink [d.pos i]
  edge i j := interiors d.N (d.pos i) (d.pos j)
  square i := ink_kill (by simp)
  symm _ _ := interiors_symm _ _ _
  loop := d.clear
  far := d.distant
  skip1 i := d.passes i 1 (Or.inl rfl)
  skip2 i := d.passes i 2 (Or.inr rfl)

end Axis
end MarbleWalk.Sweep
