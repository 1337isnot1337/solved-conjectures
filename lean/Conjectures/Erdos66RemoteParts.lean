module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteParts.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteLayout
public import Conjectures.Erdos66Experiment

/-! Concatenating positions whose old and new words have the same
radix. The word code at the two ends fixes exactly the two fibers. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Digit

def pairing (O N : Word) (a b : ℕ) (hq : N.q = O.q) : Position where
  q := O.q
  pos := O.pos
  old := O.D
  fresh := N.D
  oldFixed := O.fiber a
  freshFixed := N.fiber b
  old_lt := O.lt
  fresh_lt x hx := (N.lt x hx).trans_eq hq
  old_sub := O.fiber_sub a
  fresh_sub := N.fiber_sub b

structure Part where
  pos : Position
  u : ℝ
  f : ℝ
  k : ℝ

structure Part.Checked (b p T : ℝ) (a : Part) : Prop where
  free : 1 ≤ a.u
  fresh : 0 ≤ a.f
  weight : 0 ≤ a.k
  bounds : a.pos.Bounds b p a.k a.u a.f T

def packed (r : ℕ → Part) (n : ℕ) (c d : Bool) :=
  concatenate (fun i ↦ (r i).pos.block c d) n

structure Run (O N : Word) (a z : ℕ) (b p T : ℝ) where
  n : ℕ
  r : ℕ → Part
  eq : N.q = O.q
  valid : ∀ i < n, (r i).Checked b p T
  q : ∀ c d, (packed r n c d).q = O.q
  left : ∀ c d, (packed r n c d).left = if c then O.fiber a else O.D
  right : ∀ c d, (packed r n c d).right = if d then N.fiber z else N.D

theorem packed_congr {n : ℕ} {r t : ℕ → Part} (hr : ∀ i < n, t i = r i) (c d : Bool) :
    packed t n c d = packed r n c d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun i hi ↦ hr i (Nat.lt_succ_of_lt hi))
    unfold packed at he ⊢
    rw [concatenate,concatenate,he,hr n (Nat.lt_succ_self n)]

theorem packed_append (r : ℕ → Part) (n : ℕ) (x : Part) (c d : Bool) :
    packed (Function.update r n x) (n+1) c d = (packed r n c d).join (x.pos.block c d) := by
  have he := packed_congr (r := r) (t := Function.update r n x) (n := n)
    (fun _ hi ↦ Function.update_of_ne (ne_of_lt hi) _ _) c d
  unfold packed at he ⊢
  rw [concatenate,he,Function.update_self]

namespace Run

variable {O N M R : Word} {a z : ℕ} {b p T u f k : ℝ}

def product (E : Run O N a z b p T) (g : Part → ℝ) := ∏ i ∈ range E.n, g (E.r i)

def empty (a z : ℕ) (b p T : ℝ) : Run (Word.free 0) (Word.free 0) a z b p T where
  n := 0
  r := fun _ ↦ ⟨pairing (Word.free 0) (Word.free 0) 0 0 rfl,1,1,1⟩
  eq := rfl
  valid := by simp
  q := by intro c d; rfl
  left := by
    intro c _
    change ({0} : Finset ℕ) = _
    cases c <;> ext <;> simp [Word.mem_fiber,Word.free_D,Word.free_code,Nat.mod_one]
  right := by
    intro _ d
    change ({0} : Finset ℕ) = _
    cases d <;> ext <;> simp [Word.mem_fiber,Word.free_D,Word.free_code,Nat.mod_one]

theorem product_empty (a z : ℕ) (b p T : ℝ) (g : Part → ℝ) :
    (empty a z b p T).product g = 1 := by simp [product,empty]

def append (E : Run O N (a%O.q) (z%N.q) b p T) (he : R.q = M.q)
    (hc : Part.Checked b p T ⟨pairing M R (a/O.q) (z/N.q) he,u,f,k⟩) :
    Run (O.join M) (N.join R) a z b p T where
  n := E.n+1
  r := Function.update E.r E.n ⟨pairing M R (a/O.q) (z/N.q) he,u,f,k⟩
  eq := by rw [Word.join_q,Word.join_q,E.eq,he]
  valid := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [Function.update_of_ne h.ne]
      exact E.valid i h
    · rw [Function.update_self]
      exact hc
  q := by
    intro c d
    rw [packed_append,Block.join,Word.join_q]
    dsimp only
    rw [E.q]
    rfl
  left := by
    intro c d
    rw [packed_append,Block.join]
    dsimp only
    rw [E.q,E.left]
    cases c <;> simp [Position.block,pairing,Word.join_D,Word.fiber_join]
  right := by
    intro c d
    rw [packed_append,Block.join]
    dsimp only
    rw [E.q,E.right,← E.eq]
    cases d <;> simp [Position.block,pairing,Word.join_D,Word.fiber_join]

theorem product_append (E : Run O N (a%O.q) (z%N.q) b p T) (he : R.q = M.q)
    (hc : Part.Checked b p T ⟨pairing M R (a/O.q) (z/N.q) he,u,f,k⟩) (g : Part → ℝ) :
    (E.append he hc).product g =
      E.product g * g ⟨pairing M R (a/O.q) (z/N.q) he,u,f,k⟩ := by
  simp only [product,append,prod_range_succ,Function.update_self]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (mem_range.mp hi).ne]

def align (E : Run O N a z b p T) {X Y X' Y' : Finset ℕ}
    {K U V H : ℝ} {d : ℕ} (hx : X ⊆ O.D) (hy : Y ⊆ N.D)
    (hx' : X' ⊆ O.fiber a) (hy' : Y' ⊆ N.fiber z)
    (hn : E.n ≤ 5*d) (hk : E.product Part.k ≤ K)
    (hu : E.product Part.u = U) (hf : E.product Part.f = V*H) :
    Aligned X Y X' Y' U V H T b p K d where
  n := E.n
  pos := fun i ↦ (E.r i).pos
  u := fun i ↦ (E.r i).u
  f := fun i ↦ (E.r i).f
  k := fun i ↦ (E.r i).k
  length := hn
  free i hi := (E.valid i hi).free
  fresh i hi := (E.valid i hi).fresh
  weight i hi := (E.valid i hi).weight
  old_total := hu
  new_total := hf
  loss := hk
  local_bounds i hi := (E.valid i hi).bounds
  box := by
    intro c d'
    change _ ⊆ (packed E.r E.n c d').left ∧ _ ⊆ (packed E.r E.n c d').right
    rw [E.left,E.right]
    exact ⟨by cases c; exact hx; exact hx',by cases d'; exact hy; exact hy'⟩

end Run
end Erdos66.Remote
