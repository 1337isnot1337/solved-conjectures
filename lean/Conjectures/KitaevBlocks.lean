import Conjectures.KitaevLastProof

/-! Treat a full group visit or one cut tour as a single block.
Each block carries an entry row, an exit row and a level increment. -/

namespace KitaevTours.Last
open Finset Surplus Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : SemiTransitive G} {X : Finset V}

structure Chunk (V : Type*) where
  first : V
  rest : List V
  last : V

def Chunk.nodes (c : Chunk V) := (c.first :: c.rest) ++ [c.last]
def Chunk.weight (c : Chunk V) (D : SemiTransitive G) := D.costs.c c.first c.last
def Chunk.inside (c : Chunk V) (D : SemiTransitive G) := D.costs.cost c.first c.last c.rest
def Chunk.price (c : Chunk V) (D : SemiTransitive G) := c.inside D + c.weight D

inductive Block (V : Type*)
  | full (i : V)
  | path (c : Chunk V)

namespace Block

def pay (D : SemiTransitive G) : Block V → ℕ
  | full _ => 1
  | path c => c.price D

def head : Block V → V
  | full i => i
  | path c => c.first

variable [Fintype V]

def Valid (D : SemiTransitive G) (X : Finset V) : Block V → Prop
  | full i => i ∈ neighbors G X
  | path c => 0 < c.weight D ∧ ∀ x ∈ c.nodes, x ∉ X ∧ x ∉ neighbors G X

def Fits (D : SemiTransitive G) (X : Finset V) : Block V → Block V → Prop
  | full i, b => ∀ a ∈ neighbors G X, number D univ a ≤ number D univ i → ¬D.Reach b.head a
  | path c, b => D.costs.c b.head c.last ≤ c.weight D

def entry (D : SemiTransitive G) (X : Finset V) (t : ℕ) : Block V → V → ℕ
  | full i => D.costs.point i t
  | path c => level (row D X c.first) t

def exit (D : SemiTransitive G) (X : Finset V) (t : ℕ) : Block V → V → ℕ
  | full i => level (post D X i (capacity V+1)) t
  | path c => level (row D X c.last) (t+c.inside D)

theorem valid_head (dj : Disjoint X (neighbors G X)) {b : Block V} (h : Valid D X b) :
    b.head ∉ X := by
  cases b with
  | full i => exact disjoint_right.mp dj h
  | path c => exact (h.2 c.first (by simp [Chunk.nodes])).1

theorem entry_legal (D : SemiTransitive G) (X : Finset V) (t : ℕ) (b : Block V) :
    Legal D (entry D X t b) := by
  cases b with
  | full i => exact of_legal (D.costs.legal_point i t)
  | path c => exact (row_legal D X c.first).level t

theorem entry_ge (D : SemiTransitive G) (X : Finset V) (t : ℕ) (b : Block V) (x : V) :
    D.costs.c x b.head + t ≤ entry D X t b x := by
  cases b with
  | full i => exact le_rfl
  | path c => exact Nat.add_le_add_right (first_le D X c.first x) t

theorem exit_bound {b : Block V} (h : Valid D X b) (t : ℕ) (x : V) :
    exit D X t b x ≤ t + pay D b + 1 := by
  cases b with
  | full i =>
    have := post_bound D X i (capacity V+1) x
    simp only [exit,level,pay]
    omega
  | path c =>
    have := row_bound D X c.last x
    have := h.1
    simp only [exit,level,pay,Chunk.price]
    omega

theorem link (dj : Disjoint X (neighbors G X)) {b c : Block V}
    (hb : Valid D X b) (hc : Valid D X c) (fit : Fits D X b c) (t : ℕ) (x : V) :
    exit D X t b x ≤ entry D X (t+pay D b) c x := by
  have n := valid_head dj hc
  cases b with
  | full i =>
    have h := post_next (D:=D) (X:=X) (i:=i) hb n fit (capacity V+1) x
    refine le_trans ?_ (entry_ge _ _ _ _ _)
    simp only [exit,level,pay]
    omega
  | path p =>
    change D.costs.c c.head p.last ≤ p.weight D at fit
    have pos : 0 < p.weight D := hb.1
    cases c with
    | full j =>
      change j ∉ X at n
      change D.costs.c j p.last ≤ p.weight D at fit
      have le : row D X p.last x ≤ D.costs.c x j + p.weight D := by
        by_cases e : p.weight D = 1
        · rw [e] at fit ⊢
          exact row_exit n fit x
        have := row_bound D X p.last x
        omega
      simp only [exit,level,pay,entry,point,Chunk.price]
      omega
    | path q =>
      change D.costs.c q.first p.last ≤ p.weight D at fit
      have := row_next D X p.last q.first x
      simp only [exit,level,pay,entry,Chunk.price]
      omega

end Block
end
end KitaevTours.Last
