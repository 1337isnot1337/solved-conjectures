import Conjectures.CageShiftBasic

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

def H (G : SimpleGraph V) (r : ℕ) (D : Matrix V V ℝ) (p : V × V) :=
  D (toward G r p.1 p.2) p.2 - D p.1 (toward G r p.2 p.1)

def shell (G : SimpleGraph V) (j : ℕ) : Finset (V × V) :=
  univ.filter fun p => Segment G (j+1) p.1 p.2

def outside (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (x y : V) :=
  (G.neighborFinset x).erase (toward G r x y)

def extensions (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (p : V × V) :=
  outside G r p.1 p.2 ×ˢ outside G r p.2 p.1

def inside (G : SimpleGraph V) (r : ℕ) (p : V × V) :=
  (toward G r p.1 p.2, toward G r p.2 p.1)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_shell {p : V × V} :
    p ∈ shell G j ↔ Segment G (j+1) p.1 p.2 := by simp [shell]

theorem mem_outside {w : V} :
    w ∈ outside G r x y ↔ w ≠ toward G r x y ∧ G.Adj x w := by simp [outside]

theorem outside_card (reg : G.IsRegularOfDegree d) (hg : Long G r)
    (le : j+1 ≤ r) (seg : Segment G (j+1) x y) :
    (outside G r x y).card = d-1 := by
  rw [outside,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (seg.adj hg le)),
    card_neighborFinset_eq_degree,reg x]

theorem extend (hg : Long G r) (le : j+3 ≤ r) {p q : V × V} (hp : p ∈ shell G j)
    (hq : q ∈ extensions G r p) : q ∈ shell G (j+2) ∧ inside G r q = p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨a,b⟩ := q
  have seg : Segment G (j+1) x y := mem_shell.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hq
  obtain ⟨an,ax⟩ := mem_outside.mp ha
  obtain ⟨bn,by'⟩ := mem_outside.mp hb
  obtain ⟨left,pa,eq⟩ := seg.raise hg (by omega) ax an
  obtain ⟨right,pb,eq'⟩ := (left.rev hg (by omega)).raise hg le by' (eq.symm ▸ bn)
  exact ⟨mem_shell.mpr (right.rev hg le),Prod.ext (eq'.trans pa) pb⟩

theorem disjoint_blocks (hg : Long G r) (le : j+3 ≤ r) :
    (↑(shell G j) : Set (V × V)).PairwiseDisjoint (extensions G r) := by
  intro p hp p' hp' ne
  apply Finset.disjoint_left.mpr
  intro q hq hq'
  exact ne ((extend hg le hp hq).2.symm.trans (extend hg le hp' hq').2)

theorem sum_extensions (hg : Long G r) (le : j+3 ≤ r) (f : V × V → ℝ)
    (nn : ∀ q, 0 ≤ f q) :
    ∑ p ∈ shell G j, ∑ q ∈ extensions G r p, f q ≤ ∑ q ∈ shell G (j+2), f q := by
  rw [← sum_biUnion (disjoint_blocks hg le)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => nn q)
  intro q hq
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp hq
  exact (extend hg le hp h).1
end
end MooreGap.Cage.Shift
