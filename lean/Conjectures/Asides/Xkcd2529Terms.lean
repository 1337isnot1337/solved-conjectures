import Conjectures.Asides.Xkcd2529Variables

/-! # Sparse row-vector operations for the truncated polynomial calculation

A term records its column and exponents. Like terms may simply remain as
multiple entries, which preserves their natural-number coefficients.
-/

namespace MarbleWalk.Polynomial
open Finset

structure Term where
  loc : Point
  X : Finset Point
  Z : Finset Point → ℕ

/-- The row x₀ e₀ᵀ. -/
def initial : Term := ⟨origin,{origin},fun _ => 0⟩

/-- A row of A followed by D. Reusing a variable in X gives zero. -/
def AD (n : ℕ) (t : Term) : List Term :=
  ((neighbors t.loc).filter fun p => p ∈ vertices n ∧ p ∉ t.X).map
    fun p => ⟨p,insert p t.X,t.Z⟩

/-- Multiply by the diagonal entry of B. -/
def B (t : Term) : Term :=
  ⟨t.loc,t.X,fun l => t.Z l + if t.loc ∈ l then 1 else 0⟩

def valid (n h : ℕ) (t : Term) : Bool := decide (∀ l ∈ axes n, t.Z l ≤ h)

def advance (n : ℕ) : ℕ → List Term → List Term
  | 0, ts => ts
  | i+1, ts => (advance n i ts).flatMap (AD n)

def row (n N h : ℕ) : ℕ → List Term
  | 0 => [initial]
  | k+1 => ((advance n N (row n N h k)).map B).filter (valid n h)

/-- A history is used only in the correctness proof, not the row operations.
The last i steps have yet to receive a new mark. -/
def encode (N k i : ℕ) (w : Path) : Term :=
  ⟨tip w,w.toFinset,fun l => (l ∩ beads N k (w.drop i)).card⟩

variable {n N k i h : ℕ} {w : Path}

theorem AD_encode (hw : SAW (N*k+i) w) (hle : N*k+i+1 ≤ n) :
    AD n (encode N k i w) = (extend w).map (encode N k (i+1)) := by
  have e : ((neighbors (tip w)).filter fun p => p ∈ vertices n ∧ p ∉ w.toFinset) =
      ((neighbors (tip w)).filter fun p => p ∉ w) := by
    apply List.filter_congr
    intro p hp
    have hp' : p ∈ vertices n := by
      by_cases h : p ∈ w
      · exact mem_vertices.mpr ((hw.diamond p h).trans (by omega))
      · have ha : SAW (N*k+i+1) (p::w) :=
          mem_walks.mp (mem_step.mpr ⟨mem_walks.mpr hw,mem_neighbors.mp hp,h⟩)
        exact mem_vertices.mpr ((ha.diamond p List.mem_cons_self).trans hle)
    simp [hp']
  simp only [AD,encode,extend,List.map_map,Function.comp_def]
  erw [e]
  apply List.map_congr_left
  intro p _
  simp only [tip,List.headD_cons,List.toFinset_cons,List.drop_succ_cons]

theorem B_encode (hN : 0 < N) (hw : SAW (N*(k+1)) w) :
    B (encode N k N w) = encode N (k+1) 0 w := by
  have fresh : tip w ∉ beads N k (w.drop N) := by
    have hn := hw.2.2.sublist (marks_sublist hN hw.1)
    rw [marks] at hn
    exact fun hp => hn.notMem (List.mem_toFinset.mp hp)
  simp only [B,encode,List.drop_zero]
  congr 1
  funext l
  have he : beads N (k+1) w = insert (tip w) (beads N k (w.drop N)) := by
    rw [beads,marks,List.toFinset_cons]
    rfl
  rw [he]
  by_cases e : tip w ∈ l
  · erw [inter_insert_of_mem e, card_insert_of_notMem (fun hh => fresh (mem_inter.mp hh).2),
      ite_eq_left e]
  · erw [inter_insert_of_notMem e,ite_eq_right e,add_zero]

theorem valid_encode (hN : 0 < N) (hn : 0 < n) (hw : SAW (N*k) w) (hle : N*k ≤ n) :
    valid n h (encode N k 0 w) = decide (maximum N k w ≤ h) := by
  apply Bool.eq_iff_iff.mpr
  rw [valid,decide_eq_true_eq,decide_eq_true_eq]
  exact cap_iff hn (marks_in hN hw hle)

end MarbleWalk.Polynomial
