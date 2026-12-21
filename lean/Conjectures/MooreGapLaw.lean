import Conjectures.MooreGapDefs

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {u v : V} {m : ℕ}

theorem toggle (c : G.Coloring (Fin 2)) (h : G.Adj u v) (i : Fin 2) :
    c v = i ↔ c u ≠ i := by
  have ne := c.valid h
  omega

theorem color_walk (c : G.Coloring (Fin 2)) (p : G.Walk u v) :
    Even p.length ↔ c u = c v := by
  induction p with
  | nil => simp
  | @cons a b t h p ih =>
    rw [SimpleGraph.Walk.length_cons,Nat.even_add_one,ih,toggle c h,not_not]

variable [Fintype V]

def sector (c : G.Coloring (Fin 2)) (m : ℕ) (u : V) :=
  univ.filter fun v => (Even m ↔ c u = c v)

theorem sector_pair (c : G.Coloring (Fin 2)) (h : G.Adj u v) (m : ℕ) :
    (sector c m u).card + (sector c m v).card = Fintype.card V := by
  have eq : sector c m v = univ.filter fun w => ¬ (Even m ↔ c u = c w) := by
    ext w
    simp only [sector,mem_filter,toggle c h]
    tauto
  rw [eq,sector,card_filter_add_card_filter_not,card_univ]

variable [DecidableEq V] [DecidableRel G.Adj]

theorem row_color (c : G.Coloring (Fin 2)) (pos : 0 < (row G m u v).card) :
    Even m ↔ c u = c v := by
  obtain ⟨p,hp⟩ := card_pos.mp pos
  exact (mem_row.mp hp).2.2.symm.trans (color_walk c p)

theorem cover (c : G.Coloring (Fin 2)) (diam : G.ediam ≤ ↑(m+1:ℕ))
    (color : Even m ↔ c u = c v) : 1 ≤ (row G m u v).card := by
  have le : G.edist u v ≤ ↑(m+1:ℕ) := edist_le_ediam.trans diam
  have conn := reachable_of_edist_ne_top (le.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨p,path,len⟩ := conn.exists_path_of_dist
  have same := (color_walk c p).trans color.symm
  have small := len.le.trans (Nat.cast_le.mp (conn.coe_dist_eq_edist.trans_le le))
  refine card_pos.mpr ⟨p,mem_row.mpr ⟨?_,reduced_path path,same⟩⟩
  simp only [Nat.even_iff] at same
  omega

theorem sector_le (c : G.Coloring (Fin 2)) (diam : G.ediam ≤ ↑(m+1:ℕ)) (u : V) :
    (sector c m u).card ≤ volume G m u := calc
  _ = ∑ v, (if Even m ↔ c u = c v then 1 else 0 : ℕ) := by simp [sector]
  _ ≤ _ := by
    apply sum_le_sum
    intro v _
    split
    · exact cover c diam ‹_›
    · exact Nat.zero_le _

end
end MooreGap.EvenWalk
