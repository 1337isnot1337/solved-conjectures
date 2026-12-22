import Conjectures.Asides.Xkcd2529Symmetry

/-! # Distance beyond either boundary of a 45-degree cone -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

def slope (d : Bool) (p : Point) : ℤ := (if d then p.1 else -p.1) - p.2
def offset (back : Bool) (w : Path) (p : Point) := if back then tip w - p else p
def extent (back d : Bool) (w : Path) :=
  insert (0:ℤ) (w.toFinset.image fun p => slope d (offset back w p))

def dev (back d : Bool) (w : Path) :=
  (extent back d w).max' ⟨0,mem_insert_self _ _⟩

variable {w a b : Path} {p : Point} {i j n : ℕ} {d back : Bool} {z : ℤ}

theorem dev_nonneg (back d : Bool) (w : Path) : 0 ≤ dev back d w :=
  le_max' _ _ (mem_insert_self _ _)

theorem le_dev (back d : Bool) (hp : p ∈ w) :
    slope d (offset back w p) ≤ dev back d w :=
  le_max' (extent back d w) _ (mem_insert_of_mem (mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,rfl⟩))

theorem dev_le (hz : 0 ≤ z) (h : ∀ p ∈ w, slope d (offset back w p) ≤ z) :
    dev back d w ≤ z := by
  apply max'_le
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · exact hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  exact h _ (List.mem_toFinset.mp hp)

theorem dev_nil (back d : Bool) : dev back d [origin] = 0 := by
  refine le_antisymm (dev_le le_rfl ?_) (dev_nonneg _ _ _)
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  cases back <;> cases d <;> decide

theorem slope_abs (hw : Valid w) (d : Bool) (hp : p ∈ w) :
    -(len w:ℤ) ≤ slope d p ∧ slope d p ≤ len w := by
  have := hw.walk.diamond p hp
  unfold slope
  split <;> omega

theorem dev_bound (hw : Valid w) (back d : Bool) :
    dev back d w ≤ 2*(len w:ℤ) := by
  apply dev_le (by omega)
  intro p hp
  have h := slope_abs hw d hp
  have h' := slope_abs hw d hw.walk.has_tip
  cases back <;> cases d <;> simp [offset,slope] at h h' ⊢ <;> omega

theorem slope_add (d : Bool) (p q : Point) : slope d (p+q) = slope d p + slope d q := by
  cases d <;> simp [slope] <;> omega

theorem dev_combine (ha : Valid a) (hb : Valid b) (back d : Bool) :
    dev back d (combine back a b) ≤ max (2*(len a:ℤ)) (slope d (tip a) + dev back d b) := by
  apply dev_le (le_max_of_le_left (by omega))
  intro p hp
  cases back
  · change slope d p ≤ _
    rcases mem_join a hb.walk hp with h|⟨q,hq,_,rfl⟩
    · exact le_max_of_le_left ((le_dev false d h).trans (dev_bound ha false d))
    · rw [slope_add]
      exact le_max_of_le_right (add_le_add le_rfl (le_dev false d hq))
  · change slope d (tip (join b a) - p) ≤ _
    rw [join_tip _ ha.walk]
    rcases mem_join b ha.walk hp with h|⟨q,hq,_,rfl⟩
    · rw [add_comm (tip b),add_sub_assoc,slope_add]
      exact le_max_of_le_right (add_le_add le_rfl (le_dev true d h))
    · rw [add_sub_add_left_eq_sub]
      exact le_max_of_le_left ((le_dev true d hq).trans (dev_bound ha true d))

theorem slope_pair (ha : Atom a) (d : Bool) :
    slope d (tip a) + slope d (tip (a.map flipX)) ≤ -2 := by
  have := ha.1.height ha.2.1
  rw [tip_map ha.1.1]
  cases d <;> simp [slope,flipX] <;> omega

end
end MarbleWalk.Bridges
