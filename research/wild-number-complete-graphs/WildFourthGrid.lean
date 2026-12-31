import WildFourthMass
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max

/-!
# A bound for placements in a rectangle

Some tests can insist that the chosen cells miss at least one in
each row. At any threshold subtract the smallest excess of a cell in
each such row. The argument also works for columns by transposition.
-/

namespace WildExchange.Teams.Fourth.Grid
open Finset

abbrev Axis := Fin 10
abbrev Cell := Axis × Axis

structure Table where
  rows : Finset Axis
  cols : Finset Axis
  miss : Bool
  p : Cell → ℕ
  z : ℕ

variable (t : Table)

def row (i : Axis) := t.cols.image (fun j => (i,j))

def cells := t.rows ×ˢ t.cols

def over (c : Cell) := t.p c - t.z

def low (i : Axis) : ℕ :=
  if t.miss then
    let values := (row t i).image (over t)
    if h : values.Nonempty then values.min' h else 0
  else 0

/-- For g entries this is an upper bound even when the same
threshold is used at every entry of the rectangle. -/
def bound (g : ℕ) :=
  g*t.z + ∑ c ∈ cells t, over t c - ∑ i ∈ t.rows, low t i

def Fits (G : Finset Cell) :=
  G ⊆ cells t ∧ (t.miss = true → ∀ i ∈ t.rows, ∃ c ∈ row t i, c ∉ G)

/-- In a rectangle, delete D and optionally one further cell per row.
If a prescribed matching misses a row, its deletion there can be padded
by an arbitrary cell. Transpose first when the columns are shorter. -/
theorem choose (D : Finset Cell) (hole : Axis → Axis)
    (inside : t.miss = true → ∀ i ∈ t.rows, hole i ∈ t.cols)
    (n : ℕ) (size : n + D.card + (if t.miss then t.rows.card else 0) ≤
      t.rows.card*t.cols.card) :
    ∃ G : Finset Cell, G.card = n ∧ Fits t G ∧ Disjoint G D ∧
      (t.miss = true → ∀ i ∈ t.rows, (i,hole i) ∉ G) := by
  let E : Finset Cell := if t.miss then t.rows.image (fun i => (i,hole i)) else ∅
  have sub : E.card ≤ (if t.miss then t.rows.card else 0) := by
    unfold E
    split
    · exact card_image_le
    · simp
  have enough : n ≤ (cells t \ (D ∪ E)).card := by
    have a := le_card_sdiff (D ∪ E) (cells t)
    have b := card_union_le D E
    have c : (cells t).card = t.rows.card * t.cols.card := card_product _ _
    omega
  obtain ⟨G,ss,e⟩ := exists_subset_card_eq enough
  have clean : ∀ c ∈ G, c ∉ D ∪ E := fun _ h => (mem_sdiff.mp (ss h)).2
  have missing (k : t.miss = true) (i) (hi : i ∈ t.rows) : (i,hole i) ∉ G := by
    intro h
    apply clean _ h
    apply mem_union_right
    simp only [E,k,↓reduceIte]
    exact mem_image_of_mem _ hi
  refine ⟨G,e,⟨ss.trans sdiff_subset,fun k i hi => ?_⟩,disjoint_left.mpr ?_,missing⟩
  · exact ⟨(i,hole i),mem_image_of_mem (fun j => (i,j)) (inside k i hi),missing k i hi⟩
  · exact fun _ h k => clean _ h (mem_union_left _ k)

theorem below {G : Finset Cell} (fit : Fits t G) :
    ∑ c ∈ G, t.p c ≤ bound t G.card := by
  have lo : ∑ i ∈ t.rows, low t i ≤ ∑ c ∈ cells t \ G, over t c := by
    have eq : ∀ c ∈ cells t \ G, Prod.fst c ∈ t.rows :=
      fun _ h => (mem_product.mp (mem_sdiff.mp h).1).1
    rw [← sum_fiberwise_of_maps_to eq]
    refine sum_le_sum fun i hi => ?_
    unfold low
    split
    · rename_i h
      obtain ⟨c,hc,no⟩ := fit.2 h i hi
      have k : c ∈ (cells t \ G).filter (fun w => w.1 = i) := by
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_product.mpr ⟨hi,hj⟩,no⟩,rfl⟩
      have present := mem_image_of_mem (over t) hc
      dsimp only
      rw [dite_eq_left (show ((row t i).image (over t)).Nonempty from ⟨_,present⟩)]
      exact le_trans (min'_le _ _ present)
        (single_le_sum (f := over t) (fun _ _ => Nat.zero_le _) k)
    · exact Nat.zero_le _
  have u := sum_le_sum (s := G) fun c _ => show t.p c ≤ t.z + over t c by unfold over; omega
  have a : (∑ c ∈ cells t \ G, over t c) + (∑ c ∈ G, over t c) = ∑ c ∈ cells t, over t c :=
    sum_sdiff fit.1
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at u
  unfold bound
  omega

structure Use {S : Type*} (G : Finset S) (score : S → ℕ) where
  table : Table
  cell : S → Cell
  distinct : Set.InjOn cell G
  valid : Fits table (G.image cell)
  cost : ∀ s ∈ G, score s = table.p (cell s)

theorem at_most {S : Type*} {G : Finset S} {p : S → ℕ} (a : Use G p) :
    ∑ s ∈ G, p s ≤ bound a.table G.card := by
  rw [sum_congr rfl a.cost]
  have h := below a.table a.valid
  rwa [card_image_of_injOn a.distinct,sum_image a.distinct] at h

end WildExchange.Teams.Fourth.Grid
