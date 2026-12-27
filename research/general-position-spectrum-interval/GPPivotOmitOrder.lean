import GPPivotOmitBase
import GPPivotOrder
import GPPivotLabel

/-! # Labels before processing the first omitted pivot -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
  {J B N S : Finset V} {e w x y : V} {r k p L : V → ℕ} {t : ℕ}

/-- Data up to the pivot w, including selection of e and of the entire
prefix before w. The label argument itself does not require w to be absent. -/
structure Omission (U : Arcs V) (t : ℕ) (J B N : Finset V) (e w : V)
    (r k p L : V → ℕ) (D : Arcs V) (S : Finset V) : Prop where
  ctx : Exterior U t J B
  he : e ∈ B
  es : e ∈ S
  pick : Chosen U t J B e r k D S
  nm : ∀ n, n ∈ N ↔ n ∈ J ∧ U e n
  po : PivotOrder U N p L k
  hw : w ∈ N
  sel : ∀ z, Past N p (p w) z → z ∈ S ∩ J

variable (g : Omission U t J B N e w r k p L D S)
include g

/-- The first pivot touching a selected nonpivot points to it, and
therefore must have been omitted. -/
private theorem Omission.first_arc (hx : x ∈ S ∩ J) (ex : ¬ U e x)
    (hit : ∃ z ∈ N, U z x) :
    ∃ n ∈ N, D e n ∧ D n x ∧ U n x ∧ n ∉ S ∩ J ∧ ¬ Seen U N p (p n) x := by
  obtain ⟨n,hn,nx,first⟩ := first_neighbour p hit
  obtain ⟨nj,en⟩ := (g.nm n).mp hn
  have xn : x ∉ N := fun h => ex ((g.nm x).mp h).2
  have arc := g.pick.early n nj x hx (g.po.pivot_lt hn xn first) nx
  exact ⟨n,hn,g.pick.into e g.he n nj en,arc,nx,
    fun hs => g.pick.no_cross g.he g.es hs hx en ex arc,first⟩

/-- Every selected nonpivot remains in the negative cell. -/
theorem Omission.positive (hx : x ∈ S ∩ J) (seen : Seen U N p (p w) x) :
    U e x := by
  by_contra ex
  obtain ⟨z,hz,zx⟩ := seen
  obtain ⟨n,hn,_,_,_,out,first⟩ := g.first_arc hx ex ⟨z,hz.1,zx⟩
  apply out
  apply g.sel
  exact ⟨hn,lt_of_not_ge fun ge => first ⟨z,⟨hz.1,hz.2.trans_le ge⟩,zx⟩⟩

/-- Suppose the head y of a selected arc between nonpivots has no
auxiliary neighbour. Then x and y have the same pivot contacts, so the
original labels are ordered by the final tie-break. -/
private theorem Omission.contacts (hx : x ∈ S ∩ J) (hy : y ∈ S ∩ J)
    (xy : D x y) (ex : ¬ U e x) (ey : ¬ U e y)
    (clear : ∀ z ∈ N \ insert w (S ∩ J), ¬ U z y) :
    (∀ z ∈ N, U z x ↔ U z y) ∧ L y ≤ L x := by
  have xn : x ∉ N := fun h => ex ((g.nm x).mp h).2
  have yn : y ∉ N := fun h => ey ((g.nm y).mp h).2
  have le := g.pick.forward g.ctx hx hy xy
  by_cases hit : ∃ z ∈ N, U z y
  · -- Only w can be the first pivot neighbour of y.
    have inside (z) (hz : z ∈ N) (zy : U z y) : z ∈ insert w (S ∩ J) := by
      by_contra out
      exact clear _ (mem_sdiff.mpr ⟨hz,out⟩) zy
    obtain ⟨n,hn,_,_,ny,out,_⟩ := g.first_arc hy ey hit
    have nw := (mem_insert.mp (inside _ hn ny)).resolve_right out
    have wy : U w y := nw ▸ ny
    have nx : ¬ Seen U N p (p w) x := fun s => ex (g.positive hx s)
    have ny' : ¬ Seen U N p (p w) y := fun s => ey (g.positive hy s)
    have wx : U w x := by
      by_contra miss
      apply le.not_gt
      refine g.po.neg _ g.hw y x (fun h => yn h.1) (fun h => xn h.1)
        (fun eq => yn (eq ▸ g.hw)) (fun eq => xn (eq ▸ g.hw)) ?_ ny' wy miss
      exact fun z hz => iff_of_false (fun zy => ny' ⟨z,hz,zy⟩) (fun zx => nx ⟨z,hz,zx⟩)
    refine g.po.private_le xn yn g.hw wx wy nx ny' ?_ le
    intro z hz zy
    rcases mem_insert.mp (inside z hz zy) with zw | zs
    · exact zw.symm ▸ wx
    have ez := ((g.nm z).mp hz).2
    have yz := ((g.pick.o z y).2.2 zy).resolve_left
      (g.pick.no_cross g.he g.es zs hy ez ey)
    have xz := general_transitive g.pick.o g.pick.gen
      x (inter_subset_left hx) y (inter_subset_left hy) z (inter_subset_left zs) xy yz
    exact (g.ctx.sym x z).mp ((g.pick.o x z).1 xz)
  -- If y misses every pivot, any pivot contact of x gives a geodesic
  -- e → n → x → y with an inadmissible selected internal vertex.
  push Not at hit
  have none : ∀ z ∈ N, ¬ U z x := by
    intro z hz zx
    obtain ⟨n,_,en,nx,_⟩ := g.first_arc hx ex ⟨z,hz,zx⟩
    have ne : x ≠ y := by
      rintro rfl
      exact (g.pick.o x x).2.1 xy xy
    exact g.pick.no_three g.ctx g.he g.es hx hy ne ey
      (fun u uj eu => hit _ ((g.nm u).mpr ⟨uj,eu⟩))
      (i := 2) (j := 1) rfl ⟨n,en,x,nx,rfl⟩ ⟨y,xy,rfl⟩
  have same (z) (hz : z ∈ N) := iff_of_false (none z hz) (hit z hz)
  exact ⟨same,le_of_not_gt (fun lt =>
    le.not_gt (g.po.tie y x yn xn (fun z hz => (same z hz).symm) lt))⟩

/-- Effective entry labels never increase along an original selected
arc. The auxiliary set excludes the vertex w being restored. -/
theorem Omission.monotone (ord : PathOrder U B r) (first : r e = 0) (h : Direct U B r L)
    (hx : x ∈ S ∩ J) (hy : y ∈ S ∩ J) (xy : D x y) :
    effective U (N \ insert w (S ∩ J)) L y ≤ effective U (N \ insert w (S ∩ J)) L x := by
  let A := N \ insert w (S ∩ J)
  by_cases ey : U e y
  · rw [effective_one h g.he first ey]
    exact effective_pos h A x
  have ex : ¬ U e x := fun ex => g.pick.no_cross g.he g.es hx hy ex ey xy
  by_cases hit : ∃ a ∈ A, U a y
  · obtain ⟨a,ha,ay⟩ := hit
    exact (effective_le L ha ay).trans (effective_two h ord g.he first ex A)
  push Not at hit
  obtain ⟨same,le⟩ := g.contacts hx hy xy ex ey hit
  have none (a) (ha : a ∈ A) : ¬ U a x :=
    fun ax => hit a ha ((same a (mem_sdiff.mp ha).1).mp ax)
  rw [effective_eq L hit, effective_eq L none]
  exact le

end GPInterval.Rank.Pair.Top
