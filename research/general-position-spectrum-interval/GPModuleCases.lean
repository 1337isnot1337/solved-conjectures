import GPModuleRoutes
import GPModuleMiddle

/-! # Choosing an endpoint when the score is two

If a shortest path from the first contact to the left endpoint goes
through the right endpoint, no shortest path from A into B can use
the left endpoint internally. Otherwise every vertex of B is reached
from the right endpoint through the left, and the opposite exclusion
holds for paths from B into A.
-/

namespace GPInterval.Rank.Pair.Top
open Finset Two

variable {V : Type*} [Fintype V] [DecidableEq V]
  {U D : Arcs V} {A B : Finset V} {r s : V → ℕ} {L R w f h a b : V}

/-- Entering B via its first vertex cannot be part of a shortest
return to L. The same contact can go directly to h, or is already w. -/
private theorem ModuleArc.no_first (d : ModuleArc U D A B r s L R w f h) :
    ¬ Between D R f L := by
  intro bet
  obtain ⟨i, j, rf, fl, rl⟩ := geo_between bet
  obtain ⟨n, wl, length⟩ := d.geoBA_split d.hf d.hL fl
  obtain ⟨k, le, walk⟩ := d.first_exit d.hR d.hf rf.1
  have := d.sf
  have := d.big
  rcases walk with rh | rw
  · exact rl.2 (k + (n+1)) (by omega) (Two.append rh
      (show Walk D (n+1) h L from ⟨w, d.back, wl.1⟩))
  exact rl.2 (k+n) (by omega) (Two.append rw wl.1)

/-- From B the shortest route to R passes through w. Any shortest
continuation to L therefore gives the first alternative. -/
private theorem ModuleArc.via_right (d : ModuleArc U D A B r s L R w f h)
    (hb : b ∈ B) (bet : Between D b R L) : Between D w R L := by
  obtain ⟨i, j, br, rl, bl⟩ := geo_between bet
  have distance := geo_unique br (d.geoBA hb d.hR d.mid.2.le)
  have bw := d.geoBA hb d.hw le_rfl
  rw [Nat.sub_self, Nat.add_zero] at bw
  refine ⟨_, _, (d.geoA d.hw d.hR d.mid.2.le).1, rl.1, ?_⟩
  intro k lt walk
  exact bl.2 (B.card - s b + k) (by omega) (Two.append bw.1 walk)

/-- Three orders of L, R and b are impossible by the forward distances.
A fourth gives a shortest path from w through R to L. -/
private theorem ModuleArc.orders (d : ModuleArc U D A B r s L R w f h)
    (small : score D ≤ 2) (no : ¬ Between D w R L) (hb : b ∈ B) :
    Between D R L b ∨ Between D R b L := by
  have mid := d.mid
  have lr : L ≠ R := ne_of_apply_ne r (mid.1.trans mid.2).ne
  have lb : L ≠ b := fun e => disjoint_left.mp d.dis d.hL (e.symm ▸ hb)
  have rb : R ≠ b := fun e => disjoint_left.mp d.dis d.hR (e.symm ▸ hb)
  have ahead := d.geoA d.hL d.hR (mid.1.trans mid.2).le
  have intoB := d.geoAB d.hL hb mid.1.le
  have fromB := d.geoBA hb d.hR mid.2.le
  have col := score_triples D univ small L (mem_univ _) R (mem_univ _) b (mem_univ _) lr lb rb
  rcases col with bet | bet | bet | bet | bet | bet
  · obtain ⟨i, j, x, y, z⟩ := geo_between bet
    have := geo_unique x ahead
    have := geo_unique z intoB
    have long : 2 ≤ j := by
      cases j with
      | zero => exact (rb y.1).elim
      | succ j =>
        cases j with
        | zero =>
          obtain ⟨v, rv, vb⟩ := y.1
          exact (d.missR b hb ((d.o R b).1 ((show v = b from vb) ▸ rv))).elim
        | succ j => omega
    split_ifs at * <;> omega
  · obtain ⟨i, j, x, y, z⟩ := geo_between bet
    have := geo_unique x intoB
    have := geo_unique y fromB
    have := geo_unique z ahead
    split_ifs at * <;> omega
  · exact .inl bet
  · exact .inr bet
  · obtain ⟨i, j, x, y, z⟩ := geo_between bet
    obtain ⟨n, _, eq⟩ := d.geoBA_split hb d.hL x
    have := geo_unique y ahead
    have := geo_unique z fromB
    omega
  exact (no (d.via_right hb bet)).elim

/-- Without the first alternative, the order R, L, f forces every
shortest R-to-B distance to exceed the R-to-L distance. -/
private theorem ModuleArc.via_left (d : ModuleArc U D A B r s L R w f h)
    (small : score D ≤ 2) (no : ¬ Between D w R L) (hb : b ∈ B) :
    Between D R L b := by
  have first := (d.orders small no d.hf).resolve_right d.no_first
  obtain ⟨i, j, rl₀, _, rf⟩ := geo_between first
  refine (d.orders small no hb).resolve_right ?_
  intro bet
  obtain ⟨p, q, rb, bl, rl⟩ := geo_between bet
  obtain ⟨k, le, walk⟩ := d.first_entry d.hR hb rb.1
  have length := geo_unique rl rl₀
  have pos := geo_pos bl (fun e => disjoint_left.mp d.dis d.hL (e ▸ hb))
  exact rf.2 k (by omega) walk

/-- Inspect the first step of a common shortest R-to-L segment. Its
head cannot be L, since closing the path on A would make G traceable.
Every other possible head shortens one of the two claimed routes. -/
private theorem ModuleArc.incompatible (d : ModuleArc U D A B r s L R w f h)
    (first : Between D w R L) (hb : b ∈ B) : ¬ Between D R L b := by
  intro second
  obtain ⟨i, j, wr, rl, wl⟩ := geo_between first
  obtain ⟨k, l, rl', lb, rb⟩ := geo_between second
  have mid := d.mid
  have := geo_unique wr (d.geoA d.hw d.hR mid.2.le)
  have := geo_unique lb (d.geoAB d.hL hb mid.1.le)
  have := geo_unique rl rl'
  have pos := geo_pos rl (ne_of_apply_ne r (mid.1.trans mid.2).ne.symm)
  obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
  obtain ⟨x, rx, xl⟩ := rl.1
  have edge := (d.o _ _).1 rx
  have hx : x ∈ A := by
    have both : x ∈ A ∪ B := by rw [d.cover]; exact mem_univ x
    exact (mem_union.mp both).resolve_right (fun xb => d.missR x xb edge)
  have := d.left.lt x hx
  have := d.rR
  rcases le_or_gt (r w) (r x) with late | early
  · exact wl.2 (r x - r w + n) (by omega) (Two.append (d.geoA d.hw hx late).1 xl)
  have xl' : r x ≠ r L := fun e => d.toModuleOrder.missLR ((d.left.inj x hx L d.hL e) ▸ edge)
  have := d.rL
  exact rb.2 (r w - r x + (if b = h then 2 else 1) + 1) (by omega)
    ⟨x, rx, (d.geoAB hx hb early.le).1⟩

/-- An early start already reaches B along the forward order. A later
start could use the route through R supplied by the first alternative. -/
private theorem ModuleArc.exclude_left (d : ModuleArc U D A B r s L R w f h)
    (first : Between D w R L) (ha : a ∈ A) (hb : b ∈ B) (ne : a ≠ L) :
    ¬ Between D a L b := by
  intro bet
  obtain ⟨p, q, al, lb, ab⟩ := geo_between bet
  have mid := d.mid
  have := d.rL
  rcases le_or_gt (r a) (r w) with early | late
  · have := geo_unique ab (d.geoAB ha hb early)
    have := geo_unique lb (d.geoAB d.hL hb mid.1.le)
    have := geo_pos al ne
    omega
  obtain ⟨i, j, wr, rl, wl⟩ := geo_between first
  have := geo_unique wr (d.geoA d.hw d.hR mid.2.le)
  have bound : i+j ≤ r a - r w + p := le_of_not_gt fun lt =>
    wl.2 _ lt (Two.append (d.geoA d.hw ha late.le).1 al.1)
  have := d.left.lt a ha
  have := d.rR
  have ar := d.geoA ha d.hR (by omega)
  refine d.incompatible first hb ⟨j, q, rl.1, lb.1, ?_⟩
  intro n lt walk
  exact ab.2 (r R - r a + n) (by omega) (Two.append ar.1 walk)

/-- For an early target, substitute the route from R via L to that
target. A shortest path through R would force the first alternative. -/
private theorem ModuleArc.exclude_right (d : ModuleArc U D A B r s L R w f h)
    (no : ¬ Between D w R L) (ha : a ∈ A) (hb : b ∈ B)
    (second : Between D R L b) (ne : a ≠ R) : ¬ Between D b R a := by
  intro bet
  obtain ⟨p, q, br, ra, ba⟩ := geo_between bet
  have mid := d.mid
  have := geo_unique br (d.geoBA hb d.hR mid.2.le)
  have := d.left.lt a ha
  have := d.rR
  have := d.rL
  rcases le_or_gt (r w) (r a) with late | early
  · have := geo_unique ba (d.geoBA hb ha late)
    have := geo_pos ra ne.symm
    omega
  obtain ⟨i, j, rl, lb, rb⟩ := geo_between second
  have := geo_unique lb (d.geoAB d.hL hb mid.1.le)
  have bound : i+j ≤ q + (r w - r a + (if b = h then 2 else 1)) :=
    le_of_not_gt fun lt => rb.2 _ lt (Two.append ra.1 (d.geoAB ha hb early.le).1)
  have bw := d.geoBA hb d.hw le_rfl
  have la := d.geoA d.hL ha (by omega)
  refine no ⟨_, _, (d.geoA d.hw d.hR mid.2.le).1, rl.1, ?_⟩
  intro n lt walk
  exact ba.2 _ (by omega) (Two.append (Two.append bw.1 walk) la.1)

/-- In the score-two case, one of the two designated endpoint orders
holds together with its exclusion on shortest paths across the cut. -/
theorem ModuleArc.cases (d : ModuleArc U D A B r s L R w f h) (small : score D ≤ 2) :
    (Between D w R L ∧ ∀ a ∈ A, ∀ b ∈ B, a ≠ L → ¬ Between D a L b) ∨
    ((∀ b ∈ B, Between D R L b) ∧ ∀ a ∈ A, ∀ b ∈ B, a ≠ R → ¬ Between D b R a) := by
  by_cases first : Between D w R L
  · exact .inl ⟨first, fun _ ha _ hb => d.exclude_left first ha hb⟩
  have second : ∀ b ∈ B, Between D R L b := fun _ hb => d.via_left small first hb
  exact .inr ⟨second, fun _ ha b hb => d.exclude_right first ha hb (second b hb)⟩

end GPInterval.Rank.Pair.Top
