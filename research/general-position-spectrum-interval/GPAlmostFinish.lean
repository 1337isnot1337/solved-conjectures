import GPAlmostRotate
import GPAlmostAlgebra
import GPAlmostOut
import GPAlmostIn
import GPAlmostCore

/-! # Maximizing the distance to the omitted vertex's neighbourhood

Fix two neighbours q and c, with q earlier and c last. Among all
compatible path orders and choices of the distinguished clique vertex
choose one maximizing the shortest distance to a neighbour of z.
A rotation forces every clique vertex to see the end of the initial
path. Exchanging the distinguished vertex then makes q accessible.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {X P : Finset V} {r : V → ℕ} {z e x p c q : V} {t D : ℕ}

/-- The graph, omitted vertex and two contacts stay fixed.
The order on the path and its terminal clique may vary. -/
private def PossibleDistance (U : Arcs V) (t : ℕ) (z c q : V) (D : ℕ) : Prop :=
  ∃ X P r e x p, LeafCtx U t z X P r e x p ∧ LastHit U P r z c ∧
    q ∈ P ∧ r q < r c ∧ OutDist U X P r x z c D

/-- The rank functions outside the path need not be bounded. We
maximize the distance itself, which is bounded by the order of G. -/
private theorem farthest (zq : U z q) (start : PossibleDistance U t z c q D) :
    ∃ d, PossibleDistance U t z c q d ∧ ∀ n, PossibleDistance U t z c q n → n ≤ d := by
  classical
  let A := (range (Fintype.card V + 1)).filter (PossibleDistance U t z c q)
  have mem {n} (h : PossibleDistance U t z c q n) : n ∈ A := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,h⟩
    obtain ⟨X,P,r,e,x,p,ctx,last,hq,lt,out⟩ := h
    have := (almost_algebra ctx last out (almost_in ctx last) hq zq lt).1
    have := ctx.ord.lt c last.mem
    have := card_le_univ P
    omega
  obtain ⟨d,hd,best⟩ := exists_max_image A id ⟨D,mem start⟩
  exact ⟨d,(mem_filter.mp hd).2,fun n h => best n (mem h)⟩

/-- Rotating at a late neighbour before the endpoint would force
an edge across the forbidden part of the original path. -/
private theorem end_contacts (ctx : LeafCtx U t z X P r e x p) (last : LastHit U P r z c)
    (hq : q ∈ P) (zq : U z q) (lt : r q < r c) (out : OutDist U X P r x z c D)
    (best : ∀ n, PossibleDistance U t z c q n → n ≤ D) :
    ∀ y ∈ X.erase x, U e y := by
  have blocked := (almost_algebra ctx last out (almost_in ctx last) hq zq lt).2.2
  intro y hy
  obtain ⟨l,hl,ly,cl⟩ := out.late y hy
  by_cases eq : l = e
  · exact eq ▸ ly
  have le : r l < r e := by
    have := ctx.ord.lt l hl
    have := ctx.last
    have : r l ≠ r e := fun h => eq (ctx.ord.inj _ hl _ ctx.he h)
    omega
  obtain ⟨X',P',s,e',x',p',w,ctx',last',sc,pre,back,hw,lw,wy⟩ :=
    almost_rotate ctx last hy hl ly cl le
  obtain ⟨hq',sq⟩ := pre q hq lt.le
  have lt' : s q < s c := by rwa [sq,sc]
  obtain ⟨D',out'⟩ := almost_out ctx' last'
  have bound := best D' ⟨X',P',s,e',x',p',ctx',last',hq',lt',out'⟩
  obtain ⟨j,hj,wj,lo,hi⟩ :=
    (almost_algebra ctx' last' out' (almost_in ctx' last') hq' zq lt').2.1 w wy
  obtain ⟨old,sj⟩ := back j hj hi.le
  exact (blocked w hw (cl.trans lw) j old (by omega) (by omega) wj).elim

/-- Exchange x with each other clique vertex. The same upper bound
on the new distance gives a short entrance to the early contact. -/
private theorem early_access (ctx : LeafCtx U t z X P r e x p) (last : LastHit U P r z c)
    (hq : q ∈ P) (zq : U z q) (lt : r q < r c)
    (best : ∀ n, PossibleDistance U t z c q n → n ≤ D)
    (all : ∀ y ∈ X.erase x, U e y) : Access U X P r x q D := by
  intro y hy
  obtain ⟨s,ctx',fixed⟩ := almost_swap ctx (mem_of_mem_erase hy) (all y hy)
  have last' : LastHit U P s z c := by
    refine ⟨last.mem,last.adj,?_⟩
    intro j hj zj
    rw [fixed j hj,fixed c last.mem]
    exact last.last j hj zj
  have lt' : s q < s c := by rwa [fixed q hq,fixed c last.mem]
  obtain ⟨D',out'⟩ := almost_out ctx' last'
  have bound := best D' ⟨X,P,s,e,y,p,ctx',last',hq,lt',out'⟩
  obtain ⟨j,hj,yj,k,le,w⟩ := geo_enter ctx' hq (out'.contact_geo hq zq lt'.le)
  exact ⟨j,hj,yj,k,le.trans bound,(step_walk_shift (k := 0) (r := r) fixed).mp w⟩

/-- With at least two neighbours of the omitted vertex, the two
opposite cuts and a maximizing choice of path rule out a missing score. -/
theorem almost_finish (ctx : LeafCtx U t z X P r e x p) (last : LastHit U P r z c)
    {q : V} (hq : q ∈ P) (zq : U z q) (lt : r q < r c) : False := by
  obtain ⟨D,out⟩ := almost_out ctx last
  have start : PossibleDistance U t z c q D := ⟨X,P,r,e,x,p,ctx,last,hq,lt,out⟩
  obtain ⟨_,⟨_,_,_,_,_,_,ctx',last',hq',lt',out'⟩,best⟩ := farthest zq start
  have all := end_contacts ctx' last' hq' zq lt' out' best
  exact almost_no_contact ctx' last' out' (almost_in ctx' last') hq' zq lt'
    (early_access ctx' last' hq' zq lt' best all)

end GPInterval.Rank.Pair.Top
