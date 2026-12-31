import GPAlmostProject

/-!
# The first-entry obstruction at an arbitrary path vertex

The exterior order can run in either direction. Order the terminal
clique by first entry from a. A short route from a to each remaining
clique vertex rules out geodesics to that vertex via x. Thus the
obstruction to adding x has to involve both path vertices and end at z.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {P X H : Finset V}
  {z e x p a : V} {r s : V → ℕ} {t d : ℕ}

/-- The two possible orders of the path vertices on a violating geodesic. -/
private theorem entry_failure (st : Bip.State U H D) (hx : x ∉ H)
    (isolated : ∀ w ∈ H, ¬ U w z) (adj : ∀ w ∈ H, w ≠ z → U x w)
    (early : ∀ w ∈ H, w ≠ z → ¬ Between D a x w)
    (gen : General D (insert a H)) (bad : ¬ General D (insert x (insert a H))) :
    Between D a x z ∨ Between D x a z := by
  unfold General at bad
  push Not at bad
  obtain ⟨u, hu, v, hv, w, hw, uv, vw, uw, bt⟩ := bad
  obtain ⟨i, j, pre, tail, all⟩ := Two.geo_between bt
  have wh : w ∈ H := by
    by_contra nw
    have nv : v ∉ H := fun h => nw (bridge_closed st h tail.1)
    have nu : u ∉ H := fun h => nv (bridge_closed st h pre.1)
    have pair {b : V} (hb : b ∈ insert x (insert a H)) (nb : b ∉ H) :
        b ∈ ({x, a} : Finset V) := by simpa [nb] using hb
    exact card_le_two.not_gt (two_lt_card_iff.mpr
      ⟨u, v, w, pair hu nu, pair hv nv, pair hw nw, uv, uw, vw⟩)
  rcases mem_insert.mp hu with rfl | keep
  · have wz : w = z := by
      by_contra ne
      have := Two.geo_pos pre uv
      have := Two.geo_pos tail vw
      exact all.2 1 (by omega) ⟨w, st.into hx wh (adj w wh ne), rfl⟩
    subst w
    have nv : v ∉ H := by
      intro vh
      cases j with
      | zero => exact vw tail.1
      | succ j =>
        obtain ⟨b, vb, bz⟩ := Two.last_arc tail.1
        exact isolated b (bridge_closed st vh vb) ((st.o _ _).1 bz)
    have va := (mem_insert.mp ((mem_insert.mp hv).resolve_left uv.symm)).resolve_right nv
    exact .inr (va ▸ bt)
  rcases mem_insert.mp hv with rfl | middle
  · have ua := (mem_insert.mp keep).resolve_right fun uh => hx (bridge_closed st uh pre.1)
    subst u
    have wz : w = z := Classical.byContradiction fun ne => early w wh ne bt
    exact .inl (wz ▸ bt)
  exact (gen u keep v middle w (mem_insert_of_mem wh) uv vw uw bt).elim

private theorem entry_isolated (ctx : LeafCtx U t z X P r e x p)
    (w : V) (hw : w ∈ insert z (X.erase x)) : ¬ U w z :=
  fun wz => almost_away ctx (mem_insert_of_mem (almost_contact ctx wz)) hw

/-- First entry gives a valid selection with a. Adding x would attain
the missing score because only two path vertices can be selected. -/
private theorem entry_order (ctx : LeafCtx U t z X P r e x p)
    (ext : PathOrder U (insert x P) s) (ha : a ∈ P) :
    ∃ D, Bip.State U (insert z (X.erase x)) D ∧
      Ranked D (insert x P) s (insert x P).card ∧
      General D (insert a (insert z (X.erase x))) ∧
      ¬ General D (insert x (insert a (insert z (X.erase x)))) := by
  let H := insert z (X.erase x)
  have path : PathOrder U (univ \ H) s := by rw [almost_cover ctx]; exact ext
  have na : a ∉ H := almost_away ctx (mem_insert_of_mem ha)
  have isolate : ∀ w ∈ H, ¬ U w z := entry_isolated ctx
  obtain ⟨D, st, rank, gen⟩ := entry_start_order ctx.sym ctx.loopless path a na (by
    intro f _ _
    obtain ⟨E, o, dec, shortcut⟩ := key_order ctx.sym ctx.loopless f
    refine ⟨E, o, ?_, fun u _ v _ => dec u v⟩
    intro u hu v hv w hw uv vw
    have uz : u ≠ z := fun h => isolate v hv (h ▸ (ctx.sym u v).mp ((o u v).1 uv))
    have wz : w ≠ z := fun h => isolate v hv (h ▸ (o v w).1 vw)
    obtain ⟨ne, close⟩ := shortcut u v w uv vw
    exact close (ctx.cl u (mem_of_mem_erase ((mem_insert.mp hu).resolve_left uz))
      w (mem_of_mem_erase ((mem_insert.mp hw).resolve_left wz)) ne))
  rw [almost_cover ctx] at rank
  refine ⟨D, st, rank, gen, ?_⟩
  intro all
  have nx : x ∉ H := almost_away ctx (mem_insert_self ..)
  have xa : x ≠ a := fun eq => (ctx.ord.lt x (eq.symm ▸ ha)).ne ctx.next
  have size : H.card + 2 = t := by
    unfold H
    rw [card_insert_of_notMem (fun h => ctx.out (mem_of_mem_erase h)),
      card_erase_add_one ctx.hx]
    exact ctx.size
  have low := score_bound D _ all
  have nxa : x ∉ insert a H := fun hx => nx ((mem_insert.mp hx).resolve_left xa)
  rw [card_insert_of_notMem nxa, card_insert_of_notMem na] at low
  exact ctx.cut_gap st (mem_insert_self ..) (insert_subset_insert z (erase_subset _ _)) size
    ((le_antisymm st.bound low).trans size)

/-- The route entering the clique from P is shorter than any route
that first visits x. -/
private theorem entry_short (ctx : LeafCtx U t z X P r e x p)
    (ext : PathOrder U (insert x P) s) (st : Bip.State U (insert z (X.erase x)) D)
    (rank : Ranked D (insert x P) s (insert x P).card) (ha : a ∈ P)
    (geo : Two.Geo (Step U (insert x P) s) a x d)
    (reach : ∀ y ∈ X.erase x, Via U P s a y d)
    (w : V) (hw : w ∈ insert z (X.erase x)) (wz : w ≠ z) : ¬ Between D a x w := by
  intro bt
  obtain ⟨i, j, pre, tail, all⟩ := Two.geo_between bt
  have aq : a ∈ insert x P := mem_insert_of_mem ha
  have xq : x ∈ insert x P := mem_insert_self ..
  have di : d ≤ i := le_of_not_gt fun lt =>
    geo.2 i lt ((step_walk_out ext st.o rank aq xq).mpr pre.1)
  have pos := Two.geo_pos tail (show x ≠ w from
    fun eq => almost_away ctx xq (eq.symm ▸ hw))
  obtain ⟨v, hv, vw, l, le, av⟩ := reach w ((mem_insert.mp hw).resolve_left wz)
  have vq : v ∈ insert x P := mem_insert_of_mem hv
  have lifted : Walk (Step U (insert x P) s) l a v :=
    step_walk_sub (k := 0) (subset_insert x P) (fun _ _ => rfl) av
  have last : Walk D 1 v w := ⟨w, st.into (almost_away ctx vq) hw vw, rfl⟩
  exact all.2 (l+1) (by omega)
    (Two.append ((step_walk_out ext st.o rank aq vq).mp lifted) last)

/-- For either path order, if every remaining clique vertex admits a
direct entry at cost at most the distance from a to x, one of a and x
lies on a shortest path from the other to a contact of z. -/
theorem almost_entry (ctx : LeafCtx U t z X P r e x p)
    (ext : PathOrder U (insert x P) s) (ha : a ∈ P)
    (geo : Two.Geo (Step U (insert x P) s) a x d)
    (reach : ∀ y ∈ X.erase x, Via U P s a y d) :
    (∃ f, Hit U P s x z x f ∧ LeastHit U P s x z a (d+f)) ∨
    (∃ m f, Two.Geo (Step U (insert x P) s) x a m ∧ Hit U P s x z a f ∧
      LeastHit U P s x z x (m+f)) := by
  obtain ⟨D, st, rank, gen, bad⟩ := entry_order ctx ext ha
  have aq : a ∈ insert x P := mem_insert_of_mem ha
  have xq : x ∈ insert x P := mem_insert_self ..
  have adj (w) (hw : w ∈ insert z (X.erase x)) (wz : w ≠ z) : U x w := by
    obtain ⟨ne, mem⟩ := mem_erase.mp ((mem_insert.mp hw).resolve_left wz)
    exact ctx.cl x ctx.hx w mem ne.symm
  rcases entry_failure st (almost_away ctx xq) (entry_isolated ctx) adj
      (entry_short ctx ext st rank ha geo reach) gen bad with first | second
  · obtain ⟨m, f, pre, hit, least⟩ := project_z ctx ext st rank aq xq first
    exact .inl ⟨f, hit, Two.geo_unique pre geo ▸ least⟩
  exact .inr (project_z ctx ext st rank xq aq second)

end GPInterval.Rank.Pair.Top
