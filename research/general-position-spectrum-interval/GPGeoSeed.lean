import GPGeoDefs

/-!
# Starting an orientation at a cut vertex

The terminal set admits a selection of its full capacity. Reversing
only the internal arcs preserves this selection, so the initial direction
of any one internal edge may be prescribed.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D E : Arcs V}
    {H W K : Finset V} {e u : V}

private theorem terminal_reverse_walk (st : Bip.State U H D)
    (rev : ∀ x ∈ H, ∀ y ∈ H, D x y → E y x) ⦃x y : V⦄ ⦃n : ℕ⦄
    (hx : x ∈ H) (w : Walk D n x y) : Walk E n y x := by
  induction n generalizing x with
  | zero => exact (show x = y from w).symm
  | succ n ih =>
    obtain ⟨z, xz, zy⟩ := w
    have hz := st.closed hx xz
    exact Two.append (ih hz zy) (show Walk E 1 z x from ⟨x, rev x hx z hz xz, rfl⟩)

/-- A walk starting inside the terminal set stays there. Reversing
its edges therefore preserves all distances between selected vertices
with the two endpoints exchanged. -/
private theorem terminal_reverse (sym : ∀ x y, U x y ↔ U y x) (st : Bip.State U H D)
    {S : Finset V} (sub : S ⊆ H) (gen : General D S) :
    ∃ E, Bip.State U H E ∧ (∀ x ∈ H, ∀ y ∈ H, E x y ↔ D y x) ∧ General E S := by
  let E : Arcs V := fun x y => if x ∈ H ∧ y ∈ H then D y x else D x y
  have inner (x) (hx : x ∈ H) (y) (hy : y ∈ H) : E x y ↔ D y x := by
    simp [E, hx, hy]
  have out (x y) (hy : y ∈ univ \ H) : E x y ↔ D x y := by
    simp [E, (mem_sdiff.mp hy).2]
  have oe : Orients U E := by
    intro x y
    by_cases h : x ∈ H ∧ y ∈ H
    · simpa [E, h.1, h.2, Bip.rev] using Bip.orients_rev sym st.o x y
    have h' : ¬ (y ∈ H ∧ x ∈ H) := fun k => h k.symm
    simpa [E, h, h'] using st.o x y
  obtain ⟨r, path, rk⟩ := st.rank
  have se : Bip.State U H E :=
    ⟨oe, r, path, rk.lt, rk.onto,
      fun x hx y hy h => (out x y hy).mpr (rk.next x hx y hy h),
      fun x y hy xy => rk.step x y hy ((out x y hy).mp xy)⟩
  refine ⟨E, se, inner, ?_⟩
  have back := terminal_reverse_walk se (fun x hx y hy => (inner x hx y hy).mp)
  have fwd := terminal_reverse_walk st (fun x hx y hy => (inner y hy x hx).mpr)
  rintro a ha b hb c hc ab bc ac ⟨m, n, p, q, short⟩
  exact gen c hc b hb a ha bc.symm ab.symm ac.symm
    ⟨n, m, back (sub hb) q, back (sub ha) p,
      fun k hk w => short k (by omega) (fwd (sub hc) w)⟩

/-- The clique contributes its whole order over the anchored capacity
of the other side, with the chosen edge directed into the cut vertex. -/
theorem geo_seed (g : GeoCut U W K e u) (cl : Clique U K)
    (path : HasPath U (univ \ insert e (W ∪ K))) : ∃ D, GeoHigh U W K e u D := by
  obtain ⟨r, ord⟩ := path
  obtain ⟨D, S, st, _, sub, size, gen⟩ :=
    initial U g.sym g.loopless (insert e (W ∪ K)) ord
  have lo := (dual_floor g.sym g.loopless g.dis g.sep g.ew g.ek cl).trans_eq size.symm
  rcases (st.o u e).2.2 g.adj with ue | eu
  · exact ⟨D, st, ue, lo.trans (score_bound D S gen)⟩
  obtain ⟨E, se, rev, ge⟩ := terminal_reverse g.sym st sub gen
  have hu : u ∈ insert e (W ∪ K) := mem_insert_of_mem (mem_union_right _ g.uk)
  exact ⟨E, se, (rev u hu e (mem_insert_self ..)).mpr eu, lo.trans (score_bound E S ge)⟩

end GPInterval.Rank.Pair
