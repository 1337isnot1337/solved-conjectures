import GPAlmostDefs

/-!
# Extending a geodesic path by a selected clique vertex

The same extension works at either end of the path. Only arcs from
the new path vertex into the old path can be new.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {P X : Finset V}
    {z e x p a : V} {r s b : V → ℕ} {t d k : ℕ}

/-- After leaving x a shortest path from x stays on the old path. -/
theorem geo_enter (ctx : LeafCtx U t z X P r e x p) (ha : a ∈ P)
    (g : Two.Geo (Step U (insert x P) r) x a d) : Enter U P r x a d := by
  have xp : x ∉ P := by simp [ctx.cover,ctx.hx]
  let Q := insert x P
  have strip (n : ℕ) (lt : n < d) (v : V) (w : Walk (Step U Q r) n v a) :
      Walk (Step U P r) n v a := by
    induction n generalizing v with
    | zero => exact w
    | succ n ih =>
      have ne : v ≠ x := by rintro rfl; exact g.2 _ lt w
      obtain ⟨u,vu,ua⟩ := w
      have nu : u ≠ x := by rintro rfl; exact g.2 _ (by omega) ua
      exact ⟨u, ⟨(mem_insert.mp vu.1).resolve_left ne, (mem_insert.mp vu.2.1).resolve_left nu,
        vu.2.2⟩, ih (by omega) u ua⟩
  cases d with
  | zero =>
    have eq : x = a := g.1
    exact (xp (eq.symm ▸ ha)).elim
  | succ n =>
    obtain ⟨j,xj,ja⟩ := g.1
    have nj : j ≠ x := by rintro rfl; exact g.2 n (by omega) ja
    exact ⟨j,(mem_insert.mp xj.2.1).resolve_left nj,xj.2.2.1,n,le_rfl,strip n (by omega) _ ja⟩

/-- Prescribe either geodesic extension, preserving all edges off x. -/
theorem almost_extend (ctx : LeafCtx U t z X P r e x p)
    (_base : PathOrder U P b) (ext : PathOrder U (insert x P) s)
    (shift : ∀ v ∈ P, s v = b v + k) (o : Orients U D)
    (rank : Ranked D P b P.card) (out : ∀ y ∈ X.erase x, D x y) :
    ∃ E, Bip.State U (insert z (X.erase x)) E ∧
      Ranked E (insert x P) s (insert x P).card ∧ Outside D E x ∧
      ∀ a b, E a b → ¬ D a b → a = x ∧ b ∈ P := by
  let H := insert z (X.erase x)
  have cover : univ \ H = insert x P := by
    have xz : x ≠ z := fun h => ctx.out (h ▸ ctx.hx)
    ext v
    by_cases vx : v = x
    · simp [vx,xz,H]
    simp [H,ctx.cover,vx]
  have path : PathOrder U (univ \ H) s := by rwa [cover]
  obtain ⟨F,_,st,rf,_⟩ := Rank.initial U ctx.sym ctx.loopless H path
  rw [cover] at rf
  let E : Arcs V := fun u v => if u = x ∨ v = x then F u v else D u v
  have oe : Orients U E := by
    intro u v
    by_cases h : u = x ∨ v = x
    · simpa [E, h, h.symm] using st.o u v
    have nh : ¬ (v = x ∨ u = x) := fun he => h he.symm
    simpa [E, h, nh] using o u v
  have re : Ranked E (insert x P) s (insert x P).card := by
    refine ⟨ext.lt,ext.onto,?_,?_⟩
    · intro u hu v hv eq
      unfold E
      split
      · exact rf.next _ hu _ hv eq
      next neither =>
        have up := (mem_insert.mp hu).resolve_left (fun h => neither (.inl h))
        have vp := (mem_insert.mp hv).resolve_left (fun h => neither (.inr h))
        have := shift _ up
        have := shift _ vp
        exact rank.next _ up _ vp (by omega)
    intro u v hv uv
    unfold E at uv
    split at uv
    · exact rf.step _ _ hv uv
    next neither =>
      have vp := (mem_insert.mp hv).resolve_left (fun h => neither (.inr h))
      obtain ⟨up,step⟩ := rank.step _ _ vp uv
      rw [shift _ up, shift _ vp]
      exact ⟨mem_insert_of_mem up, by omega⟩
  have same : Outside D E x := by
    intro u v ux vx
    simp [E,ux,vx]
  refine ⟨E,⟨oe,s,path,by rwa [cover]⟩,re,same,?_⟩
  intro u v uv fresh
  have xp : x ∉ P := by simp [ctx.cover,ctx.hx]
  have edge := (oe u v).1 uv
  have vu := ((o u v).2.2 edge).resolve_left fresh
  have ux : u = x := by
    by_contra h
    by_cases hx : v = x
    · subst v
      obtain ⟨hu,_⟩ := re.step _ _ (mem_insert_self x P) uv
      exact xp (rank.step _ _ ((mem_insert.mp hu).resolve_left h) vu).1
    exact fresh ((same u v h hx).mpr uv)
  subst u
  refine ⟨rfl, ?_⟩
  rw [ctx.cover]
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro h
  rcases mem_insert.mp h with rfl | hv
  · exact ctx.anti x ctx.hx ((ctx.sym _ _).mp edge)
  have ne : v ≠ x := by rintro rfl; exact ctx.loopless _ edge
  exact fresh (out v (mem_erase.mpr ⟨ne,hv⟩))

end GPInterval.Rank.Pair.Top
