import Conjectures.LowerOrientedOrder

/-!
# Hamilton paths and lower oriented general position

This formalizes the graph equivalence and the bijection in the identity
reduction of Conjecture 5.3. The underlying NP-completeness theorem and
the algorithms' running times are outside this formalization.
-/

namespace LowerOriented

open Prove2MeOrientedGPSpectrum OGPSol

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V} {E : V → V → Prop}

private theorem from_source (o : Orientation G E) (s : Source E a)
    (adj : G.Adj a b) (h : gp E = 2) : ∃ d, PathOrder G d ∧ direct G d = E := by
  obtain ⟨d,inj,_,path,least⟩ := distances o s h adj
  have step (x y) (e : E x y) : d y ≤ d x + 1 := by
    exact least y _ ((path x).append (.cons e (.nil y)))
  have pred (x) (pos : 0 < d x) : ∃ y, d y + 1 = d x ∧ E y x := by
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have u := path x
    rw [eq] at u
    obtain ⟨y,p,e⟩ := u.snoc_inv
    have := least y k p
    have := step y x e
    exact ⟨y,by omega,e⟩
  have p : PathOrder G d := by
    refine ⟨inj,fun x pos => ?_⟩
    obtain ⟨y,eq,e⟩ := pred x pos
    exact ⟨y,eq,(o _ _).1.mpr (.inl e)⟩
  have sub (x y) (e : E x y) : direct G d x y := by
    have adjxy := (o x y).1.mpr (.inl e)
    have ne : d x ≠ d y := fun eq => adjxy.ne (inj eq)
    have := step x y e
    refine ⟨adjxy,?_⟩
    by_contra bad
    obtain ⟨z,hz,ez⟩ := pred x (by omega)
    have zy : z = y := inj (by omega)
    subst z
    exact (o x y).2 ⟨e,ez⟩
  refine ⟨d,p,?_⟩
  funext x y
  apply propext
  refine ⟨fun xy => ?_,sub x y⟩
  exact ((o x y).1.mp xy.1).resolve_right fun yx => (orient p x y).2 ⟨xy,sub y x yx⟩

theorem from_leaves (ab : a ≠ b) (la : Leaf G a) (lb : Leaf G b)
    (o : Orientation G E) (h : gp E = 2) : ∃! d, PathOrder G d ∧ direct G d = E := by
  have ex : ∃ z, Source E z ∧ ∃ x, G.Adj z x := by
    rcases leaf_source o h ab la lb with ha|hb
    · exact ⟨a,ha,la.exists⟩
    · exact ⟨b,hb,lb.exists⟩
  obtain ⟨z,s,x,adj⟩ := ex
  obtain ⟨d,p,eq⟩ := from_source o s adj h
  refine ⟨d,⟨p,eq⟩,?_⟩
  rintro f ⟨q,ef⟩
  funext y
  have hd := recover p (eq.symm ▸ s : Source (direct G d) z) y
  have hf := recover q (ef.symm ▸ s : Source (direct G f) z) y
  rw [eq] at hd
  rw [ef] at hf
  exact le_antisymm (hf.2 _ hd.1) (hd.2 _ hf.1)

/-- The identity reduction works on *every* graph with at least two leaves. -/
theorem identity_reduction (ab : a ≠ b) (la : Leaf G a) (lb : Leaf G b) :
    (∃ E, Orientation G E ∧ gp E = 2) ↔ ∃ f, Hamilton G f := by
  constructor
  · rintro ⟨E,o,h⟩
    obtain ⟨d,⟨p,_⟩,_⟩ := from_leaves ab la lb o h
    obtain ⟨f,hf,_⟩ := path_iff.mp p
    exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    have p : PathOrder G (fun x => (f x).val) := path_iff.mpr ⟨f,hf,fun _ => rfl⟩
    exact ⟨_,orient p,attains p ab⟩

/-- Each ordered Hamilton path corresponds to exactly one attaining
orientation and conversely, including on a graph of order two. -/
theorem path_orientation_bijection (ab : a ≠ b) (la : Leaf G a) (lb : Leaf G b) :
    Set.BijOn (fun f : V ≃ Fin (Fintype.card V) => direct G (fun x => (f x).val))
      {f | Hamilton G f} {E | Orientation G E ∧ gp E = 2} := by
  have path {f : V ≃ Fin (Fintype.card V)} (h : Hamilton G f) :
      PathOrder G (fun x => (f x).val) := path_iff.mpr ⟨f,h,fun _ => rfl⟩
  refine ⟨fun _ hf => ⟨orient (path hf),attains (path hf) ab⟩,?_,?_⟩
  · intro f hf g hg eq
    have uniq := from_leaves ab la lb (orient (path hf)) (attains (path hf) ab)
    have same : (fun x => (f x).val) = fun x => (g x).val :=
      uniq.unique ⟨path hf,rfl⟩ ⟨path hg,eq.symm⟩
    exact Equiv.ext fun x => Fin.ext (congrFun same x)
  · rintro E ⟨o,h⟩
    obtain ⟨d,⟨p,eq⟩,_⟩ := from_leaves ab la lb o h
    obtain ⟨f,hf,hpos⟩ := path_iff.mp p
    exact ⟨f,hf,(congrArg (direct G) (funext hpos)).trans eq⟩

end LowerOriented
