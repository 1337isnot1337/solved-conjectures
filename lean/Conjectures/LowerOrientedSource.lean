import Conjectures.OrientedGPSpectrum

/-!
# General position two in the presence of a source

Use the walk, geodesic and orientation definitions of the spectrum problem.
The distances from a source in any orientation of general position number
two distinguish *all* vertices. Two leaves guarantee a source.
-/
namespace LowerOriented

open Prove2MeOrientedGPSpectrum OGPSol Finset

variable {V : Type*} {E : V → V → Prop} {G : SimpleGraph V} {a b x y : V}

def Leaf (G : SimpleGraph V) (a : V) := ∃! b, G.Adj a b

def Source (E : V → V → Prop) (a : V) := ∀ y, ¬ E y a

def Sink (E : V → V → Prop) (a : V) := ∀ y, ¬ E a y

theorem polar (o : Orientation G E) (la : Leaf G a) : Source E a ∨ Sink E a := by
  by_cases h : Source E a
  · exact .inl h
  right
  unfold Source at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,_,uniq⟩ := la
  intro y hy
  have eq : y = x := (uniq y ((o a y).1.mpr (.inl hy))).trans
    (uniq x ((o a x).1.mpr (.inr hx))).symm
  subst y
  exact (o a x).2 ⟨hy,hx⟩

theorem source_end {m : ℕ} (s : Source E a) (u : WN E x a m) : x = a := by
  cases m with
  | zero => exact u.zero_eq
  | succ n =>
    obtain ⟨p,_,h⟩ := u.snoc_inv
    exact (s p h).elim

theorem sink_start {m : ℕ} (s : Sink E a) (u : WN E a x m) : a = x := by
  cases u with
  | nil => rfl
  | cons h _ => exact (s _ h).elim

variable [Fintype V]

theorem lower_bound {S : Finset V} (h : IsGP E S) : S.card ≤ gp E := by
  refine le_csSup ?_ ⟨S,h,rfl⟩
  refine ⟨Fintype.card V,?_⟩
  rintro _ ⟨T,_,rfl⟩
  exact card_le_univ T

private theorem triple [DecidableEq V] (h : gp E = 2) (ab : a ≠ b) (ax : a ≠ x)
    (bx : b ≠ x) :
    ∃ u ∈ ({a,b,x} : Finset V), ∃ v ∈ ({a,b,x} : Finset V),
    ∃ w ∈ ({a,b,x} : Finset V), u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      ∃ m n, WN E u v m ∧ WN E v w n ∧ ∀ l, WN E u w l → m+n ≤ l := by
  have no : ¬ IsGP E {a,b,x} := by
    intro gp3
    have bad := lower_bound gp3
    simp [h,ab,ax,bx] at bad
  unfold IsGP at no
  push Not at no
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,m,n,p,q,mn⟩ := no
  exact ⟨u,hu,v,hv,w,hw,uv,uw,vw,m,n,walk_to_WN _ _ _ _ p,walk_to_WN _ _ _ _ q,
    fun l r => mn l (WN_to_walk _ r)⟩

theorem leaf_source (o : Orientation G E) (h : gp E = 2) (ab : a ≠ b)
    (la : Leaf G a) (lb : Leaf G b) : Source E a ∨ Source E b := by
  classical
  rcases polar o la with sa|sa
  · exact .inl sa
  rcases polar o lb with sb|sb
  · exact .inr sb
  obtain ⟨x,hx,-⟩ := la
  have ax : a ≠ x := hx.ne
  have edge := ((o a x).1.mp hx).resolve_left (sa x)
  have bx : b ≠ x := by rintro rfl; exact sb a edge
  obtain ⟨u,hu,v,hv,_,_,uv,_,vw,_,_,p,q,_⟩ := triple h ab ax bx
  have nu : u = x := by
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|e
    · exact (uv (sink_start sa p)).elim
    · exact (uv (sink_start sb p)).elim
    · exact e
  have nv : v = x := by
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|e
    · exact (vw (sink_start sa q)).elim
    · exact (vw (sink_start sb q)).elim
    · exact e
  exact (uv (nu.trans nv.symm)).elim

def Via (E : V → V → Prop) (a x y : V) : Prop :=
  ∃ m n, WN E a x m ∧ WN E x y n ∧ ∀ l, WN E a y l → m+n ≤ l

theorem compare (s : Source E a) (h : gp E = 2) (ax : a ≠ x)
    (ay : a ≠ y) (xy : x ≠ y) : Via E a x y ∨ Via E a y x := by
  classical
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,m,n,p,q,short⟩ := triple h ax ay xy
  have va : v ≠ a := by rintro rfl; exact uv (source_end s p)
  have wa : w ≠ a := by rintro rfl; exact vw (source_end s q)
  simp only [mem_insert,mem_singleton] at hu hv hw
  have ua : u = a := by grind
  subst u
  rcases (show (v = x ∧ w = y) ∨ (v = y ∧ w = x) by grind) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨m,n,p,q,short⟩
  · exact .inr ⟨m,n,p,q,short⟩

theorem reachable (o : Orientation G E) (s : Source E a) (h : gp E = 2)
    (adj : G.Adj a b) (x : V) : ∃ m, WN E a x m := by
  by_cases ax : a = x
  · exact ⟨0,ax ▸ WN.nil _⟩
  by_cases bx : b = x
  · subst x
    exact ⟨1,.cons (((o a b).1.mp adj).resolve_right (s b)) (.nil _)⟩
  rcases compare s h adj.ne ax bx with ⟨m,n,p,q,_⟩ | ⟨m,_,p,_,_⟩
  · exact ⟨_,p.append q⟩
  · exact ⟨m,p⟩

/-- Distances are attained, increase by at most one per arc, and stay distinct. -/
theorem distances (o : Orientation G E) (s : Source E a) (h : gp E = 2)
    (adj : G.Adj a b) :
    ∃ d : V → ℕ, Function.Injective d ∧ d a = 0 ∧
      (∀ x, WN E a x (d x)) ∧ (∀ x m, WN E a x m → d x ≤ m) := by
  classical
  have R := reachable o s h adj
  let d := fun x => Nat.find (R x)
  have path (x) : WN E a x (d x) := Nat.find_spec (R x)
  have least (x) (m) (p : WN E a x m) : d x ≤ m := Nat.find_min' (R x) p
  have zero : d a = 0 := Nat.eq_zero_of_le_zero (least a _ (.nil _))
  have only (x) (e : d x = 0) : a = x := by
    have w := path x
    rw [e] at w
    exact w.zero_eq
  have inc {x y} (xy : x ≠ y) (v : Via E a x y) : d x < d y := by
    obtain ⟨m,n,p,q,short⟩ := v
    obtain ⟨j,rfl⟩ := q.pos_of_ne xy
    have := short _ (path y)
    have := least _ _ p
    omega
  refine ⟨d,?_,zero,path,least⟩
  intro x y eq
  by_contra xy
  have ax : a ≠ x := by rintro rfl; exact xy (only _ (eq.symm.trans zero))
  have ay : a ≠ y := by rintro rfl; exact xy (only _ (eq.trans zero)).symm
  rcases compare s h ax ay xy with u|u
  · exact (inc xy u).ne eq
  · exact (inc (Ne.symm xy) u).ne eq.symm

end LowerOriented
